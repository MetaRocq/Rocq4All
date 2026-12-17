(* Distributed under the terms of the MIT license. *)
(** * VGViewHolds.v — flag-generic copy of ValueViewHolds.v: [view_holds] for the instance (WP-V3, item 1)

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
    - §4: the top level.

    Flag-generic copy: values are [twf] at the machine flags [vF P]; the
    witness chain is read in [renv P Σ Γr] (WP-V2 §15, R1-nb: at δ off the
    body-stripped [nb Σ, nbc Γr], a δ-free chain), and the spine section
    (§3) runs [VGSpine]'s frozen-spine theory there.  At δ off a held
    [vflex_head] term (bodied atom at the bottom of the spine) is frozen
    in the stripped environment ([VGNbRed.flex_frozen_nb]), so its
    witness is too; [view_holds_c] is the clause for both modes. *)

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
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep VGInstance VGOps VGView VGSteps VGInject
  VGSpine.
From MetaRocq.Lazy Require Red1aSpine VGDeclInj VGNbDefs VGNb VGNbRed LazyNbDefs.
From MetaRocq.Lazy Require ValueWhnf VGWhnf VGFrozen Red1aCtx Normalization TemplateRed OriginSyntactic VGClosHolds VGHeadFixed
  VGIdem.
From MetaRocq.PCUIC Require PCUICWeakeningTyp PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAnnotatedSpine PCUICEquality.
Import (notations) PCUICLiftSubst.
Local Notation fix_context_gen := PCUICLiftSubst.fix_context_gen.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound PCUICNormalCertificate PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require TemplateCaseCompleteness TemplateConversionFoundations.
Import PCUICAnnotatedTypingBoundary.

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
| vho_cofix mfix mfix' idx : vblock_of P Γ mfix mfix' -> vhead_of P Γ (tCoFix mfix' idx) (HCoFix mfix idx)
| vho_case ci p c brs mdecl idecl pars pinvs pred cv brs' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    vcase_of P Γ ci p brs mdecl idecl pars pinvs pred brs' -> holds P Γ cv c ->
    vhead_of P Γ (tCase ci p c brs) (HCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred cv brs').

Definition vapp_frame (vs : list tvalue) (K : list (vframe tvalue)) : list (vframe tvalue) :=
  match vs with [] => K | _ => FApp vs :: K end.

(** As [ValueSpec.frames_lead_args]/[fix_lead_ok] (v6.12). *)
Fixpoint vframes_lead_args {P Γ x K t} (D : vframes_of P Γ x K t) {struct D} : list app_annot :=
  match D with
  | vfr_app _ args _ _ _ D' => args ++ vframes_lead_args D'
  | _ => []
  end.

Definition vfix_lead_ok (mfix : mfixpoint) (idx : nat) (args : list app_annot) : Prop :=
  forall narg fn arg, unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Irrelevant.

Inductive vview_of (P : vprog) (Γ : context) (t : term) : vhead tvalue -> list (vframe tvalue) -> tvalue -> Type :=
| vvo_head x B h K hv :
    vhead_of P Γ x h -> typing Σ Γ x B -> holds P Γ hv x ->
    vframes_of P Γ x K t -> vview_of P Γ t h K hv
| vvo_ind i u args vs K hv :
    Forall2 (fun v a => holds P Γ v a) vs args ->
    vframes_of P Γ (tInd i u args) K t -> vview_of P Γ t (HInd i u) (vapp_frame vs K) hv
| vvo_construct i k u args vs K hv :
    Forall2 (fun v a => holds P Γ v a) vs args ->
    vframes_of P Γ (tConstruct i k u args) K t -> vview_of P Γ t (HConstruct i k u) (vapp_frame vs K) hv
| vvo_fix mfix mfix' idx B K hv (D : vframes_of P Γ (tFix mfix' idx) K t) :
    vblock_of P Γ mfix mfix' -> typing Σ Γ (tFix mfix' idx) B -> holds P Γ hv (tFix mfix' idx) ->
    vfix_lead_ok mfix' idx (vframes_lead_args D) -> vview_of P Γ t (HFix mfix idx) K hv.

End Mirror.

(** ** 1b. The witness environment [renv P Σ Γ] (WP-V2 §15, R1-nb)

    The frozen-spine theory ([VGSpine]) runs at [renv P Σ Γ]: it needs
    only the injectivity of declarations there; its chains (also under
    binders) are chains at [Σ, Γ]; and it declares the same inductives. *)

Section Renv.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma renv_dinj P Γ : VGDeclInj.decl_inj (renv P Σ Γ).1.
Proof.
  unfold renv, renvb. destruct (vp_delta P); cbn [fst].
  - exact (VGDeclInj.decl_inj_wf wfΣ).
  - exact (VGNb.decl_inj_nb Σ (VGDeclInj.decl_inj_wf wfΣ)).
Qed.

End Renv.

Lemma renv_incl {cf : checker_flags} {Σ : global_env_ext} P Γ Δ {t u} :
  reds_a (renv P Σ Γ).1 ((renv P Σ Γ).2 ,,, Δ) t u -> reds_a Σ (Γ ,,, Δ) t u.
Proof. unfold renv, renvb. destruct (vp_delta P); cbn [fst snd]; [exact id|exact (VGNb.reds_nb_incl_app Σ)]. Qed.

Lemma renv_ind {cf : checker_flags} {Σ : global_env_ext} P Γ {ind mdecl idecl} :
  declared_inductive (renv P Σ Γ).1 ind mdecl idecl -> declared_inductive Σ ind mdecl idecl.
Proof. unfold renv, renvb. destruct (vp_delta P); cbn [fst]; [exact id|exact (proj1 (VGNb.declared_inductive_nb Σ _ _ _))]. Qed.

Lemma renv_ind' {cf : checker_flags} {Σ : global_env_ext} P Γ {ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl -> declared_inductive (renv P Σ Γ).1 ind mdecl idecl.
Proof. unfold renv, renvb. destruct (vp_delta P); cbn [fst]; [exact id|exact (proj2 (VGNb.declared_inductive_nb Σ _ _ _))]. Qed.

(** ** 2. Child witnesses *)

Section Child.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (P : vprog) (Γ Γr : context).
Hypotheses (Hc : vctx_ok declarations P Γ) (Hcr : vctx_ok declarations P Γr)
  (wΓ : wf_local Σ Γ) (wΓr : wf_local Σ Γr) (hconv : conv_ctx Σ Γ Γr).
(** The witness chain is read in [renv P Σ Γr] (WP-V2 §15, R1-nb): [Σ, Γr]
    at δ on, the body-stripped [nb Σ, nbc Γr] at δ off. *)
Local Abbreviation Σk := (renv P Σ Γr).1.
Local Abbreviation Γk := (renv P Σ Γr).2.
Local Abbreviation tb := (vtbd P #|Γ|).
Local Abbreviation L := (vL P #|Γ|).
Local Abbreviation img := (LazyReadback.il_to_tterm (vtbd P #|Γ|) 0).
Local Abbreviation cnn x := (canon (decls := declarations) (vtbd P #|Γ|) (trans x)).
Local Abbreviation twf := (ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).

(** A child value [c], its witness [rc] (a subterm of the parent's
    witness, at [Γr]) and its held term [sc] (a subterm of the parent's
    held term). *)
Definition cw (c : tvalue) (rc sc : term) : Type :=
  twf c × (ILLazyDecode.tdec c (cnn rc) /\ Forall L (LazyFront.leaves_at lvl declarations 0 (trans rc))) ×
  (∑ B, typing Σ Γr rc B) × reds_a Σk Γk rc sc ×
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
  args_reds (Σ := Σk) Γk rs ss ->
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

(** ** 2b. PCUIC facts *)

Section Aux.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** [PCUICAlphaAdmissible.alpha_fix_context_cc_gen] at [Conv]. *)
Lemma conv_fix_context_gen Γ0 : forall mfix mfix' Θ Θ',
  conv_ctx Σ (Γ0 ,,, Θ) (Γ0 ,,, Θ') ->
  wf_local Σ (Γ0 ,,, Θ ,,, fix_context_gen #|Θ| mfix) ->
  All2 (fun d d' =>
    (cumulSpec0 typing Σ Γ0 Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
    × (typing Σ Γ0 d'.(dtype) (tSort d.(dsort)))
    × eq_binder_annot d.(dname) d'.(dname)
    × compare_sort Σ Conv d.(dsort) d'.(dsort)) mfix mfix' ->
  conv_ctx Σ (Γ0 ,,, Θ ,,, fix_context_gen #|Θ| mfix) (Γ0 ,,, Θ' ,,, fix_context_gen #|Θ| mfix').
Proof.
  induction mfix as [|d ds ih]; intros mfix' Θ Θ' hcc hwL hall.
  - inversion hall; subst. exact hcc.
  - inversion hall as [|? y ? l' [cty [hty' [ename esort]]] hall']; subst.
    rewrite alpha_app_context_fix_context_gen_cons in hwL.
    pose proof (hwdL := wf_local_app_l _ _ _ hwL).
    pose proof (hwΓΘ := (All_local_env_tip hwdL).1).
    pose proof (hwΓ := wf_local_app_l _ _ _ hwΓΘ).
    pose proof (hclΓ := wf_local_closed_context (wfΣ := wfΣ) hwΓ).
    assert (cty' : cumulSpec0 typing Σ (Γ0 ,,, Θ) Conv (lift0 #|Θ| d.(dtype)) (lift0 #|Θ| y.(dtype)) (tSort d.(dsort)))
      by exact (PCUICWeakeningTyp.weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := Θ) hwΓΘ hclΓ cty).
    assert (hty'' : typing Σ (Γ0 ,,, Θ) (lift0 #|Θ| y.(dtype)) (tSort d.(dsort)))
      by exact (PCUICWeakeningTyp.weakening Σ Γ0 Θ _ _ wfΣ hwΓΘ hty').
    rewrite !alpha_app_context_fix_context_gen_cons.
    refine (ih l' (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
              (Θ' ,, vass y.(dname) y.(dsort) (lift0 #|Θ| y.(dtype))) _ hwL hall').
    constructor; [exact hcc|].
    eapply all_decls_alpha_vass; [exact ename|exact esort|exact (cty', hty'')].
Qed.

Lemma conv_fix_context {Γ0 mfix mfix'} :
  wf_local Σ (Γ0 ,,, fix_context mfix) ->
  All2 (fun d d' =>
    (cumulSpec0 typing Σ Γ0 Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
    × (typing Σ Γ0 d'.(dtype) (tSort d.(dsort)))
    × eq_binder_annot d.(dname) d'.(dname)
    × compare_sort Σ Conv d.(dsort) d'.(dsort)) mfix mfix' ->
  conv_ctx Σ (Γ0 ,,, fix_context mfix) (Γ0 ,,, fix_context mfix').
Proof.
  intros hwL hall. pose proof (hwΓ := wf_local_app_l _ _ _ hwL).
  exact (conv_fix_context_gen Γ0 mfix mfix' [] [] (cumul_ctx_pb_refl hwΓ) hwL hall).
Qed.

(** A λ is not a type. *)
Lemma lambda_not_sort (hInj : Property1 Σ) {Γ0 na sA sB A B b s} :
  typing Σ Γ0 (tLambda na sA sB A B b) (tSort s) -> False.
Proof.
  intros h. destruct (inversion_tLambda h) as (hA & hB & hb).
  assert (h1 : typing Σ Γ0 (tLambda na sA sB A B b) (tProd na sA sB A B)) by (econstructor; eassumption).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) h1) as [sp hp].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) h) as [sq hs].
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.typing_types_comparison wfΣ h1 h hp) as hc.
  destruct (property1_product_left hInj Γ0 Conv na sA sB A B (tSort s) sp sq sp
    (PCUICNormalCertificate.TypingCertificates.dn_whnf_prod Σ Γ0 na sA sB A B) (PCUICNormalCertificate.TypingCertificates.dn_whnf_sort Σ Γ0 s) hp hs hc) as (? & ? & ? & ? & ? & E & _).
  discriminate E.
Qed.

End Aux.

(** ** List helpers *)

Lemma map_split_mid {A B} (f : A -> B) : forall xs l y zs, map f l = xs ++ y :: zs ->
  ∑ l1 a l2, (l = l1 ++ a :: l2) × (map f l1 = xs) × (f a = y) × (map f l2 = zs).
Proof.
  induction xs as [|x xs IH]; intros l y zs E.
  - destruct l as [|a l2]; [discriminate|]. injection E as E1 E2. exists [], a, l2.
    split; [reflexivity|]. split; [reflexivity|]. split; assumption.
  - destruct l as [|a l]; [discriminate|]. injection E as E1 E2.
    destruct (IH l y zs E2) as (l1 & a' & l2 & -> & H1 & H2 & H3). exists (a :: l1), a', l2.
    split; [reflexivity|]. split; [cbn; congruence|]. split; assumption.
Qed.

Lemma All2_split_mid {A B} {R : A -> B -> Type} : forall (l1 : list A) a l2 (l' : list B), All2 R (l1 ++ a :: l2) l' ->
  ∑ l1' a' l2', (l' = l1' ++ a' :: l2') × All2 R l1 l1' × R a a' × All2 R l2 l2'.
Proof.
  induction l1 as [|x l1 IH]; intros a l2 l' H.
  - inversion H as [|? a' ? l2' Ha Hl]; subst. exists [], a', l2'. split; [reflexivity|]. split; [constructor|].
    split; assumption.
  - inversion H as [|? x' ? l'' Hx Hl]; subst. destruct (IH a l2 l'' Hl) as (l1' & a' & l2' & -> & H1 & H2 & H3).
    exists (x' :: l1'), a', l2'. split; [reflexivity|]. split; [constructor; assumption|]. split; assumption.
Qed.

Lemma app_cons_inj {X} : forall (a b : list X) x y c d, #|a| = #|b| -> a ++ x :: c = b ++ y :: d -> a = b /\ x = y /\ c = d.
Proof.
  induction a as [|u a IH]; intros [|v b] x y c d El E; cbn in El; try discriminate.
  - injection E as -> ->. auto.
  - injection E as -> E. injection El as El. destruct (IH b x y c d El E) as (-> & -> & ->). auto.
Qed.

Definition icase_ci (x : IL.il) := match x with IL.Icase a _ _ _ _ => Some a | _ => None end.
Definition icase_pars (x : IL.il) := match x with IL.Icase _ b _ _ _ => b | _ => [] end.
Definition icase_pr (x : IL.il) := match x with IL.Icase _ _ c _ _ => c | _ => IL.Ictor GIdx.gidx_first end.
Definition icase_scr (x : IL.il) := match x with IL.Icase _ _ _ d _ => d | _ => IL.Ictor GIdx.gidx_first end.
Definition icase_brs (x : IL.il) := match x with IL.Icase _ _ _ _ e => e | _ => [] end.

Lemma forallb_firstn {A} (f : A -> bool) n l : forallb f l = true -> forallb f (firstn n l) = true.
Proof. intros H. rewrite <- (firstn_skipn n l), forallb_app in H. apply andb_prop in H as [H _]. exact H. Qed.

Lemma forallb_skipn {A} (f : A -> bool) n l : forallb f l = true -> forallb f (skipn n l) = true.
Proof. intros H. rewrite <- (firstn_skipn n l), forallb_app in H. apply andb_prop in H as [_ H]. exact H. Qed.

Lemma map_app_split {A B} (f : A -> B) (l : list A) (x y : list B) : map f l = x ++ y ->
  map f (firstn #|x| l) = x /\ map f (skipn #|x| l) = y.
Proof.
  revert l. induction x as [|a x IH]; intros l E; cbn.
  - split; [reflexivity|exact E].
  - destruct l as [|b l]; [discriminate|]. injection E as E1 E2. destruct (IH l E2) as [H1 H2].
    cbn. rewrite E1, H1. split; [reflexivity|exact H2].
Qed.

Lemma Forall2_nth' {A B} (R : A -> B -> Prop) : forall l1 l2 i a b, Forall2 R l1 l2 ->
  nth_error l1 i = Some a -> nth_error l2 i = Some b -> R a b.
Proof.
  intros l1 l2 i a b H. revert i. induction H as [|x y l1 l2 Hxy _ IH]; intros [|i] E1 E2; try discriminate.
  - injection E1 as <-. injection E2 as <-. exact Hxy.
  - exact (IH i E1 E2).
Qed.

(** Inert cofixpoint encodings: the split of the arguments. *)
Lemma cofix_split_app meta : forall (A1 A2 : list tvalue), #|A1| = (2 * #|meta|)%nat ->
  cofix_split meta (A1 ++ A2) = (fst (cofix_split meta A1), A2).
Proof.
  induction meta as [|[na ra] meta IH]; intros A1 A2 E.
  - destruct A1; [reflexivity|discriminate].
  - destruct A1 as [|ty [|b A1]]; cbn in E; try lia.
    cbn [app cofix_split]. rewrite (IH A1 A2 ltac:(lia)). destruct (cofix_split meta A1) as [ds rest]. reflexivity.
Qed.

Lemma cofix_split_nth meta : forall (A1 : list tvalue), #|A1| = (2 * #|meta|)%nat ->
  #|fst (cofix_split meta A1)| = #|meta| /\
  forall k na ty ra b, nth_error (fst (cofix_split meta A1)) k = Some (na, ty, ra, b) ->
    nth_error meta k = Some (na, ra) /\ nth_error A1 (2 * k)%nat = Some ty /\ nth_error A1 (S (2 * k)) = Some b.
Proof.
  induction meta as [|[na0 ra0] meta IH]; intros A1 E.
  - split; [destruct A1; reflexivity|]. intros k ? ? ? ? H. destruct A1, k; discriminate.
  - destruct A1 as [|ty0 [|b0 A1]]; cbn in E; try lia.
    destruct (IH A1 ltac:(lia)) as [IHl IHn]. cbn [cofix_split].
    destruct (cofix_split meta A1) as [ds rest] eqn:Es. cbn [fst] in *.
    split; [cbn; lia|]. intros [|k] na ty ra b H; cbn in H.
    + injection H as <- <- <- <-. cbn. auto.
    + destruct (IHn k na ty ra b H) as (H1 & H2 & H3).
      replace (2 * S k)%nat with (S (S (2 * k))) by lia. cbn [nth_error]. auto.
Qed.

Lemma nth_pairs {X Y} (f g : X -> Y) : forall l k x, nth_error l k = Some x ->
  nth_error (concat (map (fun x => [f x; g x]) l)) (2 * k)%nat = Some (f x) /\
  nth_error (concat (map (fun x => [f x; g x]) l)) (S (2 * k)) = Some (g x).
Proof.
  induction l as [|y l IH]; intros [|k] x E; cbn in E; try discriminate.
  - injection E as <-. cbn. auto.
  - replace (2 * S k)%nat with (S (S (2 * k))) by lia. cbn [map concat app nth_error]. exact (IH k x E).
Qed.

Lemma length_pairs {X Y} (f g : X -> Y) l : #|concat (map (fun x => [f x; g x]) l)| = (2 * #|l|)%nat.
Proof. induction l as [|y l IH]; [reflexivity|]. cbn [map concat]. rewrite length_app, IH. cbn. lia. Qed.

Lemma trbws_app_inv : forall l1 l2 us, LazyReadback.trbws (l1 ++ l2) = Some us ->
  exists us1 us2, LazyReadback.trbws l1 = Some us1 /\ LazyReadback.trbws l2 = Some us2 /\ us = us1 ++ us2.
Proof.
  induction l1 as [|v l1 IH]; intros l2 us E.
  - exists [], us. auto.
  - cbn [app] in E. rewrite LazyReadbackFacts.trbws_cons in E.
    destruct (LazyReadback.trbw v) as [u|] eqn:Eu; [|discriminate].
    destruct (LazyReadback.trbws (l1 ++ l2)) as [us'|] eqn:E'; [|discriminate]. injection E as <-.
    destruct (IH l2 us' E') as (us1 & us2 & E1 & E2 & ->). exists (u :: us1), us2.
    rewrite LazyReadbackFacts.trbws_cons, Eu, E1. auto.
Qed.

Lemma trbws_nth : forall l us k v, LazyReadback.trbws l = Some us -> nth_error l k = Some v ->
  exists u, LazyReadback.trbw v = Some u /\ nth_error us k = Some u.
Proof.
  induction l as [|w l IH]; intros us k v E Ek; [destruct k; discriminate|].
  rewrite LazyReadbackFacts.trbws_cons in E.
  destruct (LazyReadback.trbw w) as [u|] eqn:Eu; [|discriminate].
  destruct (LazyReadback.trbws l) as [us'|] eqn:E'; [|discriminate]. injection E as <-.
  destruct k as [|k]; cbn in Ek.
  - injection Ek as <-. exists u. auto.
  - exact (IH us' k v eq_refl Ek).
Qed.

Lemma app_inj_len {X} : forall (a b c d : list X), #|a| = #|b| -> a ++ c = b ++ d -> a = b /\ c = d.
Proof.
  induction a as [|x a IH]; intros [|y b] c d El E; cbn in El; try discriminate; [auto|].
  injection E as -> E. destruct (IH b c d ltac:(lia) E) as [-> ->]. auto.
Qed.

Lemma ifix_ok_hole_lams : forall k na h b, IL.ifix_ok (LazyFront.hole_lams k na h b) = true -> IL.ifix_ok b = true.
Proof.
  induction k as [|k IH]; intros na h b H; [exact H|]. cbn [LazyFront.hole_lams IL.ifix_ok] in H.
  apply andb_prop in H as [_ H]. exact (IH na h b H).
Qed.

(** ** 3. The frozen spine *)

Lemma tmkApps_inj h l h' l' : Ast.mkApps h l = Ast.mkApps h' l' -> Ast.isApp h = false -> Ast.isApp h' = false ->
  h = h' /\ l = l'.
Proof.
  intros E Hh Hh'. destruct l as [|a l], l' as [|b l'].
  - split; [exact E|reflexivity].
  - change (Ast.mkApps h []) with h in E. rewrite VGFrozen.tmkApps_cons in E by exact Hh'. subst h. discriminate.
  - change (Ast.mkApps h' []) with h' in E. rewrite VGFrozen.tmkApps_cons in E by exact Hh. subst h'. discriminate.
  - rewrite !VGFrozen.tmkApps_cons in E by assumption. injection E as -> -> ->. split; reflexivity.
Qed.

Section Spine.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (P : vprog) (Γ Γr : context).
Hypotheses (Hc : vctx_ok declarations P Γ) (Hcr : vctx_ok declarations P Γr)
  (wΓ : wf_local Σ Γ) (wΓr : wf_local Σ Γr) (hconv : conv_ctx Σ Γ Γr).
(** The witness chain is read in [renv P Σ Γr] (WP-V2 §15, R1-nb): [Σ, Γr]
    at δ on, the body-stripped [nb Σ, nbc Γr] at δ off. *)
Local Abbreviation Σk := (renv P Σ Γr).1.
Local Abbreviation Γk := (renv P Σ Γr).2.
Lemma dk : VGDeclInj.decl_inj Σk. Proof. exact (renv_dinj (fst HS) P Γr). Qed.
Lemma rk {Δ t u} : reds_a Σk (Γk ,,, Δ) t u -> reds_a Σ (Γr ,,, Δ) t u. Proof. exact (renv_incl P Γr Δ). Qed.
Lemma rk0 {t u} : reds_a Σk Γk t u -> reds_a Σ Γr t u. Proof. exact (renv_incl P Γr []). Qed.
Local Abbreviation tb := (vtbd P #|Γ|).
Local Abbreviation T := (LazyFront.lp_tb (vp_P P)).
Local Abbreviation L := (vL P #|Γ|).
Local Abbreviation img := (LazyReadback.il_to_tterm (vtbd P #|Γ|) 0).
Local Abbreviation ts := (LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy).
Local Abbreviation cnn x := (canon (decls := declarations) (vtbd P #|Γ|) (trans x)).
Local Abbreviation twf := (ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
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

(** The frames below a spine node never start with an application: the
    node's own arguments are its first frame ([cons_app]), and the spine
    descends only through [FProj]/[FFix]/[FCase] frames ([TAclos]/[TAapp]
    wrap only closures and products, never frozen).  So the leading
    application run of a fixpoint head is its own arguments
    ([vframes_lead_args], [fix_lead_ok]). *)
Definition lead_free (K : list (vframe tvalue)) : Prop :=
  match K with FApp _ :: _ => False | _ => True end.

Definition VHn (w : tvalue) : Type := forall r s acc t B,
  typing Σ Γr r B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans r)) -> twf w ->
  ILLazyInv.is_thunk w = false -> ILLazyDecode.tdec w (cnn r) ->
  (exists U, LazyReadback.trbw w = Some U /\ img U = trans s) ->
  LazyReadback.trbw w = Some (cnn s) -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans s)) ->
  reds_a Σk Γk r s -> frozen (Σ := Σk) Γk r -> vframes_of Σ declarations P Γ s acc t -> lead_free acc ->
  ∥ vview_of Σ declarations P Γ t (fst (vspine P w acc)) (snd (vspine P w acc)) (vhead_val P w) ∥.

Lemma reds_mkApps_args : forall l l' h h', reds_a Σk Γk h h' -> args_reds (Σ := Σk) Γk l l' ->
  reds_a Σk Γk (mkApps h l) (mkApps h' l').
Proof.
  intros l l' h h' rh H. revert h h' rh. induction H as [|a a' l l' [Ea ra] _ IH]; intros h h' rh; [exact rh|].
  cbn [mkApps]. apply IH. unfold mkApp. rewrite Ea. cbn [with_arg aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
  eapply reds_trans.
  - apply (Red1aSubst.reds_map Σk (Γ := Γk) (Γ' := Γk)
      (fun x => tApp (aa_name a) (aa_sdom a) (aa_scod a) (aa_dom a) (aa_cod a) x (aa_arg a))); [|exact rh].
    intros x y r. eapply EngineSpec.ra_app_l. exact r.
  - apply (Red1aSubst.reds_map Σk (Γ := Γk) (Γ' := Γk)
      (fun x => tApp (aa_name a) (aa_sdom a) (aa_scod a) (aa_dom a) (aa_cod a) h' x)); [|exact ra].
    intros x y r. eapply EngineSpec.ra_app_r. exact r.
Qed.

Lemma leaves_mkApps_of {h l} : Forall L (LazyFront.leaves_at lvl declarations 0 (trans h)) ->
  Forall (fun a => Forall L (LazyFront.leaves_at lvl declarations 0 (trans a.(aa_arg)))) l ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans (mkApps h l))).
Proof.
  intros Hh Hl. rewrite trans_mkApps, LazyReflect.lv_mkApps.
  apply Forall_forall. intros x Hx. apply in_app_iff in Hx as [Hx|Hx]; [exact (proj1 (Forall_forall _ _) Hh x Hx)|].
  apply in_concat in Hx as (ls & Hls & Hx). rewrite map_map in Hls.
  apply in_map_iff in Hls as (a & <- & Ha). exact (proj1 (Forall_forall _ _) (proj1 (Forall_forall _ _) Hl a Ha) x Hx).
Qed.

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
  args_reds (Σ := Σk) Γk spine l' ->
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

Lemma lead_free_args {x K t} (D : vframes_of Σ declarations P Γ x K t) : lead_free K -> vframes_lead_args Σ declarations D = [].
Proof. destruct D; cbn; [reflexivity|intros []|reflexivity..]. Qed.

(** As [frame_app], with the leading application run of the frames: the
    node's own arguments. *)
Lemma frame_app_lead vs spine l' x acc t :
  Forall twf vs -> ILLazyDecode.tdecs vs (map (fun a => cnn a.(aa_arg)) spine) ->
  Forall (fun a => Forall L (LazyFront.leaves_at lvl declarations 0 (trans a.(aa_arg)))) spine ->
  All (fun a => ∑ B, typing Σ Γr a.(aa_arg) B) spine ->
  args_reds (Σ := Σk) Γk spine l' ->
  (exists us, LazyReadback.trbws vs = Some us /\ map img us = map (fun a => trans a.(aa_arg)) l') ->
  vframes_of Σ declarations P Γ (mkApps x l') acc t -> lead_free acc ->
  ∑ D : vframes_of Σ declarations P Γ x (cons_app vs acc) t, vframes_lead_args Σ declarations D = l'.
Proof.
  intros Hw Hd HL Ht Hr Hu Hf Hlf. destruct vs as [|v vs].
  - pose proof (ILLazyDecode.tdecs_length _ _ Hd) as El. destruct spine; [|discriminate].
    destruct l'; [|exfalso; inversion Hr]. exists Hf. exact (lead_free_args Hf Hlf).
  - exists (vfr_app Σ declarations P Γ x (v :: vs) l' acc t
      (args_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ _ _ _ Hw Hd eq_refl HL Ht Hr Hu) Hf).
    cbn [vframes_lead_args]. rewrite (lead_free_args Hf Hlf), app_nil_r. reflexivity.
Qed.

Lemma FO_Γ : LazyFrontOk.front_ok declarations (trans_local Γ) lvl tb (LazyFront.lp_rd (vp_P P))
  (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_body (vp_P P)) L.
Proof. exact (proj1 (VGOps.inst_at HS P Γ Hc wΓ)). Qed.

Lemma reds_typing {r s B'} : typing Σ Γr r B' -> reds_a Σk Γk r s -> typing Σ Γr s B'.
Proof.
  pose proof HS as (wfΣ' & hInj & translated).
  intros h rs. apply rk0 in rs. induction rs as [x|x y z st rs IH]; [exact h|]. apply IH. exact (Normalization.red1a_typing wfΣ' hInj h st).
Qed.

Lemma canon_spine {h' l' ta us} : LazyReflect.nonapp ta -> LazyReflect.nonapp (ts 0 (trans h')) ->
  IL.mkIApps ta us = cnn (mkApps h' l') -> ta = ts 0 (trans h') /\ us = map (fun a => cnn a.(aa_arg)) l'.
Proof.
  intros Hn Hn' E. change (cnn (mkApps h' l')) with (ts 0 (trans (mkApps h' l'))) in E.
  rewrite trans_mkApps, LazyReflect.tr_mkApps, map_map in E. exact (LazyReflect.mkIApps_inj _ _ _ _ Hn Hn' E).
Qed.

Lemma leaves_spine {h' l'} : Forall L (LazyFront.leaves_at lvl declarations 0 (trans (mkApps h' l'))) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans h')) /\
  Forall (fun a => Forall L (LazyFront.leaves_at lvl declarations 0 (trans a.(aa_arg)))) l'.
Proof.
  rewrite trans_mkApps, LazyReflect.lv_mkApps. intros H. apply Forall_app in H as [H1 H2]. split; [exact H1|].
  apply Forall_forall. intros a Ha. apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall _ _) H2).
  apply in_concat. exists (LazyFront.leaves_at lvl declarations 0 (trans a.(aa_arg))). split; [|exact Hx].
  rewrite map_map. exact (in_map (fun a => LazyFront.leaves_at lvl declarations 0 (trans a.(aa_arg))) _ _ Ha).
Qed.

Lemma img_canon {Γ' x B'} : typing Σ Γ' x B' -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans x)) ->
  img (cnn x) = trans x.
Proof. pose proof HS as (wfΣ' & hInj & translated). intros h HLx. exact (canon_back wfΣ' translated Γ _ _ _ _ _ _ FO_Γ h HLx). Qed.

Lemma args_img l' : All (fun a => ∑ B, typing Σ Γr a.(aa_arg) B) l' ->
  Forall (fun a => Forall L (LazyFront.leaves_at lvl declarations 0 (trans a.(aa_arg)))) l' ->
  map img (map (fun a => cnn a.(aa_arg)) l') = map (fun a => trans a.(aa_arg)) l'.
Proof.
  induction 1 as [|a l' [B' ha] _ IH]; intros HL; [reflexivity|]. apply Forall_cons_iff in HL as [HL1 HL2].
  cbn [map]. rewrite (img_canon ha HL1), (IH HL2). reflexivity.
Qed.

(** *** Recursive blocks *)

Lemma fix_code_nth es mfix m i k na ty ra b :
  ILDecode.dsubst es 0 (IL.Ifix mfix i) = cnn (tFix m i) -> nth_error mfix k = Some (na, ty, ra, b) ->
  (#|mfix| = #|m|) × ∑ d, (nth_error m k = Some d) × (na = dname d) × (ra = rarg d) ×
    (ILDecode.dsubst es 0 ty = cnn (dtype d)) × (ILDecode.dsubst es #|mfix| b = ts #|m| (trans (dbody d))).
Proof.
  intros E Ek.
  assert (E2 : cnn (tFix m i) = IL.Ifix (map (fun df => (TemplateBasicAst.dname df, ts 0 (TemplateBasicAst.dtype df),
      TemplateBasicAst.rarg df, ts (#|map OriginSyntactic.tred_erased_def m| + 0) (TemplateBasicAst.dbody df)))
      (map OriginSyntactic.tred_erased_def m)) i).
  { change (cnn (tFix m i)) with (ts 0 (trans (tFix m i))). rewrite OriginSyntactic.tred_trans_fix. apply LazyReflect.tr_fix. }
  rewrite ILStepCalc.dsubst_fix, E2 in E. injection E as E.
  pose proof (f_equal (@length _) E) as El. rewrite ILStepCalc.length_fix_dec, !length_map in El.
  split; [exact El|].
  apply (f_equal (fun l => nth_error l k)) in E. unfold ILStepCalc.fix_dec in E. rewrite nth_error_map, Ek in E.
  rewrite !nth_error_map in E. destruct (nth_error m k) as [d|] eqn:Ed; [|discriminate]. cbn in E.
  injection E as E1 E2' E3 E4. exists d. split; [reflexivity|]. split; [exact E1|]. split; [exact E3|].
  split; [exact E2'|]. rewrite length_map, Nat.add_0_r in E4. exact E4.
Qed.

Lemma fix_leaves_nth m i k d : Forall L (LazyFront.leaves_at lvl declarations 0 (trans (tFix m i))) ->
  nth_error m k = Some d ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans (dtype d))) /\
  Forall L (LazyFront.leaves_at lvl declarations #|m| (trans (dbody d))).
Proof.
  rewrite OriginSyntactic.tred_trans_fix, LazyReflect.lv_fix. intros H E.
  pose proof (in_map OriginSyntactic.tred_erased_def _ _ (nth_error_In _ _ E)) as Hin.
  split; apply Forall_forall; intros x Hx; apply (proj1 (Forall_forall _ _) H); apply in_concat;
    eexists; (split; [apply in_map; exact Hin|]); cbn beta; apply in_app_iff.
  - left. exact Hx.
  - right. rewrite length_map, Nat.add_0_r. exact Hx.
Qed.

Lemma fix_iclosed_nth n mfix i k na ty ra b : IL.iclosed n (IL.Ifix mfix i) = true -> IL.ifix_ok (IL.Ifix mfix i) = true ->
  nth_error mfix k = Some (na, ty, ra, b) ->
  IL.iclosed n ty = true /\ IL.iclosed (#|mfix| + n) b = true /\ IL.ifix_ok ty = true /\ IL.ifix_ok b = true.
Proof.
  intros Hcl Hfx E. cbn [IL.iclosed] in Hcl. cbn [IL.ifix_ok] in Hfx. apply andb_prop in Hfx as [_ Hfx].
  pose proof (proj1 (forallb_forall _ _) Hcl _ (nth_error_In _ _ E)) as H1. cbn beta iota in H1.
  pose proof (proj1 (forallb_forall _ _) Hfx _ (nth_error_In _ _ E)) as H2. cbn [IL.fd_type IL.fd_body] in H2.
  apply andb_prop in H1 as [H1 H1']. apply andb_prop in H2 as [H2 H2']. auto.
Qed.

(** The components of a frozen block are held at the target block's. *)
Lemma fix_block mfix rho i es es' m m' B1 B2 :
  Forall twf rho -> IL.iclosed #|rho| (IL.Ifix mfix i) = true -> IL.ifix_ok (IL.Ifix mfix i) = true ->
  ILLazyDecode.tdecs rho es -> LazyReadback.trbws rho = Some es' ->
  typing Σ Γr (tFix m i) B1 -> typing Σ Γr (tFix m' i) B2 ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans (tFix m i))) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans (tFix m' i))) ->
  fix_comp (Σ := Σk) Γk m m' ->
  ILDecode.dsubst es 0 (IL.Ifix mfix i) = cnn (tFix m i) ->
  ILDecode.dsubst es' 0 (IL.Ifix mfix i) = cnn (tFix m' i) ->
  vblock_of Σ declarations P Γ (fix_vals P mfix rho) m'.
Proof.
  pose proof HS as (wfΣ' & hInj & translated).
  intros Hrho Hcl Hfx Hes Hes' hr hs HL HLs [Elen Hcomp] Ec Ec'.
  destruct (inversion_tFix hr) as (decl & _ & _ & _ & htys & hbods & _).
  pose proof (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hs) as hsΓ.
  pose proof (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hr) as hrΓ.
  destruct (inversion_tFix hsΓ) as (decl' & _ & _ & _ & htys' & hbods' & _).
  destruct (inversion_tFix hrΓ) as (declΓ & _ & _ & _ & _ & hbodsΓ & _).
  destruct (inversion_tFix hs) as (decls' & _ & _ & _ & htysr' & _ & _).
  assert (Elm : #|mfix| = #|m|).
  { destruct mfix as [|[[[na0 ty0] ra0] b0] mfix0]; [|exact (fst (fix_code_nth es _ m i 0 _ _ _ _ Ec eq_refl))].
    rewrite ILStepCalc.dsubst_fix in Ec. change (cnn (tFix m i)) with (ts 0 (trans (tFix m i))) in Ec.
    rewrite OriginSyntactic.tred_trans_fix, LazyReflect.tr_fix in Ec. injection Ec as Ec.
    apply (f_equal (@length _)) in Ec. rewrite ILStepCalc.length_fix_dec, !length_map in Ec. exact Ec. }
  split; [unfold fix_vals; rewrite length_map; congruence|].
  intros k na ty' ra b' d' Ek Ed'.
  unfold fix_vals in Ek. rewrite nth_error_map in Ek.
  destruct (nth_error mfix k) as [[[[na0 ty] ra0] b]|] eqn:Emk; [|discriminate]. injection Ek as <- <- <- <-.
  destruct (fix_code_nth es _ m i k _ _ _ _ Ec Emk) as (_ & d & Ed & En & Er & Ety & Eb).
  destruct (fix_code_nth es' _ m' i k _ _ _ _ Ec' Emk) as (_ & d'' & Ed'' & En' & Er' & Ety' & Eb').
  rewrite Ed' in Ed''. injection Ed'' as <-.
  destruct (Hcomp k d d' Ed Ed') as (Eann & rty & rbody).
  injection Eann as Ename Esort Erarg.
  destruct (fix_iclosed_nth _ _ _ _ _ _ _ _ Hcl Hfx Emk) as (Hcty & Hcb & Hfty & Hfb).
  destruct (fix_leaves_nth _ _ _ _ HL Ed) as [HLty HLb].
  destruct (fix_leaves_nth _ _ _ _ HLs Ed') as [HLty' HLb'].
  pose proof (unlift_TypUniv (All_nth_error _ _ _ _ _ htys Ed)) as hty. cbn in hty.
  pose proof (unlift_TypUniv (All_nth_error _ _ _ _ _ htysr' Ed')) as hty'. cbn in hty'.
  split; [exact En'|]. split; [exact Er'|]. split.
  - (* the type *)
    apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ (dtype d) (dtype d')).
    split; [exact (vsusp_twf HS P Γ ty rho Hc Hrho Hcty Hfty)|]. split.
    { split; [|exact HLty]. rewrite <- Ety. exact (vsusp_tdec P ty rho es Hes Hcty). }
    split; [eexists; exact hty|]. split; [exact rty|].
    exists (ILDecode.dsubst es' 0 ty). split; [unfold vsusp; rewrite LazyReadbackFacts.trbw_thunk, Hes'; reflexivity|].
    rewrite Ety'. exact (img_canon hty' HLty').
  - (* the body *)
    assert (Ek' : #|fix_context m'| = #|mfix|) by (rewrite fix_context_length; congruence).
    rewrite <- Ek'.
    destruct (All_nth_error _ _ _ _ _ hbods' Ed') as [hb' _].
    destruct (All_nth_error _ _ _ _ _ hbodsΓ Ed) as [hbΓ _].
    destruct (All_nth_error _ _ _ _ _ hbods Ed) as [hb _].
    pose proof (typing_wf_local hb') as w1. pose proof (typing_wf_local hbΓ) as w2.
    assert (Hall : All2 (fun x y =>
        (cumulSpec0 typing Σ Γ Conv x.(dtype) y.(dtype) (tSort x.(dsort)))
        × (typing Σ Γ y.(dtype) (tSort x.(dsort)))
        × eq_binder_annot x.(dname) y.(dname)
        × compare_sort Σ Conv x.(dsort) y.(dsort)) m' m).
    { apply All2_from_nth_error; [symmetry; exact Elen|]. intros n x y _ Ex Ey.
      destruct (Hcomp n y x Ey Ex) as (Ea & rt & _). injection Ea as En1 Es1 _.
      pose proof (unlift_TypUniv (All_nth_error _ _ _ _ _ htys Ey)) as hy. cbn in hy.
      destruct (reds_cumul wfΣ' hInj hy (rk0 rt)) as [cv _].
      rewrite Es1. split; [|split; [|split]].
      - apply (context_conversion_cumulSpec0 (wfΣ := wfΣ') hconv wΓ). eapply cumul_Sym. exact cv.
      - exact (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hy).
      - rewrite En1. reflexivity.
      - apply compare_sort_refl. }
    pose proof (conv_fix_context wfΣ' w1 Hall) as cc1.
    destruct (Red1aCtx.conv_ctx_app_same wfΣ' hconv wΓ wΓr w2) as [_ cc2].
    pose proof (conv_ctx_trans (wfΣ := wfΣ') w1 w2 cc1 cc2) as cc.
    apply (VGClosHolds.CL_vclos HS P Γ (fix_context m') (Γr ,,, fix_context m) (dbody d) (dbody d') b rho es es').
    + split; [exact Hc|]. split; [exact (fix_context_assumptions m')|]. split; [exact w1|]. split; [exact cc|].
      split; [eexists; exact hb|]. split; [exact (rk rbody)|]. rewrite fix_context_length, <- Elen. exact HLb.
    + rewrite fix_context_length. intros E0. apply length_zero_iff_nil in E0. subst m'. destruct k; discriminate Ed'.
    + exact Hrho.
    + rewrite Ek'. exact Hcb.
    + exact Hfb.
    + exact Hes.
    + rewrite Ek', Eb, Elm. reflexivity.
    + exact Hes'.
    + rewrite Ek', Eb', Elm, Elen. reflexivity.
    + rewrite fix_context_length. exact HLb'.
Qed.

Lemma vh_proj p w0 args : VHn w0 -> VHn (Taccu (ILLazyMachine.TAproj p w0) args).
Proof.
  intros IH r s acc t B hr HL Hw Ht Hd (U & EU & EI) Ecs HLs rs Hz Hfr Hlf. pose proof HS as (wfΣ' & hInj & translated).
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
  destruct (reds_mkApps_frozen dk Γk (tProj q u pars sr c1) eq_refl spine s Hz rs) as (h' & l' & -> & rh & rl & Hzh).
  destruct (reds_proj_frozen dk _ _ _ _ _ _ _ Hzh rh) as (c1' & -> & rc).
  pose proof (frozen_proj_inner _ _ _ _ _ _ Hzh) as Hzc.
  rewrite LazyReadbackFacts.trbw_accu in EU. cbn [LazyReadback.trbw_atom] in EU.
  destruct (LazyReadback.trbw w0) as [uw|] eqn:Euw; [|discriminate].
  destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate]. injection EU as <-.
  rewrite LazyReadbackWhnf.img_spine_nonatom in EI by first [intros ? ? ?; discriminate | reflexivity].
  rewrite trans_mkApps in EI. cbn [LazyReadback.il_to_tterm trans] in EI.
  destruct (tmkApps_inj _ _ _ _ EI eq_refl eq_refl) as [Eh' Eargs]. injection Eh' as Eq Ec.
  cbn [vspine vhead_val].
  assert (Ecs' : uw = cnn c1').
  { rewrite LazyReadbackFacts.trbw_accu in Ecs. cbn [LazyReadback.trbw_atom] in Ecs. rewrite Euw, Eus in Ecs.
    injection Ecs as Ecs.
    assert (E2 : ts 0 (trans (tProj q u pars sr c1')) = IL.Iproj (LazyFront.tb_proj tb q) (ts 0 (trans c1')))
      by (cbn [trans]; apply LazyReflect.tr_proj).
    destruct (canon_spine (ta := IL.Iproj p uw) (h' := tProj q u pars sr c1') ltac:(intros ? ? ?; discriminate)
      ltac:(rewrite E2; intros ? ? ?; discriminate) Ecs) as [E1 _].
    rewrite E2 in E1. injection E1 as _ E1. exact E1. }
  destruct (leaves_spine HLs) as [HLs1 _]. cbn [trans] in HLs1. rewrite LazyReflect.lv_proj in HLs1.
  apply Forall_cons_iff in HLs1 as [_ HLs1]. apply Forall_cons_iff in HLs1 as [_ HLs1].
  apply (IH c1 c1' _ t _ hc HLc Hw0 Ht0 Hdw (ex_intro _ uw (conj Euw Ec)) ltac:(rewrite Euw, Ecs'; reflexivity) HLs1 rc Hzc); [|exact I].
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
Lemma whne_trans_head {Σ' Γ' w th targs} : EngineSpec.whne_s Σ' Γ' w -> trans w = Ast.mkApps th targs -> Ast.isApp th = false ->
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

Lemma canon_prod_whne {r B na A B' tas} : typing Σ Γr r B -> EngineSpec.whne_s Σk Γk r ->
  cnn r = IL.mkIApps (IL.Iprod na A B') tas -> False.
Proof.
  intros hr H Ec. pose proof (pfrag_r hr) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans r) (IL.Iprod na A B') tas (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) Ec) as (th & targs & Es & Hna & Eh & _).
  pose proof pf as pf'. rewrite Es in pf'. destruct (LazyEngineFrag.pfrag_mkApps _ _ _ Hna pf') as [pfh _].
  destruct (LazyEngineFrag.ts_inv_prod declarations tb lvl 0 th na A B' (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (A0 & B0 & ->).
  exact (whne_trans_head H Es eq_refl I).
Qed.

Lemma canon_lam_whne {r B na A b tas} : typing Σ Γr r B -> EngineSpec.whne_s Σk Γk r ->
  cnn r = IL.mkIApps (IL.Ilam na A b) tas -> False.
Proof.
  intros hr H Ec. pose proof (pfrag_r hr) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans r) (IL.Ilam na A b) tas (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) Ec) as (th & targs & Es & Hna & Eh & _).
  pose proof pf as pf'. rewrite Es in pf'. destruct (LazyEngineFrag.pfrag_mkApps _ _ _ Hna pf') as [pfh _].
  destruct (LazyReflect.ts_inv_lam declarations tb lvl 0 th na A b (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (A0 & b0 & -> & _).
  exact (whne_trans_head H Es eq_refl I).
Qed.

Lemma canon_ctor_whne {r B c tas} : typing Σ Γr r B -> EngineSpec.whne_s Σk Γk r ->
  cnn r = IL.mkIApps (IL.Ictor c) tas -> False.
Proof.
  intros hr H Ec. pose proof (pfrag_r hr) as pf.
  destruct (LazyReflect.ts_inv_ctor declarations tb lvl 0 (trans r) c tas (LazyFrontOk.pfrag_rfrag _ _ pf) Ec) as (i & k & u & targs & Es & _).
  exact (whne_trans_head H Es eq_refl I).
Qed.

Lemma whne_rel_inv {Σ' Γ' i} : EngineSpec.whne_s Σ' Γ' (tRel i) -> option_map decl_body (nth_error Γ' i) = Some None.
Proof.
  intros H. remember (tRel i) as x eqn:Ex. destruct H; try discriminate; try mkneq. injection Ex as ->. assumption.
Qed.

Lemma whne_const_inv {Γ' c u} : EngineSpec.whne_s Σk Γ' (tConst c u) ->
  ∑ decl, declared_constant Σk c decl × (decl.(cst_body) = None).
Proof.
  intros H. remember (tConst c u) as x eqn:Ex. destruct H; try discriminate; try mkneq.
  injection Ex as -> ->. exists decl. split; assumption.
Qed.

(** A frozen variable or constant does not reduce. *)
Lemma reds_rel_whne {Γ' i t} : EngineSpec.whne_s Σk Γ' (tRel i) -> reds_a Σk Γ' (tRel i) t -> t = tRel i.
Proof.
  intros H rs. remember (tRel i) as x eqn:Ex. destruct rs as [x|x y z r rs]; [reflexivity|]. subst x. exfalso.
  pose proof (whne_rel_inv H) as Eb.
  remember (tRel i) as x0 eqn:Ex0. destruct r; try discriminate; try mkneq.
  injection Ex0 as ->. rewrite e in Eb. cbn in Eb. rewrite e0 in Eb. discriminate.
Qed.

Lemma reds_const_whne {Γ' c u t} : EngineSpec.whne_s Σk Γ' (tConst c u) -> reds_a Σk Γ' (tConst c u) t -> t = tConst c u.
Proof.
  intros H rs. remember (tConst c u) as x eqn:Ex. destruct rs as [x|x y z r rs]; [reflexivity|]. subst x. exfalso.
  destruct (whne_const_inv H) as (decl' & D' & Eb).
  remember (tConst c u) as x0 eqn:Ex0. destruct r; try discriminate; try mkneq.
  injection Ex0 as -> ->.
  pose proof (VGDeclInj.di_cst _ dk _ _ _ d D') as ->.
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

Lemma Hng : forall a, LazyFrontFacts.tbl_mem (LazyFront.lp_lists (vp_P P)) (LazyFront.Latom a) ->
  GIdx.gidx_to_nat (LazyFront.tb_atom T a) < LazyFront.lp_ng (vp_P P).
Proof. pose proof Hc as (_ & Er & _). exact (VGInstance.f_ng P Er). Qed.

Lemma atom_hyp_view j args acc : L (LazyFront.Latom (LazyFront.AHyp j)) -> j < #|Γ| ->
  vspine P (Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AHyp j))) args) acc = (HLevel (#|Γ| - 1 - j), cons_app args acc) /\
  vhead_val P (Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AHyp j))) args) = Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AHyp j))) [].
Proof.
  intros HLj Hj. pose proof (vctx_len Hc) as Hl. pose proof (VGView.L_inv P Γ FO_Γ _ HLj) as Hi.
  cbn [LazyReadbackTrans.leaf_inv] in Hi.
  cbn [vspine vhead_val]. unfold atom_view.
  destruct (Nat.ltb_spec j (#|Γ| - #|vp_ctx P|)) as [Hjk|Hjk].
  - assert (Eb : LazyFront.tb_atom tb (LazyFront.AHyp j) = GIdx.gidx_add_nat (LazyFront.lp_ngi (vp_P P)) (#|Γ| - #|vp_ctx P| - 1 - j))
      by exact (ValueDepth.tb_at_binder T _ _ j Hjk).
    rewrite Eb, GIdx.gidx_leb_spec, GIdx.gidx_to_nat_add.
    destruct (Nat.leb_spec (GIdx.gidx_to_nat (LazyFront.lp_ngi (vp_P P))) (GIdx.gidx_to_nat (LazyFront.lp_ngi (vp_P P)) + (#|Γ| - #|vp_ctx P| - 1 - j))); [|lia].
    rewrite GIdx.gidx_diff_spec, GIdx.gidx_to_nat_add.
    split; [f_equal; f_equal; lia|reflexivity].
  - assert (Eb : LazyFront.tb_atom tb (LazyFront.AHyp j) = LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx P|))))
      by exact (ValueDepth.tb_at_hyp T _ _ j Hjk).
    rewrite Eb in Hi |- *. cbn in HLj. destruct HLj as [Hlt|[_ HL0]]; [lia|].
    pose proof (Hng _ HL0) as Hg.
    rewrite GIdx.gidx_leb_spec, vngi_nat. destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P P)) (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx P|)))))); [lia|].
    unfold vtbd in Hi. cbn [ValueDepth.tb_at LazyFront.tb_atom_of] in Hi.
    rewrite GIdx.gidx_ltb_spec, vngi_nat in Hi.
    destruct (Nat.ltb_spec (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx P|))))) (LazyFront.lp_ng (vp_P P))); [|lia].
    destruct (LazyFront.tb_atom_of T (LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx P|))))) eqn:Ea; try discriminate.
    injection Hi as Hi. split; [f_equal; f_equal; lia|reflexivity].
Qed.

Lemma atom_const_view c u args acc : L (LazyFront.Latom (LazyFront.AConst c u)) ->
  vspine P (Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AConst c u))) args) acc = (HConst c u, cons_app args acc) /\
  vhead_val P (Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AConst c u))) args) = Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AConst c u))) [].
Proof.
  intros HLa. destruct (VGView.atom_loaded P Γ FO_Γ Hng (vctx_len Hc) _ HLa ltac:(discriminate)) as (Ea & Hg & Hi).
  cbn [vspine vhead_val]. unfold atom_view. rewrite Ea.
  rewrite GIdx.gidx_leb_spec, vngi_nat. destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P P)) (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.AConst c u)))); [lia|].
  rewrite Hi. split; reflexivity.
Qed.

(** The head value of a variable or constant atom, held at the head itself. *)
Lemma id_head_cw g h U' : ILLazyInv.twf_atom (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) (TAid g) ->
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
  intros r s acc t B hr HL Hw Ht Hd (U & EU & EI) Ecs HLs rs Hz Hfr Hlf. pose proof HS as (wfΣ' & hInj & translated).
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
    destruct (reds_mkApps_frozen dk Γk (tRel j) eq_refl spine s Hz rs) as (h' & l' & -> & rh & rl & Hzh).
    pose proof (reds_rel_whne (fst Hzh) rh) as ->.
    pose proof HLh as HLh0. rewrite LazyReflect.lv_rel in HLh. cbn in HLh.
    inversion HLh as [|? ? HLj _]; subst. rewrite Nat.sub_0_r in HLj.
    pose proof (VGView.L_inv P Γ FO_Γ _ HLj) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
        rewrite (VGFrozen.img_atom_spine tb _ _ ltac:(rewrite Hi; discriminate)), Hi in EI.
    rewrite trans_mkApps in EI. cbn [LazyReadback.atom_term trans] in EI.
    destruct (tmkApps_inj _ _ _ _ EI eq_refl eq_refl) as [_ Eargs].
    destruct (atom_hyp_view j args acc HLj Hj) as [Ev Ehv]. rewrite Ev, Ehv. cbn [fst snd].
    constructor. apply (vvo_head _ _ _ _ _ (tRel j) U').
    + replace (tRel j) with (tRel (#|Γ| - 1 - (#|Γ| - 1 - j))) by (f_equal; lia). apply vho_level. lia.
    + exact (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hh).
    + apply (id_head_cw _ (tRel j) U' Ha Eh HLh0 hh).
      pose proof (VGFrozen.img_atom_spine tb _ [] ltac:(rewrite Hi; discriminate)) as E0. rewrite Hi in E0. etransitivity; [exact E0|]. cbn. rewrite ?Nat.add_0_r. reflexivity.
    + rewrite map_map in Hds.
      apply (frame_app args spine l'); [exact Hargs|exact Hds|exact (spine_leaves _ _ eq_refl Hargs')
        |exact (spine_args_typed hr eq_refl)|exact rl|exists us; split; [exact Eus|exact Eargs]|exact Hfr].
  - exfalso. exact (whne_trans_head (fst Hz) Es eq_refl I).
  - (* a constant *)
    destruct (LazyEngineTyped.origin_spine hr Es eq_refl I) as [h [spine [U' [-> [eh [ess hh]]]]]].
    apply trans_const_inv in eh as ->.
    destruct (reds_mkApps_frozen dk Γk (tConst c u) eq_refl spine s Hz rs) as (h' & l' & -> & rh & rl & Hzh).
    pose proof (reds_const_whne (fst Hzh) rh) as ->.
    pose proof HLh as HLh0. rewrite LazyReflect.lv_const in HLh.
    inversion HLh as [|? ? HLa _]; subst.
    pose proof (VGView.L_inv P Γ FO_Γ _ HLa) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
    rewrite (VGFrozen.img_atom_spine tb _ _ ltac:(rewrite Hi; discriminate)), Hi in EI.
    rewrite trans_mkApps in EI. cbn [LazyReadback.atom_term trans] in EI.
    destruct (tmkApps_inj _ _ _ _ EI eq_refl eq_refl) as [_ Eargs].
    destruct (atom_const_view c u args acc HLa) as [Ev Ehv]. rewrite Ev, Ehv. cbn [fst snd].
    constructor. apply (vvo_head _ _ _ _ _ (tConst c u) U').
    + apply vho_const.
    + exact (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hh).
    + apply (id_head_cw _ (tConst c u) U' Ha Eh HLh0 hh).
      pose proof (VGFrozen.img_atom_spine tb _ [] ltac:(rewrite Hi; discriminate)) as E0. rewrite Hi in E0. etransitivity; [exact E0|]. cbn. rewrite ?Nat.add_0_r. reflexivity.
    + rewrite map_map in Hds.
      apply (frame_app args spine l'); [exact Hargs|exact Hds|exact (spine_leaves _ _ eq_refl Hargs')
        |exact (spine_args_typed hr eq_refl)|exact rl|exists us; split; [exact Eus|exact Eargs]|exact Hfr].
  - exfalso. exact (whne_trans_head (fst Hz) Es eq_refl I).
Qed.

(** *** Shapes that are never frozen-witnessed *)

(** The program's flags have β and ζ on (the instance runs il2 at
    [lazy_flags]): a closure or let accumulator is not well formed. *)
Lemma F_beta : ILRed.f_beta (vF P) = true.
Proof. pose proof Hc as (_ & Er & _). exact (f_vbeta P Er). Qed.

Lemma F_zeta : ILRed.f_zeta (vF P) = true.
Proof. pose proof Hc as (_ & Er & _). exact (f_vzeta P Er). Qed.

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
  intros _ r s acc t B hr HL Hw Ht Hd _ _ _ _ Hz _. exfalso.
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
  intros r s acc t B hr HL Hw Ht Hd _ _ _ _ Hz _. exfalso.
  assert (Hd2 : exists tas, IL.mkIApps (IL.Ictor c) tas = cnn r).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda; subst. exists tas. reflexivity. }
  destruct Hd2 as (tas & E). exact (canon_ctor_whne hr (fst Hz) (eq_sym E)).
Qed.

Lemma vh_block c np bt prho fs : VHn (Tblock c np bt prho fs).
Proof.
  intros r s acc t B hr HL Hw Ht Hd _ _ _ _ Hz _. exfalso.
  assert (Hd2 : exists tas, IL.mkIApps (IL.Ictor c) tas = cnn r).
  { inversion Hd as [| | | | |? ? ? ? ? es ts0 _ _ _ E1 E2| |]; subst. eexists. reflexivity. }
  destruct Hd2 as (tas & E). exact (canon_ctor_whne hr (fst Hz) (eq_sym E)).
Qed.

Lemma vh_prod na vA vB : VHn (Tprod na vA vB).
Proof.
  intros r s acc t B hr HL Hw Ht Hd _ _ _ _ Hz _. exfalso.
  assert (Hd2 : exists tA B', IL.Iprod na tA B' = cnn r).
  { inversion Hd as [| | | | | |? ? ? tA ? ? B' _ _ E1 E2|]; subst. exists tA, B'. reflexivity. }
  destruct Hd2 as (tA & B' & E). exact (canon_prod_whne (tas := []) hr (fst Hz) (eq_sym E)).
Qed.

Lemma vh_clos c rho : VHn (Tclos c rho).
Proof.
  intros r s acc t B hr HL Hw Ht Hd _ _ _ _ Hz _. exfalso.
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
Proof. intros r s acc t B hr HL Hw. exfalso. exact (ILLazyInv.twf_not_bot _ _ _ _ _ Hw). Qed.

(** *** Partial applications *)

(** (As [VGHeadFixed.dsubst_fix_rel].) *)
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

Lemma trans_cofix_inv h m0 i : trans h = Ast.tCoFix m0 i -> ∑ m, (h = tCoFix m i) × (m0 = map OriginSyntactic.tred_erased_def m).
Proof.
  intros E. destruct h; try (rewrite OriginSyntactic.tred_trans_cofix in E; injection E as E1 E2; subst; eexists; split; reflexivity).
  all: exfalso; cbn in E; try discriminate; trans_head_inv E.
Qed.

Lemma ts_fix_eq m i : cnn (tFix m i) = IL.Ifix (map (fun df => (TemplateBasicAst.dname df, ts 0 (TemplateBasicAst.dtype df),
      TemplateBasicAst.rarg df, ts (#|map OriginSyntactic.tred_erased_def m| + 0) (TemplateBasicAst.dbody df)))
      (map OriginSyntactic.tred_erased_def m)) i.
Proof. change (cnn (tFix m i)) with (ts 0 (trans (tFix m i))). rewrite OriginSyntactic.tred_trans_fix. apply LazyReflect.tr_fix. Qed.

(** A frozen fixpoint application seen from its head: [HFix] with the
    block's components, the arguments as the first frame. *)
Lemma fix_head_view mfix rho i vs es es' tas us r s acc t B :
  typing Σ Γr r B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans r)) ->
  Forall twf rho -> IL.iclosed #|rho| (IL.Ifix mfix i) = true -> IL.ifix_ok (IL.Ifix mfix i) = true -> Forall twf vs ->
  ILLazyDecode.tdecs rho es -> ILLazyDecode.tdecs vs tas -> IL.mkIApps (ILDecode.dsubst es 0 (IL.Ifix mfix i)) tas = cnn r ->
  LazyReadback.trbws rho = Some es' -> LazyReadback.trbws vs = Some us ->
  IL.mkIApps (ILDecode.dsubst es' 0 (IL.Ifix mfix i)) us = cnn s ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans s)) ->
  reds_a Σk Γk r s -> frozen (Σ := Σk) Γk r -> vframes_of Σ declarations P Γ s acc t -> lead_free acc ->
  (ILRed.fix_rel_ok mfix i = false \/ forall d, nth_error mfix i = Some d -> #|vs| <= IL.fd_rarg d) ->
  ∥ vview_of Σ declarations P Γ t (HFix (fix_vals P mfix rho) i) (cons_app vs acc) (Tfix mfix rho i) ∥.
Proof.
  intros hr HL Hrho Hcl Hfx Hvs Hes Htas ETr Hes' Hus Ecs HLs rs Hz Hfr Hlf Hcase. pose proof HS as (wfΣ' & hInj & translated).
  rewrite ILStepCalc.dsubst_fix in ETr, Ecs. pose proof (pfrag_r hr) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans r) (IL.Ifix (ILStepCalc.fix_dec es mfix) i) tas
    (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym ETr)) as (th & targs & Es & Hna & Eh & Etas).
  pose proof pf as pf'. rewrite Es in pf'. destruct (LazyEngineFrag.pfrag_mkApps _ _ _ Hna pf') as [pfh _].
  destruct (LazyReflect.ts_inv_fix declarations tb lvl 0 th (ILStepCalc.fix_dec es mfix) i (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (mfix0 & -> & _).
  destruct (LazyEngineTyped.origin_spine hr Es eq_refl I) as [h [spine [U' [-> [eh [ess hh]]]]]].
  destruct (trans_fix_inv _ _ _ eh) as (m & -> & _).
  destruct (reds_mkApps_frozen dk Γk (tFix m i) eq_refl spine s Hz rs) as (h' & l' & -> & rh & rl & Hzh).
  destruct (reds_fix_inv _ _ _ _ rh) as (m' & -> & fc).
  pose proof (reds_typing hr rs) as hs.
  destruct (PCUICAnnotatedSpine.annotated_mkApps_head hs) as [U'' hh'].
  destruct (canon_spine (ta := IL.Ifix (ILStepCalc.fix_dec es' mfix) i) (h' := tFix m' i)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ? E; rewrite OriginSyntactic.tred_trans_fix, LazyReflect.tr_fix in E; discriminate E) Ecs) as [Eh' Eus].
  destruct (canon_spine (ta := IL.Ifix (ILStepCalc.fix_dec es mfix) i) (h' := tFix m i)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ? E; rewrite OriginSyntactic.tred_trans_fix, LazyReflect.tr_fix in E; discriminate E) ETr) as [Eh0 Etas0].
  destruct (leaves_spine HLs) as [HLh' HLl'].
  destruct (leaves_spine HL) as [HLh HLl].
  rewrite <- ILStepCalc.dsubst_fix in Eh', Eh0.
  assert (Hi : i < #|mfix|).
  { destruct (inversion_tFix hh) as (decl & _ & _ & Ed & _).
    destruct (Nat.ltb_spec i #|mfix|) as [|Hge]; [assumption|]. exfalso.
    rewrite ILStepCalc.dsubst_fix, OriginSyntactic.tred_trans_fix, LazyReflect.tr_fix in Eh0. injection Eh0 as Eh0.
    apply (f_equal (@length _)) in Eh0. rewrite ILStepCalc.length_fix_dec, !length_map in Eh0.
    pose proof (nth_error_Some_length Ed). lia. }
  destruct (frame_app_lead vs spine l' (tFix m' i) acc t Hvs ltac:(rewrite <- Etas0; exact Htas) HLl
    (spine_args_typed hr eq_refl) rl ltac:(exists us; split; [exact Hus|rewrite Eus;
      apply args_img; [exact (spine_args_typed hs eq_refl)|exact HLl']]) Hfr Hlf) as [D ED].
  constructor. apply (vvo_fix _ _ _ _ _ _ m' i U'' _ _ D).
  - exact (fix_block mfix rho i es es' m m' U' U'' Hrho Hcl Hfx Hes Hes' hh hh' HLh HLh' fc Eh0 Eh').
  - exact (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hh').
  - apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ (tFix m i) (tFix m' i)).
    split; [constructor; assumption|]. split.
    { split; [|exact HLh]. change (cnn (tFix m i)) with (ts 0 (trans (tFix m i))). rewrite <- Eh0. constructor; assumption. }
    split; [eexists; exact hh|]. split; [exact rh|].
    exists (ILDecode.dsubst es' 0 (IL.Ifix mfix i)). split; [rewrite LazyReadbackFacts.trbw_fix, Hes'; reflexivity|].
    rewrite Eh'. exact (img_canon hh' HLh').
  - (* the leading run: below the recursive index, or its argument irrelevant *)
    rewrite ED. intros narg fn arg Unf Hn.
    destruct (nth_error mfix i) as [[[[na ty] ra] b]|] eqn:Ed; [|apply nth_error_None in Ed; lia].
    destruct Hcase as [Hrel|Hlen].
    + pose proof (VGFrozen.fix_arg_relevance wfΣ' hInj hs Unf Hn) as Hra.
      destruct (relevance_of_sort (aa_sdom arg)) eqn:Er; [exfalso|reflexivity].
      assert (Ef' : ILStepCalc.fix_dec es' mfix = LazyReflect.fixmap declarations tb lvl 0 (map OriginSyntactic.tred_erased_def m')).
      { pose proof Eh' as E. rewrite ILStepCalc.dsubst_fix, OriginSyntactic.tred_trans_fix, LazyReflect.tr_fix in E. injection E as E. exact E. }
      pose proof (pfrag_r hh') as pfm. rewrite OriginSyntactic.tred_trans_fix in pfm.
      pose proof (LazyReflect.fix_rel_ok_ts_conv declarations tb lvl 0 _ i
        (rfrag_fix_types _ _ (LazyFrontOk.pfrag_rfrag _ _ pfm)) Hra) as Hok.
      rewrite <- Ef' in Hok.
      destruct (LazyReadbackFacts.fix_dec_nth es' mfix i _ Ed) as (d' & Ed' & _ & Hrd).
      rewrite (LazyReadbackFacts.fix_tele_nth mfix i _ Hfx Ed) in Hrd.
      unfold ILRed.fix_rel_ok in Hok, Hrel. rewrite Ed' in Hok. rewrite Ed in Hrel. rewrite (Hrd eq_refl) in Hok.
      congruence.
    + exfalso. pose proof (Hlen _ eq_refl) as Hl. cbn [IL.fd_rarg] in Hl.
      destruct (fix_code_nth es' mfix m' i i na ty ra b Eh' Ed) as (_ & dm & Edm & _ & Era & _).
      unfold unfold_fix in Unf. rewrite Edm in Unf. injection Unf as <- _.
      apply nth_error_Some_length in Hn.
      pose proof (LazyReadbackFacts.trbws_length _ _ Hus) as Elu. rewrite Eus, length_map in Elu. lia.
Qed.

(** A partial application.  A closure applied is a λ (never frozen); a
    fixpoint applied past its recursive argument (the skip bit) has a
    relevant constructor there, a fix redex (never frozen).  The
    fixpoint below its recursive argument ([skip = false]) is the case
    left to the caller. *)
Lemma vh_pap f args skip : (forall mfix rho i, f = Tfix mfix rho i -> skip = false -> VHn (Tpap f args skip)) ->
  VHn (Tpap f args skip).
Proof.
  intros Hfix r s acc t B hr HL Hw Ht Hd EU Ecs HLs rs Hz Hfr Hlf. pose proof HS as (wfΣ' & hInj & translated).
  inversion Hw as [|? ? ? Hwf Hargs Hpap| | | | |]; subst.
  destruct f as [c rho| |mfix rho i| | | | |]; cbn in Hpap; try contradiction.
  - (* a closure *)
    exfalso. inversion Hwf as [? ? _ _ _ Hl| | | | | |]; subst.
    destruct c as [| | |na A b| | | | | | | |]; try discriminate Hl.
    assert (Hd2 : exists es tas, IL.mkIApps (ILDecode.dsubst es 0 (IL.Ilam na A b)) tas = cnn r).
    { inversion Hd as [|? ? ? tf tas Hdf Hds E1 E2| | | | | |]; subst.
      inversion Hdf as [? ? es _ _ _ E3 E4| | | | | | |]; subst. exists es, tas. reflexivity. }
    destruct Hd2 as (es & tas & E). rewrite ILStepCalc.dsubst_lam in E. exact (canon_lam_whne hr (fst Hz) (eq_sym E)).
  - destruct skip; [|exact (Hfix mfix rho i eq_refl eq_refl r s acc t B hr HL Hw Ht Hd EU Ecs HLs rs Hz Hfr Hlf)].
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
    pose proof (VGFrozen.fix_arg_relevance wfΣ' hInj hr Unf Earg) as Hra. rewrite <- Em0, Hrel0 in Hra.
    injection Hra as Hra.
    pose proof (frozen_fix_arg _ _ _ _ _ _ _ Hz Unf Earg (eq_sym Hra)) as Hza.
    pose proof (fst (OriginReady.spine_argument_typing hr Earg)) as harg.
    destruct a as [| | | |c np bt prho fs| |[|n| | | | | |] aargs|]; try discriminate Hca.
    + inversion Hda as [| | | | |? ? ? ? ? es' ts0 _ _ _ E1 E2| |]; subst.
      exact (canon_ctor_whne harg (fst Hza) (eq_sym E2)).
    + assert (Hd3 : exists tas', IL.mkIApps (IL.Ictor n) tas' = cnn arg.(aa_arg)).
      { inversion Hda as [| | | | | | |? ? ta' tas' Hda' _ E1 E2]. inversion Hda'; subst. exists tas'. exact E2. }
      destruct Hd3 as (tas' & E3). exact (canon_ctor_whne harg (fst Hza) (eq_sym E3)).
Qed.

Lemma vh_fix mfix rho i : VHn (Tfix mfix rho i).
Proof.
  intros r s acc t B hr HL Hw Ht Hd _ Ecs HLs rs Hz Hfr Hlf.
  inversion Hw as [| |? ? ? Hrho Hcl Hfx| | | |]; subst.
  assert (Hd2 : exists es, ILLazyDecode.tdecs rho es /\ ILDecode.dsubst es 0 (IL.Ifix mfix i) = cnn r).
  { inversion Hd as [| |? ? ? es Hes _ _ E1 E2| | | | |]. exists es. split; [exact Hes|first [reflexivity|exact E2]]. }
  destruct Hd2 as (es & Hes & ETr).
  rewrite LazyReadbackFacts.trbw_fix in Ecs. destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees; [|discriminate].
  apply some_eq in Ecs.
  cbn [vspine vhead_val].
  exact (fix_head_view mfix rho i [] es es' [] [] r s acc t B hr HL Hrho Hcl Hfx (Forall_nil _) Hes
    ILLazyDecode.tds_nil ETr Ees eq_refl Ecs HLs rs Hz Hfr Hlf (or_intror (fun d _ => le_0_n _))).
Qed.

Lemma vh_pap_fix mfix rho i args : VHn (Tpap (Tfix mfix rho i) args false).
Proof.
  intros r s acc t B hr HL Hw Ht Hd _ Ecs HLs rs Hz Hfr Hlf.
  inversion Hw as [|? ? ? Hwf Hargs Hpap| | | | |]; subst.
  inversion Hwf as [| |? ? ? Hrho Hcl Hfx| | | |]; subst.
  assert (Hd2 : exists es tas, ILLazyDecode.tdecs rho es /\ ILLazyDecode.tdecs args tas /\
     IL.mkIApps (ILDecode.dsubst es 0 (IL.Ifix mfix i)) tas = cnn r).
  { inversion Hd as [|? ? ? tf tas Hdf Hds E1 E2| | | | | |]; subst.
    inversion Hdf as [| |? ? ? es Hes _ _ E3 E4| | | | |]; subst. exists es, tas.
    split; [exact Hes|split; [exact Hds|first [reflexivity|assumption]]]. }
  destruct Hd2 as (es & tas & Hes & Hds & ETr).
  rewrite LazyReadbackFacts.trbw_pap in Ecs.
  destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate].
  rewrite LazyReadbackFacts.trbw_fix in Ecs.
  destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees; [|discriminate]. apply some_eq in Ecs.
  cbn [vspine vhead_val].
  apply (fix_head_view mfix rho i args es es' tas us r s acc t B hr HL Hrho Hcl Hfx Hargs Hes
    Hds ETr Ees Eus Ecs HLs rs Hz Hfr Hlf).
  right. intros d Ed. destruct Hpap as (d0 & Ed0 & Hl). rewrite Ed in Ed0. injection Ed0 as <-. exact Hl.
Qed.

Lemma vh_pap' f args skip : VHn (Tpap f args skip).
Proof. apply vh_pap. intros mfix rho i -> ->. apply vh_pap_fix. Qed.

(** *** A blocked fixpoint *)

Lemma vh_afix r0 fp args : VHn r0 -> VHn (Taccu (TAfix r0 fp) args).
Proof.
  intros IH r s acc t B hr HL Hw Ht Hd _ Ecs HLs rs Hz Hfr Hlf. pose proof HS as (wfΣ' & hInj & translated).
  inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  inversion Ha as [| | | |? mfix rho i pre d0 Hr0 Hfx Hpre Ed Hlpre Hnc| | |]; subst.
  inversion Hfx as [| |? ? ? Hrho Hcl Hfxo| | | |]; subst.
  destruct d0 as [[[na0 ty0] ra0] b0]. cbn [IL.fd_rarg] in Hlpre.
  assert (Hd2 : exists tr es tpre tas, ILLazyDecode.tdec r0 tr /\ ILLazyDecode.tdecs rho es /\
    ILLazyDecode.tdecs pre tpre /\ ILLazyDecode.tdecs args tas /\
    IL.mkIApps (IL.Iapp (IL.mkIApps (ILDecode.dsubst es 0 (IL.Ifix mfix i)) tpre) tr) tas = cnn r).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2].
    inversion Hda as [| | | |? ? tr tfp Hdr Hdfp E3 E4| | |]; subst.
    inversion Hdfp as [|? ? ? tf tpre Hdf Hdpre E5 E6| | | | | |]; subst.
    inversion Hdf as [| |? ? ? es Hes _ _ E7 E8| | | | |]; subst.
    exists tr, es, tpre, tas. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [assumption|]. first [reflexivity|assumption]. }
  destruct Hd2 as (tr & es & tpre & tas & Hdr & Hes & Htpre & Htas & ETr).
  assert (Hflat : forall Y (l1 : list IL.il) y l2, IL.mkIApps (IL.Iapp (IL.mkIApps Y l1) y) l2 = IL.mkIApps Y (l1 ++ y :: l2)).
  { intros. rewrite <- IL.mkIApps_snoc, <- IL.mkIApps_app, <- app_assoc. reflexivity. }
  rewrite Hflat in ETr.
  rewrite LazyReadbackFacts.trbw_accu, LazyReadbackFacts.trbw_afix in Ecs.
  destruct (LazyReadback.trbw r0) as [tr'|] eqn:Er0; [|discriminate].
  destruct (LazyReadback.trbw (Tfix mfix rho i)) as [yf|] eqn:Ef; [|discriminate].
  destruct (LazyReadback.trbws pre) as [tpre'|] eqn:Epre; [|discriminate].
  destruct (LazyReadback.trbws args) as [xs'|] eqn:Exs; [|discriminate]. apply some_eq in Ecs.
  pose proof Ef as Ef'. rewrite LazyReadbackFacts.trbw_fix in Ef'.
  destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees; [|discriminate]. apply some_eq in Ef'. subst yf.
  rewrite Hflat in Ecs.
  pose proof (pfrag_r hr) as pf.
  rewrite ILStepCalc.dsubst_fix in ETr.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans r) (IL.Ifix (ILStepCalc.fix_dec es mfix) i) _
    (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym ETr)) as (th & targs & Es & Hna & Eh & Etas).
  pose proof pf as pf'. rewrite Es in pf'. destruct (LazyEngineFrag.pfrag_mkApps _ _ _ Hna pf') as [pfh _].
  destruct (LazyReflect.ts_inv_fix declarations tb lvl 0 th (ILStepCalc.fix_dec es mfix) i (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh)
    as (mfix0 & -> & Em').
  destruct (LazyEngineTyped.origin_spine hr Es eq_refl I) as [h [spine [U' [-> [eh [ess hh]]]]]].
  destruct (trans_fix_inv _ _ _ eh) as (m & -> & Em0).
  destruct (reds_mkApps_frozen dk Γk (tFix m i) eq_refl spine s Hz rs) as (h' & l' & -> & rh & rl & Hzh).
  destruct (reds_fix_inv _ _ _ _ rh) as (m' & -> & fc).
  pose proof (reds_typing hr rs) as hs.
  rewrite ILStepCalc.dsubst_fix in Ecs.
  destruct (canon_spine (ta := IL.Ifix (ILStepCalc.fix_dec es' mfix) i) (h' := tFix m' i) ltac:(intros ? ? ?; discriminate)
    ltac:(intros ? ? E; rewrite OriginSyntactic.tred_trans_fix, LazyReflect.tr_fix in E; discriminate E) Ecs) as [Eh' Eus].
  destruct (canon_spine (ta := IL.Ifix (ILStepCalc.fix_dec es mfix) i) (h' := tFix m i) ltac:(intros ? ? ?; discriminate)
    ltac:(intros ? ? E; rewrite OriginSyntactic.tred_trans_fix, LazyReflect.tr_fix in E; discriminate E) ETr) as [Eh0 Etas0].
  rewrite <- ILStepCalc.dsubst_fix in Eh', Eh0.
  destruct (leaves_spine HLs) as [HLh' HLl'].
  destruct (leaves_spine HL) as [HLh HLl].
  pose proof (ILLazyDecode.tdecs_length _ _ Htpre) as Elp.
  pose proof (LazyReadbackFacts.trbws_length _ _ Epre) as Elp'.
  symmetry in Etas0. destruct (map_split_mid _ _ _ _ _ Etas0) as (sp1 & arg & sp2 & -> & E1 & E2 & E3).
  cbn beta in E2.
  destruct (All2_split_mid _ _ _ _ rl) as (l1 & arg' & l2 & -> & rl1 & [Earg ra] & rl2).
  rewrite map_app in Eus. cbn [map] in Eus.
  assert (El1 : #|tpre'| = #|map (fun a => cnn a.(aa_arg)) l1|).
  { rewrite length_map. pose proof (All2_length rl1). pose proof (f_equal (@length _) E1). rewrite length_map in *. lia. }
  destruct (app_cons_inj _ _ _ _ _ _ El1 Eus) as (Eu1 & Eu2 & Eu3).
  pose proof (spine_args_typed hr eq_refl) as Hsp. apply All_app in Hsp as [Hsp1 Hsp2]. inversion Hsp2 as [|? ? _ Hsp3].
  pose proof (spine_args_typed hs eq_refl) as Hlt. apply All_app in Hlt as [Hlt1 Hlt2]. inversion Hlt2 as [|? ? _ Hlt3].
  apply Forall_app in HLl as [HLl1 HLl2]. apply Forall_cons_iff in HLl2 as [HLa HLl3].
  apply Forall_app in HLl' as [HLl1' HLl2']. apply Forall_cons_iff in HLl2' as [HLa' HLl3'].
  assert (Hl1 : #|l1| = #|sp1|) by (symmetry; exact (All2_length rl1)).
  assert (Hsp1l : #|sp1| = #|pre|) by (pose proof (f_equal (@length _) E1); rewrite length_map in *; lia).
  cbn [vspine vhead_val]. unfold ILRed.fix_rel_ok. rewrite Ed. destruct (ILRed.fd_rel_ok (na0, ty0, ra0, b0)) eqn:Erel.
  2:{ (* an irrelevant recursive argument: the fixpoint is the head *)
    cbn [fst snd].
    apply (fix_head_view mfix rho i (pre ++ r0 :: args) es es' (tpre ++ tr :: tas) (tpre' ++ tr' :: xs') _ (mkApps (tFix m' i) (l1 ++ arg' :: l2)) acc t B
      hr HL Hrho Hcl Hfxo).
    - apply (proj2 (List.Forall_app _ _ _)). split; [exact Hpre|constructor; [exact Hr0|exact Hargs]].
    - exact Hes.
    - apply ILLazyDecode.tdecs_app; [exact Htpre|constructor; [exact Hdr|exact Htas]].
    - rewrite ILStepCalc.dsubst_fix. exact ETr.
    - exact Ees.
    - apply LazyReadbackFacts.trbws_app; [exact Epre|]. rewrite LazyReadbackFacts.trbws_cons, Er0, Exs. reflexivity.
    - rewrite ILStepCalc.dsubst_fix. exact Ecs.
    - exact HLs.
    - exact rs.
    - exact Hz.
    - exact Hfr.
    - exact Hlf.
    - left. unfold ILRed.fix_rel_ok. rewrite Ed. exact Erel. }
  (* a relevant recursive argument: descend *)
  destruct (Hnc ltac:(pose proof Hc as (_ & Er & _); exact (f_vfix P Er)) eq_refl) as [_ Ht0].
  destruct (dsubst_fix_rel' es mfix i _ Ed Erel) as (mfix'' & d' & Edf & _ & _ & Hrel').
  rewrite ILStepCalc.dsubst_fix in Edf. injection Edf as <-.
  assert (Hrel0 : TemplateRed.tred_fix_relevance mfix0 i = Some Relevant).
  { apply (LazyReflect.fix_rel_ok_ts declarations tb lvl 0); [exact (rfrag_fix_types _ _ (LazyFrontOk.pfrag_rfrag _ _ pfh))|].
    replace (LazyReflect.fixmap declarations tb lvl 0 mfix0) with (ILStepCalc.fix_dec es mfix) by (rewrite Em'; reflexivity).
    exact Hrel'. }
  destruct (fix_code_nth es mfix m i i _ _ _ _ Eh0 Ed) as (_ & dm & Edm & _ & Era & _ & _).
  assert (Unf : unfold_fix m i = Some (rarg dm, subst0 (fix_subst m) (dbody dm))) by (unfold unfold_fix; rewrite Edm; reflexivity).
  assert (Earg0 : nth_error (sp1 ++ arg :: sp2) (rarg dm) = Some arg).
  { replace (rarg dm) with #|sp1| by lia. apply nth_error_mid_eq. }
  pose proof (VGFrozen.fix_arg_relevance wfΣ' hInj hr Unf Earg0) as Hra. rewrite <- Em0, Hrel0 in Hra.
  injection Hra as Hra.
  pose proof (frozen_fix_arg _ _ _ _ _ _ _ Hz Unf Earg0 (eq_sym Hra)) as Hza.
  pose proof (fst (OriginReady.spine_argument_typing hr Earg0)) as harg.
  pose proof (fst (OriginReady.spine_argument_typing hs (nth_error_mid_eq l1 l2 arg'))) as harg'.
  apply (IH (aa_arg arg) (aa_arg arg') _ t _ harg HLa Hr0 Ht0).
  - rewrite E2. exact Hdr.
  - exists tr'. split; [exact Er0|]. rewrite Eu2. exact (img_canon harg' HLa').
  - rewrite Er0, Eu2. reflexivity.
  - exact HLa'.
  - exact ra.
  - exact Hza.
  - rewrite mkApps_app in Hfr. cbn [mkApps] in Hfr. unfold mkApp in Hfr.
    apply vfr_fix with (na := aa_name arg') (sA := aa_sdom arg') (sB := aa_scod arg') (A := aa_dom arg')
      (B := aa_cod arg') (f := mkApps (tFix m' i) l1).
    + (* the pending fixpoint *)
      pose proof (PCUICAnnotatedSpine.annotated_mkApps_head (f := mkApps (tFix m i) sp1) (args := arg :: sp2)
        ltac:(rewrite <- mkApps_app; exact hr)) as [U0 h0].
      pose proof (PCUICAnnotatedSpine.annotated_mkApps_head (f := mkApps (tFix m' i) l1) (args := arg' :: l2)
        ltac:(rewrite <- mkApps_app; exact hs)) as [U1 h1].
      destruct (PCUICAnnotatedSpine.annotated_mkApps_head (f := tFix m' i) (args := l1) h1) as [U2 h2].
      assert (Ecn : cnn (mkApps (tFix m i) sp1) = IL.mkIApps (ILDecode.dsubst es 0 (IL.Ifix mfix i)) tpre).
      { change (cnn (mkApps (tFix m i) sp1)) with (ts 0 (trans (mkApps (tFix m i) sp1))).
        rewrite trans_mkApps, LazyReflect.tr_mkApps, map_map. f_equal; [exact (eq_sym Eh0)|exact E1]. }
      assert (Ecn' : cnn (mkApps (tFix m' i) l1) = IL.mkIApps (ILDecode.dsubst es' 0 (IL.Ifix mfix i)) tpre').
      { change (cnn (mkApps (tFix m' i) l1)) with (ts 0 (trans (mkApps (tFix m' i) l1))).
        rewrite trans_mkApps, LazyReflect.tr_mkApps, map_map. f_equal; [exact (eq_sym Eh')|exact (eq_sym Eu1)]. }
      apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ (mkApps (tFix m i) sp1) (mkApps (tFix m' i) l1)).
      split.
      { constructor; [exact Hfx|exact Hpre|]. cbn. exists (na0, ty0, ra0, b0). split; [exact Ed|]. cbn. lia. }
      split.
      { split; [|exact (leaves_mkApps_of HLh HLl1)]. rewrite Ecn.
        constructor; [|exact Htpre]. constructor; [exact Hes|exact Hcl|exact (nth_error_Some_length Ed)]. }
      split; [exists U0; exact h0|]. split; [exact (reds_mkApps_args _ _ _ _ rh rl1)|].
      exists (IL.mkIApps (ILDecode.dsubst es' 0 (IL.Ifix mfix i)) tpre'). split.
      { rewrite LazyReadbackFacts.trbw_pap, Epre, Ef. reflexivity. }
      rewrite <- Ecn'. exact (img_canon h1 (leaves_mkApps_of HLh' HLl1')).
    + apply (frame_app args sp2 l2); [exact Hargs|rewrite E3; exact Htas|exact HLl3|exact Hsp3|exact rl2| |exact Hfr].
      exists xs'. split; [exact Exs|]. rewrite Eu3. exact (args_img _ Hlt3 HLl3').
  - exact I.
Qed.

(** *** Case nodes *)

Lemma ctx_inst_typed {Γ0 args Δ} : ctx_inst (typing Σ) Γ0 args Δ -> All (fun a => ∑ T, typing Σ Γ0 a T) args.
Proof.
  induction 1 as [|na s0 T0 i inst Δ hi _ IH|na s0 b T0 inst Δ _ IH]; [constructor| |exact IH].
  constructor; [exists T0; exact hi|exact IH].
Qed.

Lemma case_leaves {ci0 p c brs0} : Forall L (LazyFront.leaves_at lvl declarations 0 (trans (tCase ci0 p c brs0))) ->
  L (LazyFront.Lind ci0.(ci_ind) (LazyFront.is_frozen (LazyFront.case_view declarations ci0
      (OriginSyntactic.tred_erased_predicate p) (map OriginSyntactic.tred_erased_branch brs0)))) /\
  L (LazyFront.Linst p.(puinst) (LazyFront.ninv (OriginSyntactic.tred_erased_predicate p))) /\
  Forall (fun x => Forall L (LazyFront.leaves_at lvl declarations 0 (trans x))) p.(pparams) /\
  Forall (fun x => Forall L (LazyFront.leaves_at lvl declarations 0 (trans x))) p.(pindices) /\
  Forall L (LazyFront.leaves_at lvl declarations #|p.(pcontext)| (trans p.(preturn))) /\
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans c)) /\
  Forall (fun br => Forall L (LazyFront.leaves_at lvl declarations #|br.(bcontext)| (trans br.(bbody)))) brs0.
Proof.
  rewrite OriginSyntactic.tred_trans_case, LazyReflect.lv_case. intros H.
  apply Forall_cons_iff in H as [H1 H]. apply Forall_cons_iff in H as [H2 H].
  cbn [OriginSyntactic.tred_erased_predicate Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst] in *.
  apply Forall_app in H as [H3 H]. apply Forall_app in H as [H4 H]. apply Forall_app in H as [H5 H].
  apply Forall_app in H as [H6 H]. apply Forall_app in H as [H7 _].
  assert (G : forall {X} (g : X -> list LazyFront.leaf) (l : list X), Forall L (concat (map g l)) ->
    Forall (fun x => Forall L (g x)) l).
  { intros X g l Hl. apply Forall_forall. intros x Hx. apply Forall_forall. intros y Hy.
    apply (proj1 (Forall_forall _ _) Hl). apply in_concat. exists (g x). split; [exact (in_map g _ _ Hx)|exact Hy]. }
  rewrite map_map in H3, H4, H7.
  split; [exact H1|]. split; [exact H2|]. split; [exact (G _ _ _ H3)|]. split; [exact (G _ _ _ H4)|].
  split; [rewrite length_map, Nat.add_0_r in H5; exact H5|]. split; [exact H6|].
  eapply Forall_impl; [exact (G _ _ _ H7)|]. intros br Hbr. cbn in Hbr. rewrite length_map, Nat.add_0_r in Hbr. exact Hbr.
Qed.

Lemma susp_holds rho es es' c x y B1 : Forall twf rho -> IL.iclosed #|rho| c = true -> IL.ifix_ok c = true ->
  ILLazyDecode.tdecs rho es -> LazyReadback.trbws rho = Some es' ->
  ILDecode.dsubst es 0 c = cnn x -> ILDecode.dsubst es' 0 c = cnn y ->
  typing Σ Γr x B1 -> (∑ B2, typing Σ Γr y B2) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans x)) -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans y)) ->
  reds_a Σk Γk x y -> holds (vsusp P c rho) y.
Proof.
  intros Hrho Hcl Hfx Hes Hes' E E' hx [B2 hy] HLx HLy rxy.
  apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ x y).
  split; [exact (vsusp_twf HS P Γ c rho Hc Hrho Hcl Hfx)|]. split.
  { split; [|exact HLx]. rewrite <- E. exact (vsusp_tdec P c rho es Hes Hcl). }
  split; [exists B1; exact hx|]. split; [exact rxy|].
  exists (ILDecode.dsubst es' 0 c). split; [unfold vsusp; rewrite LazyReadbackFacts.trbw_thunk, Hes'; reflexivity|].
  rewrite E'. exact (img_canon hy HLy).
Qed.

Lemma susp_list_holds rho es es' : forall xs ys cs, Forall twf rho ->
  forallb (IL.iclosed #|rho|) cs = true -> forallb IL.ifix_ok cs = true ->
  ILLazyDecode.tdecs rho es -> LazyReadback.trbws rho = Some es' ->
  map (ILDecode.dsubst es 0) cs = map (fun x => cnn x) xs -> map (ILDecode.dsubst es' 0) cs = map (fun x => cnn x) ys ->
  All (fun x => ∑ T, typing Σ Γr x T) xs -> All (fun x => ∑ T, typing Σ Γr x T) ys ->
  Forall (fun x => Forall L (LazyFront.leaves_at lvl declarations 0 (trans x))) xs ->
  Forall (fun x => Forall L (LazyFront.leaves_at lvl declarations 0 (trans x))) ys ->
  All2 (reds_a Σk Γk) xs ys ->
  Forall2 (fun v a => holds v a) (map (fun c => vsusp P c rho) cs) ys.
Proof.
  intros xs ys cs Hrho Hcl Hfx Hes Hes' E E' Hx Hy HLx HLy R. revert cs Hcl Hfx E E' Hx Hy HLx HLy.
  induction R as [|x y xs0 ys0 rxy R IH]; intros cs Hcl Hfx E E' Hx Hy HLx HLy.
  - destruct cs; [constructor|discriminate].
  - destruct cs as [|c cs]; [discriminate|]. cbn in Hcl, Hfx, E, E' |- *.
    apply andb_prop in Hcl as [Hc1 Hcl]. apply andb_prop in Hfx as [Hf1 Hfx].
    injection E as E1 E. injection E' as E1' E'.
    inversion Hx as [|? ? hx Hx']. inversion Hy as [|? ? hy Hy']. destruct hx as [Bx hx].
    apply Forall_cons_iff in HLx as [HLx1 HLx]. apply Forall_cons_iff in HLy as [HLy1 HLy].
    constructor; [exact (susp_holds rho es es' c x y Bx Hrho Hc1 Hf1 Hes Hes' E1 E1' hx hy HLx1 HLy1 rxy)|].
    exact (IH cs Hcl Hfx E E' Hx' Hy' HLx HLy).
Qed.

Lemma case_parts ci pars pr brs rho es es' ci0 p c brs0 p' c' brs0' B1 B2 :
  typing Σ Γr (tCase ci0 p c brs0) B1 -> typing Σ Γr (tCase ci0 p' c' brs0') B2 ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans (tCase ci0 p c brs0))) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans (tCase ci0 p' c' brs0'))) ->
  case_comp (Σ := Σk) Γk ci0 p brs0 p' brs0' ->
  Forall twf rho -> ILDecode.switch_closed #|rho| ci pars pr brs = true ->
  IL.ifix_ok (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) = true ->
  ILLazyDecode.tdecs rho es -> LazyReadback.trbws rho = Some es' ->
  ILDecode.switch_term es ci pars pr (ts 0 (trans c)) brs = cnn (tCase ci0 p c brs0) ->
  ILDecode.switch_term es' ci pars pr (ts 0 (trans c')) brs = cnn (tCase ci0 p' c' brs0') ->
  ∑ mdecl idecl pv pinvs pred bv, declared_inductive Σ ci0.(ci_ind) mdecl idecl ×
    (case_frame P ci pars pr brs rho = FCase ci0 p'.(puinst) pv (Some pinvs) (map decl_name p'.(pcontext)) pred bv) ×
    vcase_of Σ declarations P Γ ci0 p' brs0' mdecl idecl pv pinvs pred bv.
Proof.
  pose proof HS as (wfΣ' & hInj & translated).
  intros hr hs HL HLs Hcc Hrho Hsc Hfx Hes Hes' Ec Ec'.
  destruct Hcc as [cpar Hcc]. destruct Hcc as [cind Hcc]. destruct Hcc as [ceq Hcc]. destruct Hcc as [cret Hcc]. destruct Hcc as [clen cbr].
  injection ceq as Eps Eu Ectx.
  change (cnn (tCase ci0 p c brs0)) with (ts 0 (trans (tCase ci0 p c brs0))) in Ec.
  change (cnn (tCase ci0 p' c' brs0')) with (ts 0 (trans (tCase ci0 p' c' brs0'))) in Ec'.
  rewrite OriginSyntactic.tred_trans_case, LazyReflect.tr_case in Ec, Ec'.
  unfold ILDecode.switch_term in Ec, Ec'.
  pose proof (f_equal icase_ci Ec) as Eci. pose proof (f_equal icase_pars Ec) as Epars.
  pose proof (f_equal icase_pr Ec) as Epr. pose proof (f_equal icase_brs Ec) as Ebrs.
  pose proof (f_equal icase_ci Ec') as Eci'. pose proof (f_equal icase_pars Ec') as Epars'.
  pose proof (f_equal icase_pr Ec') as Epr'. pose proof (f_equal icase_brs Ec') as Ebrs'.
  cbn [icase_ci icase_pars icase_pr icase_brs] in Eci, Epars, Epr, Ebrs, Eci', Epars', Epr', Ebrs'.
  injection Eci as Eci. injection Eci' as Eci'. clear Ec Ec'.
  destruct (case_leaves HL) as (HLind & HLinst & HLpar & HLind' & HLpr & HLc & HLbr).
  destruct (case_leaves HLs) as (_ & _ & HLpar' & HLind'' & HLpr' & _ & HLbr').
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts hr) as (ps & md & id & hd & hp & hc & hsc & hb).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts hs) as (ps' & md' & id' & hd' & hp' & hc' & hsc' & hb').
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ') hd)
    (declared_inductive_to_gen (wfΣ := wfΣ') hd')) as [Emd Eid]. subst md' id'.
  pose proof (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hs) as hsΓ.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts hsΓ)
    as (psΓ & mdΓ & idΓ & hdΓ & hpΓ & _ & hscΓ & hbΓ).
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ') hd)
    (declared_inductive_to_gen (wfΣ := wfΣ') hdΓ)) as [Emd Eid]. subst mdΓ idΓ.
  pose proof hsc as [_ wf_pred cons _ _ _ _ ind_inst _ _ _ _].
  pose proof hsc' as [_ wf_pred' cons' _ _ _ _ ind_inst' _ _ _ _].
  pose proof (VGView.L_inv P Γ FO_Γ _ HLind) as Hi1. cbn [LazyReadbackTrans.leaf_inv] in Hi1.
  pose proof (VGView.L_inv P Γ FO_Γ _ HLinst) as Hi2. cbn [LazyReadbackTrans.leaf_inv] in Hi2.
  (* the parameters and indices *)
  unfold LazyReflect.case_pars in Epars, Epars'.
  cbn [OriginSyntactic.tred_erased_predicate Ast.pparams Ast.pinvert] in Epars, Epars'.
  rewrite !map_map in Epars, Epars'.
  pose proof (f_equal (@length _) Epars) as Elpars. rewrite length_app, !length_map in Elpars.
  destruct (map_app_split _ _ _ _ Epars) as [EparsP EparsI]. rewrite length_map in EparsP, EparsI.
  destruct (map_app_split _ _ _ _ Epars') as [EparsP' EparsI']. rewrite length_map in EparsP', EparsI'.
  pose proof (All2_length cpar) as Elp. pose proof (All2_length cind) as Eli.
  rewrite <- Elp in EparsP', EparsI'.
  set (n := #|pparams p|) in *.
  apply ctx_inst_typed in ind_inst. apply All_app in ind_inst as [tyP tyI].
  apply ctx_inst_typed in ind_inst'. apply All_app in ind_inst' as [tyP' tyI'].
  pose proof Hsc as Hsc0. unfold ILDecode.switch_closed in Hsc0. cbn [IL.iclosed] in Hsc0.
  apply andb_prop in Hsc0 as [Hsc0 Hcbrs]. apply andb_prop in Hsc0 as [Hsc0 _].
  apply andb_prop in Hsc0 as [Hcpars Hcpr].
  pose proof Hfx as Hfx0. cbn [IL.ifix_ok] in Hfx0.
  apply andb_prop in Hfx0 as [Hfx0 Hfbrs]. apply andb_prop in Hfx0 as [Hfx0 _].
  apply andb_prop in Hfx0 as [Hfpars Hfpr].
  (* the frame *)
  assert (Hu : LazyFront.tb_inst_of T (IL.ci_inst_i ci) = (puinst p', Some #|pindices p|)).
  { rewrite Eci. cbn [IL.ci_inst_i LazyFront.cinfo_of]. transitivity (puinst p, LazyFront.ninv (OriginSyntactic.tred_erased_predicate p));
      [exact Hi2|]. rewrite Eu. unfold LazyFront.ninv. cbn. rewrite length_map. reflexivity. }
  assert (Hcio : case_info_of P ci = ci0).
  { rewrite Eci. unfold case_info_of. cbn [IL.ci_ind_i IL.ci_npar_i IL.ci_rel_i LazyFront.cinfo_of].
    change (LazyFront.tb_ind_of T) with (LazyFront.tb_ind_of tb). rewrite Hi1. destruct ci0; reflexivity. }
  assert (Hpn : IL.ci_pnames ci = map decl_name (pcontext p')).
  { rewrite Eci. cbn [IL.ci_pnames LazyFront.cinfo_of OriginSyntactic.tred_erased_predicate Ast.pcontext]. rewrite Ectx. reflexivity. }
  pose proof hsc as [_ _ _ _ _ _ _ ind_inst0 _ _ _ _].
  assert (einst : PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) (puinst p) (puinst p')).
  { rewrite Eu. apply PCUICEquality.cmp_universe_instance_refl. intro z. reflexivity. }
  assert (Hall : All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γr)
    (pparams p ++ pindices p) (pparams p' ++ pindices p')).
  { eapply All2_impl; [apply All2_app; [exact cpar|exact cind]|]. intros x y r A hx. exact (fst (reds_cumul wfΣ' hInj hx (rk0 r))). }
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.cumul_ctx_inst_typed_of_All2 wfΣ' ind_inst0 Hall) as cw0.
  exists md, id, (firstn n (map (fun c => vsusp P c rho) pars)), (skipn n (map (fun c => vsusp P c rho) pars)),
    (case_pred P ci pars pr brs rho), (map (fun br => (map fst (fst br), vclos P #|fst br| (snd br) rho)) brs).
  split; [exact hd|]. split.
  { unfold case_frame. rewrite Hu. cbn [split_pars]. rewrite Hcio, Hpn, length_map.
    replace (#|pars| - #|pindices p|) with n by lia. reflexivity. }
  split; [|split; [|split; [|split]]].
  - rewrite firstn_map.
    apply (susp_list_holds rho es es' (pparams p) (pparams p') (firstn n pars) Hrho (forallb_firstn _ _ _ Hcpars)
      (forallb_firstn _ _ _ Hfpars) Hes Hes' EparsP EparsP' tyP tyP' HLpar HLpar' cpar).
  - rewrite skipn_map.
    apply (susp_list_holds rho es es' (pindices p) (pindices p') (skipn n pars) Hrho (forallb_skipn _ _ _ Hcpars)
      (forallb_skipn _ _ _ Hfpars) Hes Hes' EparsI EparsI' tyI tyI' HLind' HLind'' cind).
  - (* the predicate *)
    intros HΔ.
    set (Δ := case_predicate_context (ci_ind ci0) md id p') in *.
    pose proof (typing_wf_local hpΓ) as wfΔ. pose proof (typing_wf_local hp') as wfΔr. pose proof (typing_wf_local hp) as wfΞ.
    pose proof (TemplateCaseCompleteness.reconstructed_predicate_context_conversion wfΣ' hd hsc hsc' einst cw0) as cv1.
    pose proof (snd (Red1aCtx.conv_ctx_app_same wfΣ' hconv wΓ wΓr wfΔ)) as cv2.
    pose proof (conv_ctx_trans (wfΣ := wfΣ') wfΔ wfΔr cv2 (conv_ctx_sym (wfΣ := wfΣ') wfΞ wfΔr cv1)) as cv.
    assert (HΔr : ValueOrigin.assumptions (case_predicate_context (ci_ind ci0) md id p))
      by exact (fst (pctx_bodies Γr (ci_ind ci0) md id p' p (eq_sym Eu) (eq_sym Ectx) HΔ)).
    pose proof (rk (cret md id (renv_ind' P Γr hd) HΔr)) as rret.
    assert (ElΔ : #|Δ| = #|pcontext p'|) by exact (case_predicate_context_length wf_pred').
    assert (Ek : #|IL.ci_pnames ci| = #|Δ|) by (rewrite Hpn, length_map, ElΔ; reflexivity).
    assert (Ha0 : tnest_arity pr = 0).
    { destruct pr as [| | |na A0 b0| | | | | | | |]; try reflexivity. exfalso.
      unfold ILDecode.dsubst in Epr. cbn [IL.strip IL.isubst] in Epr.
      cbn [OriginSyntactic.tred_erased_predicate Ast.preturn Ast.pcontext] in Epr.
      destruct (LazyReflect.ts_inv_lam declarations tb lvl _ (trans (preturn p)) _ _ _
        (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated hp)) (eq_sym Epr))
        as (A1 & b1 & E & _).
      destruct (OriginSyntactic.tred_lambda_inv E) as (sA & sB & A2 & B2' & b2 & Eret & _).
      rewrite Eret in hp. exact (lambda_not_sort wfΣ' hInj hp). }
    apply (VGClosHolds.CL_case_pred HS P Γ Δ (Γr ,,, case_predicate_context (ci_ind ci0) md id p) (preturn p) (preturn p')
      ci pars pr brs rho es es').
    + split; [exact Hc|]. split; [exact HΔ|]. split; [exact wfΔ|]. split; [exact cv|].
      split; [exists (tSort ps); exact hp|]. split; [exact rret|]. rewrite ElΔ, Ectx. exact HLpr.
    + exact Ek.
    + unfold Δ. rewrite (case_predicate_context_length_indices wf_pred'). discriminate.
    + exact Ha0.
    + exact Hrho.
    + exact Hsc.
    + exact Hfx.
    + exact Hes.
    + rewrite <- Ek at 1. rewrite Epr. cbn [OriginSyntactic.tred_erased_predicate Ast.preturn Ast.pcontext].
      rewrite length_map, Nat.add_0_r, <- Ectx, <- ElΔ. reflexivity.
    + exact Hes'.
    + rewrite <- Ek at 1. rewrite Epr'. cbn [OriginSyntactic.tred_erased_predicate Ast.preturn Ast.pcontext].
      rewrite length_map, Nat.add_0_r, <- ElΔ. reflexivity.
    + rewrite ElΔ. exact HLpr'.
  - (* the number of branches *)
    rewrite length_map. pose proof (f_equal (@length _) Ebrs') as El. unfold ILDecode.dbrs in El.
    rewrite length_map, length_combine, !length_map in El.
    pose proof (Forall2_length (LazyReflect.case_ctxs_lengths declarations tb lvl ci0 (OriginSyntactic.tred_erased_predicate p')
      (map OriginSyntactic.tred_erased_branch brs0'))) as Elc. rewrite length_map in Elc. lia.
  - (* the branches *)
    intros i names b br' cdecl Ebv Ebr' Ecd.
    rewrite nth_error_map in Ebv. destruct (nth_error brs i) as [[ctx bc]|] eqn:Ebc; [|discriminate].
    cbn in Ebv. injection Ebv as <- <-. cbn [fst snd].
    destruct (nth_error brs0 i) as [br|] eqn:Ebr.
    2:{ exfalso. apply nth_error_None in Ebr. pose proof (nth_error_Some_length Ebr'). lia. }
    destruct (cbr i br br' Ebr Ebr') as [Ebctx rbody].
    assert (Ecode : forall es0 brs1 (p1 : predicate term), ILDecode.dbrs es0 brs =
      combine (LazyReflect.case_ctxs declarations tb lvl ci0 (OriginSyntactic.tred_erased_predicate p1)
        (map OriginSyntactic.tred_erased_branch brs1))
        (map (fun br => ts (#|Ast.bcontext br| + 0) (Ast.bbody br)) (map OriginSyntactic.tred_erased_branch brs1)) ->
      forall br1, nth_error brs1 i = Some br1 ->
      map fst ctx = map decl_name (bcontext br1) /\ ILDecode.dsubst es0 #|ctx| bc = ts #|bcontext br1| (trans (bbody br1))).
    { intros es0 brs1 p1 E br1 Ebr1. apply (f_equal (fun l => nth_error l i)) in E. unfold ILDecode.dbrs in E.
      rewrite nth_error_map, Ebc in E. cbn in E. symmetry in E.
      destruct (LazyReflect.nth_error_combine_inv _ _ _ _ _ E) as [Ex Ey].
      rewrite !nth_error_map, Ebr1 in Ey. cbn in Ey. injection Ey as Ey.
      pose proof (Forall2_nth' _ _ _ i _ _ (LazyReadbackTrans.case_ctxs_names declarations tb lvl ci0
        (OriginSyntactic.tred_erased_predicate p1) (map OriginSyntactic.tred_erased_branch brs1))
        ltac:(rewrite nth_error_map, Ebr1; reflexivity) Ex) as En.
      cbn in En. unfold ILDecode.dctx in En. rewrite map_map in En. cbn in En.
      split; [exact En|]. rewrite length_map, Nat.add_0_r in Ey. exact (eq_sym Ey). }
    destruct (Ecode es brs0 p Ebrs br Ebr) as [En Ec0].
    destruct (Ecode es' brs0' p' Ebrs' br' Ebr') as [En' Ec0'].
    split; [exact En'|].
    intros HΔb.
    set (Δb := case_branch_context (ci_ind ci0) md p' (forget_types (bcontext br')) cdecl) in *.
    set (Ξb := case_branch_context (ci_ind ci0) md p (forget_types (bcontext br)) cdecl).
    destruct hb as [wf_brs brs_ty]. destruct hb' as [wf_brs' brs_ty']. destruct hbΓ as [_ brs_tyΓ].
    destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty Ebr) as (cd1 & Ecd1 & (he & hwb & hbody & _)).
    destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty' Ebr') as (cd2 & Ecd2 & (he' & hwb' & _ & _)).
    destruct (All2i_nth_error_r _ _ _ _ _ _ brs_tyΓ Ebr') as (cd3 & Ecd3 & (_ & hwbΓ & _ & _)).
    cbn in Ecd1, Ecd2, Ecd3. rewrite Ecd in Ecd1, Ecd2, Ecd3.
    injection Ecd1 as <-. injection Ecd2 as <-. injection Ecd3 as <-.
    pose proof (Forall2_nth' _ _ _ _ _ _ wf_brs' Ecd Ebr') as wfb'.
    assert (ElΔb : #|Δb| = #|bcontext br'|) by exact (case_branch_context_length wfb').
    assert (Elctx : #|ctx| = #|Δb|) by (rewrite ElΔb, <- (length_map fst ctx), En', length_map; reflexivity).
    assert (wfΞ : wf_local Σ (Γr ,,, Ξb)) by exact hwb.
    assert (wfΔbr : wf_local Σ (Γr ,,, Δb)) by exact hwb'.
    assert (wfΔbΓ : wf_local Σ (Γ ,,, Δb)) by exact hwbΓ.
    pose proof (TemplateConversionFoundations.TemplateConversionCase.template_case_parameters wfΣ' hd hsc) as pwalk.
    pose proof (TemplateConversionFoundations.TemplateConversionCase.template_case_parameters wfΣ' hd hsc') as pwalk'.
    pose proof (TemplateCaseCompleteness.reconstructed_branch_context_conversion wfΣ' (p := p) (p' := p') (br := br) (br' := br')
      wΓr ltac:(split; [exact hd|exact Ecd]) cons cons' einst pwalk pwalk' cw0 he he') as cvb1.
    pose proof (snd (Red1aCtx.conv_ctx_app_same wfΣ' hconv wΓ wΓr wfΔbΓ)) as cvb2.
    pose proof (conv_ctx_trans (wfΣ := wfΣ') wfΔbΓ wfΔbr cvb2 (conv_ctx_sym (wfΣ := wfΣ') wfΞ wfΔbr cvb1)) as cvb.
    assert (HΞ : ValueOrigin.assumptions Ξb).
    { unfold Ξb. rewrite <- Ebctx. exact (fst (bctx_bodies Γr (ci_ind ci0) md p' p _ cdecl (eq_sym Eu) HΔb)). }
    pose proof (rk (rbody md id cdecl (renv_ind' P Γr hd) Ecd HΞ)) as rb.
    assert (HLb : Forall L (LazyFront.leaves_at lvl declarations #|Δb| (trans (bbody br)))).
    { rewrite ElΔb, Ebctx. exact (proj1 (Forall_forall _ _) HLbr _ (nth_error_In _ _ Ebr)). }
    assert (HLb' : Forall L (LazyFront.leaves_at lvl declarations #|Δb| (trans (bbody br')))).
    { rewrite ElΔb. exact (proj1 (Forall_forall _ _) HLbr' _ (nth_error_In _ _ Ebr')). }
    assert (Hclb : IL.iclosed (#|ctx| + #|rho|) bc = true /\ IL.ifix_ok bc = true).
    { pose proof (proj1 (forallb_forall _ _) Hcbrs _ (nth_error_In _ _ Ebc)) as H1. cbn in H1.
      apply andb_prop in H1 as [_ H1].
      pose proof (proj1 (forallb_forall _ _) Hfbrs _ (nth_error_In _ _ Ebc)) as H2. cbn in H2.
      apply andb_prop in H2 as [_ H2]. split; assumption. }
    rewrite Elctx in Hclb, Ec0, Ec0' |- *. destruct Hclb as [Hclb Hfxb].
    assert (Ebl : #|bcontext br| = #|Δb|) by (rewrite ElΔb, Ebctx; reflexivity).
    rewrite Ebl in Ec0. rewrite <- ElΔb in Ec0'.
    destruct (Nat.eq_dec #|Δb| 0) as [E0|E0].
    + rewrite E0 in Hclb, Ec0, Ec0', HLb' |- *.
      apply (VGClosHolds.CL_susp HS P Γ Δb (Γr ,,, Ξb) (bbody br) (bbody br') bc rho es es').
      * split; [exact Hc|]. split; [exact HΔb|]. split; [exact wfΔbΓ|]. split; [exact cvb|].
        split; [eexists; exact hbody|]. split; [exact rb|]. exact HLb.
      * exact E0.
      * exact Hrho.
      * exact Hclb.
      * exact Hfxb.
      * exact Hes.
      * exact Ec0.
      * exact Hes'.
      * exact Ec0'.
      * exact HLb'.
    + apply (VGClosHolds.CL_vclos HS P Γ Δb (Γr ,,, Ξb) (bbody br) (bbody br') bc rho es es').
      * split; [exact Hc|]. split; [exact HΔb|]. split; [exact wfΔbΓ|]. split; [exact cvb|].
        split; [eexists; exact hbody|]. split; [exact rb|]. exact HLb.
      * exact E0.
      * exact Hrho.
      * exact Hclb.
      * exact Hfxb.
      * exact Hes.
      * exact Ec0.
      * exact Hes'.
      * exact Ec0'.
      * exact HLb'.
Qed.

(** *** A blocked match *)

Lemma vh_switch ci pars pr w brs rho args : VHn w -> VHn (Taccu (TAswitch ci pars pr w brs rho) args).
Proof.
  intros IH r s acc t B hr HL Hw Ht Hd _ Ecs HLs rs Hz Hfr Hlf. pose proof HS as (wfΣ' & hInj & translated).
  inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  inversion Ha as [| | | | | |? ? ? ? ? ? Hw' Ht' _ Hrho Hsc Hfx|]; subst.
  assert (Hd2 : exists tw es tas, ILLazyDecode.tdec w tw /\ ILLazyDecode.tdecs rho es /\ ILLazyDecode.tdecs args tas /\
    IL.mkIApps (ILDecode.switch_term es ci pars pr tw brs) tas = cnn r).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2].
    inversion Hda as [| | | | | |? ? ? ? ? ? tv es Hdv Hes _ E3 E4|]; subst.
    exists tv, es, tas. split; [assumption|]. split; [assumption|]. split; [assumption|]. first [reflexivity|assumption]. }
  destruct Hd2 as (tw & es & tas & Hdw & Hes & Htas & ETr).
  rewrite LazyReadbackFacts.trbw_accu, LazyReadbackFacts.trbw_aswitch in Ecs.
  destruct (LazyReadback.trbw w) as [tw'|] eqn:Ew; [|discriminate].
  destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees; [|discriminate].
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Ecs.
  pose proof (pfrag_r hr) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans r) (ILDecode.switch_term es ci pars pr tw brs) tas
    (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? E; unfold ILDecode.switch_term in E; discriminate E)
    ltac:(intros ? E; unfold ILDecode.switch_term in E; discriminate E) (eq_sym ETr)) as (th & targs & Es & Hna & Eh & _).
  pose proof pf as pf'. rewrite Es in pf'. destruct (LazyEngineFrag.pfrag_mkApps _ _ _ Hna pf') as [pfh _].
  unfold ILDecode.switch_term in Eh.
  destruct (LazyEngineFrag.ts_inv_case declarations tb lvl 0 th _ _ _ _ _ (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh)
    as (ci0 & p0 & c0 & brs0 & -> & Ec0 & _).
  destruct (LazyEngineTyped.origin_spine hr Es eq_refl I) as [h [spine [U' [-> [eh [_ hh]]]]]].
  destruct (OriginSyntactic.tred_case_inv eh) as (p & c & brs1 & -> & _ & Ec1 & _).
  subst c0.
  destruct (reds_mkApps_frozen dk Γk (tCase ci0 p c brs1) eq_refl spine s Hz rs) as (h' & l' & -> & rh & rl & Hzh).
  destruct (reds_case_frozen dk _ _ _ _ _ _ Hzh rh) as (p' & c' & brs1' & -> & cc & rc).
  pose proof (reds_typing hr rs) as hs.
  destruct (PCUICAnnotatedSpine.annotated_mkApps_head hs) as [U'' hh'].
  assert (Hna' : forall p1 c1 brs2, LazyReflect.nonapp (ts 0 (trans (tCase ci0 p1 c1 brs2)))).
  { intros p1 c1 brs2 ? ? E. rewrite OriginSyntactic.tred_trans_case, LazyReflect.tr_case in E. discriminate E. }
  destruct (canon_spine (ta := ILDecode.switch_term es' ci pars pr tw' brs) (h' := tCase ci0 p' c' brs1')
    ltac:(intros ? ? E; unfold ILDecode.switch_term in E; discriminate E) (Hna' _ _ _) Ecs) as [Eh' Exs'].
  destruct (canon_spine (ta := ILDecode.switch_term es ci pars pr tw brs) (h' := tCase ci0 p c brs1)
    ltac:(intros ? ? E; unfold ILDecode.switch_term in E; discriminate E) (Hna' _ _ _) ETr) as [Eh0 Etas0].
  assert (Etw' : tw' = ts 0 (trans c')).
  { pose proof Eh' as E. rewrite OriginSyntactic.tred_trans_case, LazyReflect.tr_case in E. unfold ILDecode.switch_term in E.
    apply (f_equal icase_scr) in E. cbn [icase_scr] in E. exact E. }
  assert (Eci : ci = LazyFront.cinfo_of tb ci0 (OriginSyntactic.tred_erased_predicate p)
      (LazyFront.is_frozen (LazyFront.case_view declarations ci0 (OriginSyntactic.tred_erased_predicate p)
        (map OriginSyntactic.tred_erased_branch brs1)))).
  { pose proof Eh0 as E. rewrite OriginSyntactic.tred_trans_case, LazyReflect.tr_case in E. unfold ILDecode.switch_term in E.
    apply (f_equal icase_ci) in E. cbn [icase_ci] in E. injection E as E. exact E. }
  rewrite Ec0 in Eh0. rewrite Etw' in Eh'.
  destruct (leaves_spine HLs) as [HLh' HLl'].
  destruct (leaves_spine HL) as [HLh HLl].
  destruct (case_leaves HLh) as (HLind & _ & _ & _ & _ & HLc & _).
  destruct (case_leaves HLh') as (_ & _ & _ & _ & _ & HLc' & _).
  destruct (case_parts ci pars pr brs rho es es' ci0 p c brs1 p' c' brs1' U' U'' hh hh' HLh HLh' cc Hrho Hsc Hfx Hes Ees Eh0 Eh')
    as (md & id & pv & pinvs & pred & bv & hd & Efr & Hco).
  pose proof (PCUICNormalCaseComplete.typing_case_scrutinee hh) as hc.
  pose proof (PCUICNormalCaseComplete.typing_case_scrutinee hh') as hc'.
  assert (Hscr : holds w c').
  { apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ c c').
    split; [exact Hw'|]. split; [split; [change (cnn c) with (ts 0 (trans c)); rewrite <- Ec0; exact Hdw|exact HLc]|].
    split; [eexists; exact hc|]. split; [exact rc|].
    exists tw'. split; [exact Ew|]. rewrite Etw'. exact (img_canon hc' HLc'). }
  assert (Hframes : forall x, vframes_of Σ declarations P Γ (mkApps x l') acc t ->
    vframes_of Σ declarations P Γ x (cons_app args acc) t).
  { intros x Hx. apply (frame_app args spine l'); [exact Hargs|rewrite <- Etas0; exact Htas|exact HLl
      |exact (spine_args_typed hr eq_refl)|exact rl| |exact Hx].
    exists xs. split; [exact Exs|]. rewrite Exs'. apply args_img; [exact (spine_args_typed hs eq_refl)|exact HLl']. }
  cbn [vspine vhead_val]. destruct (VGView.frozen P ci) eqn:Efz.
  - (* frozen: the match is the head *)
    cbn [fst snd]. unfold case_head. rewrite Efr.
    constructor. apply (vvo_head _ _ _ _ _ (tCase ci0 p' c' brs1') U'').
    + apply vho_case with (mdecl := md) (idecl := id); [exact hd|exact Hco|exact Hscr].
    + exact (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hh').
    + apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ (tCase ci0 p c brs1) (tCase ci0 p' c' brs1')).
      split; [constructor; [exact Ha|constructor]|]. split.
      { split; [|exact HLh]. change (cnn (tCase ci0 p c brs1)) with (ts 0 (trans (tCase ci0 p c brs1))).
        rewrite <- Eh0, <- Ec0. exact (ILLazyDecode.td_accu _ [] _ [] (ILLazyDecode.tda_switch _ _ _ _ _ _ _ _ Hdw Hes Hsc)
          ILLazyDecode.tds_nil). }
      split; [eexists; exact hh|]. split; [exact rh|].
      exists (ILDecode.switch_term es' ci pars pr tw' brs). split.
      { rewrite LazyReadbackFacts.trbw_accu, LazyReadbackFacts.trbw_aswitch, Ew, Ees. reflexivity. }
      rewrite Etw', Eh'. exact (img_canon hh' HLh').
    + exact (Hframes _ Hfr).
  - (* relevant: descend into the scrutinee *)
    pose proof (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated hh)) as Hr.
    cbn [trans] in Hr. unfold LazyReflect.rfrag in Hr. cbn [LazyAstLemmas.htest LazyReflect.rnode] in Hr.
    apply andb_prop in Hr as [Hready _].
    destruct (LazyFrontOk.case_view_relevance _ _ _ _ Hready) as (md0 & id0 & Ei & Erel).
    destruct (Red1aMeta.inductive_tred wfΣ' translated hd) as [md1 [id1 [Ei' Erel']]].
    rewrite Ei in Ei'. injection Ei' as <- <-.
    pose proof (VGView.L_inv P Γ FO_Γ _ HLind) as Hi1. cbn [LazyReadbackTrans.leaf_inv] in Hi1.
    assert (Efr0 : LazyFront.is_frozen (LazyFront.case_view declarations ci0 (OriginSyntactic.tred_erased_predicate p)
        (map OriginSyntactic.tred_erased_branch brs1)) = false).
    { unfold VGView.frozen in Efz. rewrite Eci in Efz. cbn [IL.ci_ind_i LazyFront.cinfo_of] in Efz.
      change (LazyFront.tb_ind_of T) with (LazyFront.tb_ind_of tb) in Efz. rewrite Hi1 in Efz. exact Efz. }
    match type of Erel with _ = (if ?b then _ else _) => replace b with false in Erel by (symmetry; exact Efr0) end.
    assert (Hrel : ind_relevance id = Relevant) by congruence.
    pose proof (frozen_case_inner dk _ _ _ _ _ _ _ Hzh (renv_ind' P Γr hd) Hrel) as Hzc.
    apply (IH c c' _ t _ hc HLc Hw' Ht').
    + change (cnn c) with (ts 0 (trans c)). rewrite <- Ec0. exact Hdw.
    + exists tw'. split; [exact Ew|]. rewrite Etw'. exact (img_canon hc' HLc').
    + rewrite Ew, Etw'. reflexivity.
    + exact HLc'.
    + exact rc.
    + exact Hzc.
    + rewrite Efr. apply vfr_case with (brs := brs1') (mdecl := md) (idecl := id); [exact hd|exact Hco|exact (Hframes _ Hfr)].
    + rewrite Efr. exact I.
Qed.

(** *** Every forced value *)

Fixpoint vh_all (w : tvalue) {struct w} : VHn w :=
  match w with
  | Taccu a args =>
      match a with
      | TAid g => vh_id g args
      | TActor c => vh_actor c args
      | TAclos v => vh_aclos v args (vh_all v)
      | TAlet na d A b rho => vh_alet na d A b rho args
      | TAfix r fp => vh_afix r fp args (vh_all r)
      | TAproj p v => vh_proj p v args (vh_all v)
      | TAswitch ci pars pr v brs rho => vh_switch ci pars pr v brs rho args (vh_all v)
      | TAapp v => vh_aapp v args (vh_all v)
      end
  | Tclos c rho => vh_clos c rho
  | Tpap f args skip => vh_pap' f args skip
  | Tfix mfix rho i => vh_fix mfix rho i
  | Tthunk o th => vh_thunk o th
  | Tblock c np bt prho fs => vh_block c np bt prho fs
  | Tprod na vA vB => vh_prod na vA vB
  | Tbot => vh_bot
  end.

(** The view of a forced value from a frozen witness of it ([acc = []]). *)
Theorem view_of_frozen v r t B :
  typing Σ Γr r B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans r)) -> twf v ->
  ILLazyInv.is_thunk v = false -> ILLazyDecode.tdec v (cnn r) ->
  LazyReadback.trbw v = Some (cnn t) -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans t)) ->
  reds_a Σk Γk r t -> frozen (Σ := Σk) Γk r ->
  ∥ vview_of Σ declarations P Γ t (fst (vview P v)) (snd (vview P v)) (vhead_val P v) ∥.
Proof.
  intros hr HL Hw Ht Hd Ecs HLs rs Hz. unfold vview.
  apply (vh_all v r t [] t B hr HL Hw Ht Hd); [|exact Ecs|exact HLs|exact rs|exact Hz|apply vfr_nil|exact I].
  exists (cnn t). split; [exact Ecs|]. exact (img_canon (reds_typing hr rs) HLs).
Qed.

End Spine.

(** ** 4. The top level *)

Lemma fne_ctx decls (Γt Γt' : Ast.Env.context) :
  (forall i, option_map TemplateBasicAst.decl_body (nth_error Γt i) = Some None ->
     option_map TemplateBasicAst.decl_body (nth_error Γt' i) = Some None) ->
  forall x, VGFrozen.fne_t decls Γt x -> VGFrozen.fne_t decls Γt' x.
Proof.
  intros H x Hx. induction Hx; [eapply VGFrozen.fn_rel|eapply VGFrozen.fn_const|eapply VGFrozen.fn_app|eapply VGFrozen.fn_case
    |eapply VGFrozen.fn_case_irrel|eapply VGFrozen.fn_proj|eapply VGFrozen.fn_fix_undef|eapply VGFrozen.fn_fix_short
    |eapply VGFrozen.fn_fix_stuck|eapply VGFrozen.fn_fix_irrel]; eauto.
Qed.

Lemma conv_fne {cf : checker_flags} {Σ : global_env_ext} {Γ1 Γ2} : conv_ctx Σ Γ1 Γ2 ->
  forall i, option_map TemplateBasicAst.decl_body (nth_error (trans_local Γ1) i) = Some None ->
    option_map TemplateBasicAst.decl_body (nth_error (trans_local Γ2) i) = Some None.
Proof.
  intros h i. pose proof (Red1aCtx.conv_ctx_bodies h i) as E. unfold trans_local. rewrite !nth_error_map.
  destruct (nth_error Γ1 i) as [d1|]; destruct (nth_error Γ2 i) as [d2|]; cbn in E |- *; try discriminate; auto.
  injection E as E. unfold Red1aCtx.has_body in E.
  destruct d1 as [n1 [b1|] t1 s1], d2 as [n2 [b2|] t2 s2]; cbn in *; congruence.
Qed.

Section Top.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).

(** [VGWhnf.vstep_exit] with the δ flag recorded: δ on, the answer is
    [whnf_s] (the machine runs at the program's flags, D3's [ihnf] at
    [F] directly, as [ValueWhnf.vstep_exit]); a [vflex_head] answer only
    at δ off. *)
Lemma vstep_exit_d P Γ w u A : typing Σ Γ u A -> vholds Σ declarations P Γ w u -> ILLazyInv.is_thunk w = false ->
  VGWhnf.vstep P w = Some None ->
  ∥ ∑ u0, vholds Σ declarations P Γ w u0 × cumulSpec0 typing Σ Γ Conv u u0 A ×
     ((EngineSpec.whnf_s Σ Γ u0 + ((vp_delta P = false) × vflex_head Σ Γ u0)) × (VGWhnf.vcofix_head Σ Γ u0 -> False)) ∥.
Proof.
  intros hu Hh Hnt Es. pose proof HS as (wfΣ' & hInj & translated).
  destruct (vp_delta P) eqn:Edelta.
  2:{ destruct (VGWhnf.vstep_exit HS P Γ w u A hu Hh Hnt Es) as [(u0 & Hh0 & c & [[Hnf|Hfl] Hco])].
      - constructor. exists u0. split; [exact Hh0|]. split; [exact c|]. split; [left; exact Hnf|exact Hco].
      - constructor. exists u0. split; [exact Hh0|]. split; [exact c|]. split; [right; split; [reflexivity|exact Hfl]|exact Hco]. }
  destruct (VGWhnf.held_readback HS P Γ w u A hu Hh) as [(u0 & x & Hx & -> & Hh0 & c & hu0 & HL0)].
  pose proof (holds_ctx (Σ := Σ) (declarations := declarations) P Γ w u Hh) as Hc.
  destruct (inst_at HS P Γ Hc (typing_wf_local hu)) as [FO Emr].
  rewrite VGWhnf.vstep_eq in Es; unfold VGWhnf.vstep_rb in Es. rewrite Hx in Es. rewrite (VGWhnf.credex_canon HS P Γ u0 A Hc hu0 HL0) in Es.
  destruct (ValueCofix.tcredex declarations (trans u0)) eqn:Et; cbn [option_map] in Es.
  - destruct (ILLazyMachine.is_bot _); discriminate.
  - destruct (holds_unpack HS Hh0) as (_ & Hw & _). rewrite (vF_on P Edelta) in Hw.
    pose proof (LazyFrontOk.fo_flags _ _ _ _ _ _ _ _ _ FO) as EF.
    assert (Hih : LazyReadbackFacts.ihnf (ILMachine.mr_rd (LazyFront.lp_mr (vp_P P))) (LazyFront.lp_F (vp_P P))
                    (canon (decls := declarations) (vtbd P #|Γ|) (trans u0))).
    { refine (LazyReadbackFacts.trbw_hnf _ _ _ _ _ _ _ _ _ (fun g h => h) eq_refl (fun p => eq_refl) w _ Hw Hnt Hx); rewrite EF; reflexivity. }
    rewrite Emr in Hih.
    destruct (canon_whnf_ihnf wfΣ' hInj translated Γ _ _ _ _ _ _ FO hu0 HL0 Hih) as [Hnf].
    constructor. exists u0. split; [exact Hh0|]. split; [exact c|]. split; [left; exact Hnf|].
    intros ch. exact (VGWhnf.cofix_head_fires wfΣ' hInj translated Γ u0 A hu0 ch Et).
Qed.

(** The frozen-spine bridges at [renv P Σ Γ]: the erasure of a frozen term
    is [fne_t] at the Ast environment of the mode ([rdecls], [rctx]): the
    program's at δ on, the body-stripped one at δ off ([VGNbRed]). *)
Definition rdecls (P : vprog) : Ast.Env.global_declarations :=
  if vp_delta P then declarations else LazyNbDefs.nb_t declarations.
Definition rctx (P : vprog) (Γt : Ast.Env.context) : Ast.Env.context :=
  if vp_delta P then Γt else LazyNbDefs.nbc_t Γt.

Lemma erase_k P Γ' u A : typing Σ Γ' u A -> VGSpine.frozen (Σ := (renv P Σ Γ').1) (renv P Σ Γ').2 u ->
  VGFrozen.fne_t (rdecls P) (rctx P (trans_local Γ')) (trans u).
Proof.
  pose proof HS as (wfΣ' & hInj & translated). unfold rdecls, rctx, renv, renvb.
  destruct (vp_delta P); cbn [fst snd]; intros h Hz.
  - exact (VGFrozen.frozen_erase wfΣ' hInj translated Γ' u A h Hz).
  - exact (VGNbRed.frozen_erase_nb wfΣ' hInj translated Γ' u A h Hz).
Qed.

Lemma origin_k P Γ' u A : typing Σ Γ' u A -> VGFrozen.fne_t (rdecls P) (rctx P (trans_local Γ')) (trans u) ->
  VGSpine.frozen (Σ := (renv P Σ Γ').1) (renv P Σ Γ').2 u.
Proof.
  pose proof HS as (wfΣ' & hInj & translated). unfold rdecls, rctx, renv, renvb.
  destruct (vp_delta P); cbn [fst snd]; intros h Hz.
  - exact (VGFrozen.frozen_origin wfΣ' hInj translated Γ' u A h Hz).
  - exact (VGNbRed.frozen_origin_nb wfΣ' hInj translated Γ' u A h Hz).
Qed.

Lemma nbc_t_assum (Γt : Ast.Env.context) : forall i, i < #|Γt| ->
  option_map TemplateBasicAst.decl_body (nth_error (LazyNbDefs.nbc_t Γt) i) = Some None.
Proof.
  induction Γt as [|d Γt IH]; intros i Hi; [cbn in Hi; lia|].
  destruct i; [reflexivity|]. cbn. apply IH. cbn in Hi. lia.
Qed.

Lemma nbc_t_assum_inv (Γt : Ast.Env.context) : forall i,
  option_map TemplateBasicAst.decl_body (nth_error (LazyNbDefs.nbc_t Γt) i) = Some None -> i < #|Γt|.
Proof.
  induction Γt as [|d Γt IH]; intros i; destruct i; cbn; try discriminate; intros H; [lia|].
  apply IH in H. lia.
Qed.

Lemma ctx_k P {Γ1 Γ2} : conv_ctx Σ Γ1 Γ2 -> forall x,
  VGFrozen.fne_t (rdecls P) (rctx P (trans_local Γ1)) x -> VGFrozen.fne_t (rdecls P) (rctx P (trans_local Γ2)) x.
Proof.
  intros h. unfold rctx. destruct (vp_delta P).
  - exact (fne_ctx _ _ _ (conv_fne h)).
  - apply fne_ctx. intros i Hi. apply nbc_t_assum. apply nbc_t_assum_inv in Hi.
    unfold trans_local in Hi |- *. rewrite length_map in Hi |- *.
    rewrite <- (Red1aCtx.conv_ctx_length h). exact Hi.
Qed.

(** A held forced value whose held term is frozen at [renv P Σ Γ]: its
    witness is frozen at [renv P Σ Γr] ([VGFrozen.tdec_fne], generic in
    the Ast environment), so the frozen-spine theory gives the view. *)
Lemma view_of_held_frozen P Γ v t u1 A1 h K :
  vholds Σ declarations P Γ v t -> ILLazyInv.is_thunk v = false -> vview P v = (h, K) ->
  typing Σ Γ u1 A1 -> vholds Σ declarations P Γ v u1 ->
  VGSpine.frozen (Σ := (renv P Σ Γ).1) (renv P Σ Γ).2 u1 ->
  ∥ vview_of Σ declarations P Γ t h K (VGSteps.vhead_val P v) ∥.
Proof.
  intros Hh Hnt Hv hu1 Hh1 Hz1. pose proof HS as (wfΣ' & hInj & translated).
  pose proof Hh as Hh'. destruct Hh' as (Hc & Hw & [Hrep] & Hdec).
  destruct Hrep as (Γr & (Hcr & wΓ & wΓr & hconv) & (r & B & [Hd HL] & hr & rs)).
  pose proof Hc as (Ed & _). rewrite Ed in Hd, HL.
  destruct (inst_at HS P Γ Hc wΓ) as [FO _].
  pose proof (erase_k P Γ u1 A1 hu1 Hz1) as Hf.
  pose proof (holds_means P Γ v u1 Hh1) as Hdu. unfold vdec, vdecode in Hdu.
  destruct (LazyReadback.trbw v) as [U|] eqn:EU; [|discriminate]. apply some_eq in Hdu.
  rewrite <- Hdu in Hf.
  pose proof Hc as (_ & Er & _).
  pose proof (f_vbeta P Er) as Hb. pose proof (f_vzeta P Er) as Hz'. pose proof (f_vfix P Er) as Hfx.
  destruct (VGFrozen.tdec_fne _ _ _ _ _ _ _ _ Hb Hz' Hfx v _ U Hw Hnt Hd EU Hf) as [Hfr].
  rewrite (canon_back wfΣ' translated Γ _ _ _ _ _ _ FO hr HL) in Hfr.
  pose proof (ctx_k P hconv _ Hfr) as Hfr'.
  pose proof (origin_k P Γr r B hr Hfr') as Hzr.
  destruct (held_canon HS Hh) as [(w & Bw & hw & HLw & Ex & Et)].
  rewrite Et in Ex, HLw.
  pose proof (view_of_frozen HS P Γ Γr Hc Hcr wΓ wΓr hconv v r t B hr HL Hw Hnt Hd Ex HLw rs Hzr) as R.
  rewrite Hv in R. exact R.
Qed.

(** The view of a held forced value whose held term is, up to
    conversion, neutral (or, at δ off, δ-flexible: frozen in the
    body-stripped environment); otherwise the held term converts to a
    typed rigid weak head (the shapes left to the per-shape lemmas). *)
Theorem view_holds_split n P Γ v t h K :
  vholds Σ declarations P Γ v t -> VGWhnf.vwhnfc n P v = Some v -> vview P v = (h, K) ->
  ∥ vview_of Σ declarations P Γ t h K (VGSteps.vhead_val P v) ∥ \/
  ∥ ∑ u0 A, vholds Σ declarations P Γ v u0 × typing Σ Γ u0 A × cumulSpec0 typing Σ Γ Conv t u0 A ∥ /\
    (exists u0, ((exists s, u0 = tSort s) \/ (exists na sA sB A B, u0 = tProd na sA sB A B) \/
      (exists na sA sB A B b, u0 = tLambda na sA sB A B b) \/ (exists i u args, u0 = tInd i u args) \/
      (exists i k u args, u0 = tConstruct i k u args) \/ (exists m i args, u0 = mkApps (tCoFix m i) args)) /\
      vholds Σ declarations P Γ v u0).
Proof.
  intros Hh E Hv. pose proof HS as (wfΣ' & hInj & translated).
  pose proof (VGView.whnf_fixed_not_thunk (VGWhnf.vwhnfc_fixed HS n P Γ t v Hh E)) as Hnt.
  assert (Es : VGWhnf.vstep P v = Some None).
  { unfold VGWhnf.vwhnfc in E. destruct (vwhnf' n P v); [|discriminate]. exact (VGWhnf.vloop_exit _ _ _ _ E). }
  pose proof Hh as Hh'. destruct Hh' as (Hc & Hw & [Hrep] & Hdec).
  destruct Hrep as (Γr & (Hcr & wΓ & wΓr & hconv) & (r & B & [Hd HL] & hr & rs)).
  assert (hs : typing Σ Γr t B).
  { pose proof (reds_renv_incl wfΣ' _ rs) as rs'. clear -wfΣ' hInj hr rs'. induction rs' as [x|x y z st rs IH]; [exact hr|].
    apply IH. exact (Normalization.red1a_typing wfΣ' hInj hr st). }
  pose proof (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hs) as htΓ.
  destruct (vstep_exit_d P Γ v t B htΓ Hh Hnt Es) as [(u0 & Hh0 & cu & Hnf0 & Hnco)].
  pose proof (snd (cumul_typing wfΣ' _ _ _ _ _ cu)) as hu0.
  destruct Hnf0 as [Hnf|[Hoff Hfl]].
  2:{ (* δ off, a δ-flexible held term: frozen in the body-stripped environment *)
      left. apply (view_of_held_frozen P Γ v t u0 B h K Hh Hnt Hv hu0 Hh0).
      unfold renv, renvb. rewrite Hoff. cbn [fst snd]. exact (VGNbRed.flex_frozen_nb wfΣ' Γ u0 B hu0 Hfl). }
  destruct Hnf as [u1 Hne|s0|na sA sB A0 B0|na sA sB A0 B0 b0|i u args|i k u args|m i|m i args].
  2-8: right; split; [constructor; eexists; exists B; split; [exact Hh0|split; [exact hu0|exact cu]]|];
       eexists; split; [|exact Hh0]; eauto 12.
  2:{ right; right; right; right; right. exists m, i, []. reflexivity. }
  left. apply (view_of_held_frozen P Γ v t u1 B h K Hh Hnt Hv hu0 Hh0).
  pose proof (VGWhnf.frozen_of_vg Γ u1 Hne Hnco) as Hz.
  unfold renv, renvb. destruct (vp_delta P); cbn [fst snd]; [exact Hz|].
  exact (VGNbRed.whne_frozen_nb wfΣ' Γ u1 B hu0 Hz).
Qed.

End Top.

(** ** 5. The rigid heads (the held term converts to a sort, a Π, a λ, or a
    saturated inductive or constructor spine) *)

(** The erasure of a rigid weak head (sort, Π, λ, or a saturated
    inductive, constructor or cofixpoint spine). *)
Definition rshape (x : Ast.term) : Prop :=
  match x with
  | Ast.tSort _ | Ast.tProd _ _ _ | Ast.tLambda _ _ _ => True
  | _ => match OriginSyntactic.tred_head x with
         | Ast.tInd _ _ | Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => True
         | _ => False
         end
  end.

Lemma rshape_head h l : rshape (Ast.mkApps h l) -> Ast.isApp h = false ->
  match h with
  | Ast.tSort _ | Ast.tProd _ _ _ | Ast.tLambda _ _ _ => l = []
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => True
  | _ => False
  end.
Proof.
  intros H Ha. revert H. destruct l as [|a l].
  - cbn. destruct h; try discriminate Ha; cbn; auto.
  - destruct h; try discriminate Ha; cbn; auto; intros [].
Qed.

Section Rigid.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (P : vprog) (Γ Γr : context).
Hypotheses (Hc : vctx_ok declarations P Γ) (Hcr : vctx_ok declarations P Γr)
  (wΓ : wf_local Σ Γ) (wΓr : wf_local Σ Γr) (hconv : conv_ctx Σ Γ Γr).
(** The witness chain is read in [renv P Σ Γr] (WP-V2 §15, R1-nb): [Σ, Γr]
    at δ on, the body-stripped [nb Σ, nbc Γr] at δ off. *)
Local Abbreviation Σk := (renv P Σ Γr).1.
Local Abbreviation Γk := (renv P Σ Γr).2.
Lemma dk' : VGDeclInj.decl_inj Σk. Proof. exact (renv_dinj (fst HS) P Γr). Qed.
Lemma rk' {Δ t u} : reds_a Σk (Γk ,,, Δ) t u -> reds_a Σ (Γr ,,, Δ) t u. Proof. exact (renv_incl P Γr Δ). Qed.
Lemma rk0' {t u} : reds_a Σk Γk t u -> reds_a Σ Γr t u. Proof. exact (renv_incl P Γr []). Qed.
Local Abbreviation tb := (vtbd P #|Γ|).
Local Abbreviation T := (LazyFront.lp_tb (vp_P P)).
Local Abbreviation L := (vL P #|Γ|).
Local Abbreviation img := (LazyReadback.il_to_tterm (vtbd P #|Γ|) 0).
Local Abbreviation ts := (LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy).
Local Abbreviation cnn x := (canon (decls := declarations) (vtbd P #|Γ|) (trans x)).
Local Abbreviation twf := (ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
Local Abbreviation holds := (vholds Σ declarations P Γ).

Lemma wfΣr : wf Σ. Proof. exact (fst HS). Qed.

Lemma reds_typing' {r s B'} : typing Σ Γr r B' -> reds_a Σk Γk r s -> typing Σ Γr s B'.
Proof.
  pose proof HS as (wfΣ' & hInj & translated).
  intros h rs. apply rk0' in rs. induction rs as [x|x y z st rs IH]; [exact h|]. apply IH. exact (Normalization.red1a_typing wfΣ' hInj h st).
Qed.

(** Conversion of a pushed assumption: the witness's domain reduces to the held one. *)
Lemma conv_push na sA Ar At : typing Σ Γr Ar (tSort sA) -> reds_a Σk Γk Ar At ->
  conv_ctx Σ (Γ ,, vass na sA At) (Γr ,, vass na sA Ar).
Proof.
  pose proof HS as (wfΣ' & hInj & _). intros hA rs.
  destruct (reds_cumul wfΣ' hInj hA (rk0' rs)) as [c1 _].
  pose proof (context_conversion_cumulSpec0 (wfΣ := wfΣ') hconv wΓ c1) as c1'.
  constructor; [exact hconv|]. eapply all_decls_alpha_vass; [reflexivity|apply compare_sort_refl|].
  split; [exact (cumul_Sym typing Σ _ Conv _ _ _ c1')|exact (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hA)].
Qed.

Lemma img_canon' {Γ' x B'} : typing Σ Γ' x B' -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans x)) ->
  img (cnn x) = trans x.
Proof.
  pose proof HS as (wfΣ' & hInj & translated). intros h HLx.
  exact (canon_back wfΣ' translated Γ _ _ _ _ _ _ (proj1 (VGOps.inst_at HS P Γ Hc wΓ)) h HLx).
Qed.

Lemma ts_prod_eq na A B : ts 0 (Ast.tProd na A B) = IL.Iprod na (ts 0 A) (ts 1 B).
Proof. apply LazyReflect.tr_prod. Qed.

Lemma iprod_inj {na a b na' a' b'} : IL.Iprod na a b = IL.Iprod na' a' b' -> na = na' /\ a = a' /\ b = b'.
Proof. intros E. injection E as -> -> ->. auto. Qed.

Lemma ilam_inj {na a b na' a' b'} : IL.Ilam na a b = IL.Ilam na' a' b' -> na = na' /\ a = a' /\ b = b'.
Proof. intros E. injection E as -> -> ->. auto. Qed.

Lemma subst_idsn_lift_1 b : (lift 1 1 b) {0 := tRel 0} = b.
Proof. exact (VGClosHolds.subst_idsn_lift 1 b). Qed.

Lemma rigid_prod na vA vB r t B :
  typing Σ Γr r B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans r)) -> twf (Tprod na vA vB) ->
  ILLazyDecode.tdec (Tprod na vA vB) (cnn r) -> LazyReadback.trbw (Tprod na vA vB) = Some (cnn t) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans t)) -> reds_a Σk Γk r t -> holds (Tprod na vA vB) t ->
  ∥ vview_of Σ declarations P Γ t (HProd na vA vB) [] (Tprod na vA vB) ∥.
Proof.
  intros hr HL Hw Hd Ecs HLs rs Hh. pose proof HS as (wfΣ' & hInj & translated).
  inversion Hw as [| | | | |? ? tc rho HwA Hwc|]; subst.
  inversion Hwc as [? ? Hrho Hcl Hfx Hlam| | | | | |]; subst.
  destruct tc as [| | |na' A0 B0| | | | | | | |]; try discriminate Hlam.
  assert (Hd2 : exists tA es, ILLazyDecode.tdec vA tA /\ ILLazyDecode.tdecs rho es /\
     cnn r = IL.Iprod na tA (ILDecode.dsubst es 1 B0)).
  { inversion Hd as [| | | | | |? ? ? tA ? ? B' HdA HdB E1 E2|]; subst.
    inversion HdB as [? ? es Hes _ _ E3 E4| | | | | | |]; subst.
    exists tA, es. split; [exact HdA|split; [exact Hes|reflexivity]]. }
  clear Hd. destruct Hd2 as (tA & es & HdA & Hes & Er).
  pose proof (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated hr) as pf.
  change (cnn r) with (ts 0 (trans r)) in Er.
  destruct (LazyEngineFrag.ts_inv_prod declarations tb lvl 0 (trans r) na _ _ (LazyFrontOk.pfrag_rfrag _ _ pf) Er) as (Ar0 & Br0 & Etr).
  destruct (OriginSyntactic.tred_prod_inv Etr) as (sA & sB & Ar & Br & -> & _ & _).
  cbn [trans] in Er. rewrite ts_prod_eq in Er. destruct (iprod_inj Er) as (_ & EA & EB). clear Er.
  destruct (reds_prod_inv Γk na sA sB Ar Br t rs) as (At & Bt & -> & rA & rB).
  (* readback *)
  rewrite LazyReadbackFacts.trbw_prod in Ecs. destruct (LazyReadback.trbw vA) as [uA|] eqn:EuA; [|discriminate].
  rewrite LazyReadbackFacts.trbw_clos in Ecs. destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees'; [|discriminate].
  rewrite ILStepCalc.dsubst_lam in Ecs. cbn -[LazyFront.trans_at ILDecode.dsubst] in Ecs. apply some_eq in Ecs.
  unfold canon in Ecs.
  rewrite ts_prod_eq in Ecs. destruct (iprod_inj Ecs) as (_ & EuA' & EB'). clear Ecs.
  (* leaves, typing *)
  cbn [trans] in HL, HLs. rewrite LazyReflect.lv_prod in HL, HLs.
  apply Forall_app in HL as [HLA HLB]. apply Forall_app in HLs as [HLA' HLB'].
  destruct (inversion_tProd hr) as [hA hB]. pose proof (unlift_TypUniv hA) as hA'. cbn in hA'.
  pose proof (reds_typing' hA' rA) as hAt.
  pose proof (context_conversion_typing (wfΣ := wfΣ') hconv wΓ (reds_typing' hr rs)) as htΓ.
  constructor. apply (vvo_head _ _ _ _ _ (tProd na sA sB At Bt) B); [|exact htΓ|exact Hh|apply vfr_nil].
  destruct (inversion_tProd htΓ) as [_ hBt].
  apply vho_prod.
  - apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv vA Ar At).
    split; [exact HwA|]. split; [split; [change (cnn Ar) with (ts 0 (trans Ar)); rewrite EA; exact HdA|exact HLA]|]. split; [eexists; exact hA'|].
    split; [exact rA|]. exists uA. split; [exact EuA|]. rewrite EuA'. exact (img_canon' hAt HLA').
  - assert (Ha0 : tnest_arity B0 = 0).
    { destruct B0 as [| | |nb Ab bb| | | | | | | |]; try reflexivity. exfalso.
      rewrite ILStepCalc.dsubst_lam in EB.
      destruct (LazyReflect.ts_inv_lam declarations tb lvl 1 (trans Br) _ _ _
        (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated hB)) EB) as (? & ? & Eb & _).
      destruct (OriginSyntactic.tred_lambda_inv Eb) as (? & ? & ? & ? & ? & -> & _).
      exact (lambda_not_sort wfΣ' hInj hB). }
    apply (VGClosHolds.CL_prod_cod HS P Γ [vass na sA At] (Γr ,, vass na sA Ar) Br Bt na' A0 B0 rho es es');
      [|reflexivity|exact Ha0|exact Hwc|exact Hes|symmetry; exact EB|exact Ees'|exact EB'|exact HLB'].
    split; [exact Hc|]. split; [repeat constructor|]. split; [exact (typing_wf_local hBt)|].
    split; [exact (conv_push na sA Ar At hA' rA)|]. split; [eexists; exact hB|]. split; [exact (rk' (Δ := [vass na sA Ar]) rB)|exact HLB].
Qed.

(** A held λ applied to one held argument: β. *)
Lemma beta_apply n Γ0 v na sA sB A Bty b T x a C v' :
  typing Σ Γ0 (tLambda na sA sB A Bty b) T -> vholds Σ declarations P Γ0 v (tLambda na sA sB A Bty b) ->
  vholds Σ declarations P Γ0 x a -> typing Σ Γ0 a A -> typing Σ Γ0 (b {0 := a}) C ->
  vapply n P v [x] = Some v' -> ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ0 (b {0 := a}) C v' ∥.
Proof.
  pose proof HS as (wfΣ' & hInj & _). intros h Hh Hx ha hC Hv.
  destruct (inversion_tLambda h) as (hA & hB & hb).
  assert (htl : typing Σ Γ0 (tLambda na sA sB A Bty b) (tProd na sA sB A Bty)) by (econstructor; eassumption).
  assert (happ : typing Σ Γ0 (mkApps (tLambda na sA sB A Bty b) [mk_app_annot na sA sB A Bty a]) (Bty {0 := a}))
    by (cbn; econstructor; eassumption).
  destruct (apply_holds HS n P Γ0 _ [mk_app_annot na sA sB A Bty a] _ v [x] v' happ Hh
    (Forall2_cons _ _ Hx (Forall2_nil _)) Hv) as [(u & Hu & c)].
  constructor. exists u. split; [exact Hu|].
  assert (rb : reds_a Σ Γ0 (mkApps (tLambda na sA sB A Bty b) [mk_app_annot na sA sB A Bty a]) (b {0 := a}))
    by (cbn; exact (rs_step _ _ _ (EngineSpec.ra_beta _ _ _ _ _ _ _ _ _ _ _ _ _ _) (rs_refl _))).
  destruct (reds_cumul wfΣ' hInj happ rb) as [c1 _].
  pose proof (cv_of wfΣ' (cumul_Sym typing Σ _ Conv _ _ _ c1) C hC) as s1.
  pose proof (snd (cumul_typing wfΣ' _ Conv _ _ _ s1)) as hm.
  exact (cumul_Trans typing Σ _ Conv _ _ _ _ (wf_local_closed_context (typing_wf_local hC)) s1 (cv_of wfΣ' c C hm)).
Qed.

Lemma ts_lam_eq na A b : ts 0 (Ast.tLambda na A b) = IL.Ilam na (ts 0 A) (ts 1 b).
Proof. apply LazyReflect.tr_lam. Qed.

(** The body closure of a held λ value is the value itself. *)
Lemma lam_clos v na sA sB A Bty b T :
  holds v (tLambda na sA sB A Bty b) -> typing Σ Γ (tLambda na sA sB A Bty b) T ->
  LazyReadback.trbw v = Some (cnn (tLambda na sA sB A Bty b)) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans (tLambda na sA sB A Bty b))) ->
  vholds_clos Σ declarations P Γ v [vass na sA A] b.
Proof.
  pose proof HS as (wfΣ' & hInj & _). intros Hh h Ecs HL.
  destruct (inversion_tLambda h) as (hA & hB & hb). pose proof (typing_wf_local hb) as wΓ'.
  split; [|split].
  - intros n B v' _ _ hb' Hv. cbn [vfresh_args length seq map] in Hv. rewrite Nat.add_0_r in Hv.
    pose proof (holds_lift HS P Γ [vass na sA A] v _ Hh ltac:(repeat constructor) wΓ') as Hl.
    pose proof (PCUICWeakeningTyp.weakening Σ Γ [vass na sA A] _ _ wfΣ' wΓ' h) as hl.
    cbn [length] in Hl, hl. cbn [lift] in Hl, hl.
    pose proof (fresh_holds P Γ na sA A Hc wΓ') as Hf.
    assert (h0 : typing Σ (Γ ,,, [vass na sA A]) (tRel 0) (lift0 1 A)) by exact (type_Rel _ _ 0 (vass na sA A) wΓ' eq_refl).
    pose proof (subst_idsn_lift_1 b) as Eb.
    rewrite <- Eb in hb' |- *.
    exact (beta_apply n _ v na sA sB _ _ _ _ _ (tRel 0) B v' hl Hl Hf h0 hb' Hv).
  - intros n vs ts0 C v' Hvs hs hC Hv.
    pose proof (PCUICSubslet.subslet_length hs) as El. rewrite List.length_rev in El.
    destruct ts0 as [|a1 [|? ?]]; cbn [length] in El; try lia. cbn [List.rev app] in hs, hC |- *.
    inversion hs as [|Δ0 s0 na0 sT0 a0 T0 hs0 ha0 E1 E2|]; subst. rewrite PCUICLiftSubst.subst_empty in ha0.
    inversion Hvs as [|x ? ? ? Hx Hnil]; subst. inversion Hnil; subst.
    exact (beta_apply n Γ v na sA sB A Bty b T x a1 C v' h Hh Hx ha0 hC Hv).
  - exists (cnn (tLambda na sA sB A Bty b)). split; [exact Ecs|].
    cbn [trans] in HL |- *. rewrite LazyReflect.lv_lam in HL. apply Forall_app in HL as [_ HLb].
    unfold canon. rewrite ts_lam_eq. split; [reflexivity|exact HLb].
Qed.

Lemma dsubst_nil_cnn x : ILDecode.dsubst [] 0 (cnn x) = cnn x.
Proof. unfold ILDecode.dsubst. rewrite IL.isubst_nil. apply LazyReflect.strip_tr. Qed.

(** A suspension of a canonical code, held at its term (witness: the term itself). *)
Lemma susp_canon_holds x B : typing Σ Γ x B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans x)) ->
  holds (vsusp P (cnn x) []) x.
Proof.
  intros hx HLx. destruct (VGWhnf.canon_scoped HS P Γ x B Hc hx HLx) as [Hcl Hfx].
  apply (holds_of_cw P Γ Γ Hc Hc wΓ wΓ (cumul_ctx_pb_refl wΓ) _ x x).
  split; [exact (vsusp_twf HS P Γ _ [] Hc (Forall_nil _) Hcl Hfx)|].
  split; [split; [|exact HLx]|]. 
  { pose proof (vsusp_tdec P (cnn x) [] [] ILLazyDecode.tds_nil Hcl) as Hd. rewrite dsubst_nil_cnn in Hd. exact Hd. }
  split; [eexists; exact hx|]. split; [exact (rs_refl _)|].
  exists (cnn x). split; [|exact (img_canon' hx HLx)].
  unfold vsusp. rewrite LazyReadbackFacts.trbw_thunk. cbn -[ILDecode.dsubst canon]. rewrite dsubst_nil_cnn. reflexivity.
Qed.

(** An under-applied λ: the view from the readback alone. *)
Lemma rigid_lam_rb v t T : holds v t -> typing Σ Γ t T -> LazyReadback.trbw v = Some (cnn t) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans t)) ->
  forall na A' b', LazyReadback.trbw v = Some (IL.Ilam na A' b') ->
  ∥ vview_of Σ declarations P Γ t (HLambda na (pap_dom P v) v) [] v ∥.
Proof.
  pose proof HS as (wfΣ' & hInj & translated). intros Hh ht Ecs HLs na A' b' E2.
  rewrite Ecs in E2. apply some_eq in E2. change (cnn t) with (ts 0 (trans t)) in E2.
  destruct (LazyReflect.ts_inv_lam declarations tb lvl 0 (trans t) _ _ _
    (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated ht)) E2) as (A0 & b0 & Et & EA & _).
  destruct (OriginSyntactic.tred_lambda_inv Et) as (sA & sB & At & Bt & bt & -> & -> & _).
  unfold pap_dom. rewrite Ecs. change (cnn (tLambda na sA sB At Bt bt)) with (ts 0 (trans (tLambda na sA sB At Bt bt))).
  rewrite E2, EA.
  constructor. apply (vvo_head _ _ _ _ _ (tLambda na sA sB At Bt bt) T); [|exact ht|exact Hh|apply vfr_nil].
  destruct (inversion_tLambda ht) as (hA & _ & _). pose proof (unlift_TypUniv hA) as hA'. cbn in hA'.
  pose proof HLs as HL'. cbn [trans] in HL'. rewrite LazyReflect.lv_lam in HL'. apply Forall_app in HL' as [HLA _].
  apply vho_lambda; [exact (susp_canon_holds At _ hA' HLA)|exact (lam_clos v na sA sB At Bt bt T Hh ht Ecs HLs)].
Qed.

(** A λ closure: the domain from the witness's. *)
Lemma rigid_clos na A b rho r t B :
  typing Σ Γr r B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans r)) -> twf (Tclos (IL.Ilam na A b) rho) ->
  ILLazyDecode.tdec (Tclos (IL.Ilam na A b) rho) (cnn r) -> LazyReadback.trbw (Tclos (IL.Ilam na A b) rho) = Some (cnn t) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans t)) -> reds_a Σk Γk r t -> holds (Tclos (IL.Ilam na A b) rho) t ->
  ∥ vview_of Σ declarations P Γ t (HLambda na (vsusp P A rho) (Tclos (IL.Ilam na A b) rho)) [] (Tclos (IL.Ilam na A b) rho) ∥.
Proof.
  intros hr HL Hw Hd Ecs HLs rs Hh. pose proof HS as (wfΣ' & hInj & translated).
  inversion Hw as [? ? Hrho Hcl Hfx _| | | | | |]; subst.
  cbn [IL.iclosed IL.ifix_ok] in Hcl, Hfx. apply andb_prop in Hcl as [HclA _]. apply andb_prop in Hfx as [HfxA _].
  assert (Hd2 : exists es, ILLazyDecode.tdecs rho es /\ cnn r = ILDecode.dsubst es 0 (IL.Ilam na A b)).
  { inversion Hd as [? ? es Hes _ _ E1 E2| | | | | | |]; subst. exists es. split; [exact Hes|reflexivity]. }
  clear Hd. destruct Hd2 as (es & Hes & Er). rewrite ILStepCalc.dsubst_lam in Er.
  change (cnn r) with (ts 0 (trans r)) in Er.
  destruct (LazyReflect.ts_inv_lam declarations tb lvl 0 (trans r) _ _ _
    (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated hr)) Er) as (A0 & b0 & Etr & EA & _).
  destruct (OriginSyntactic.tred_lambda_inv Etr) as (sA & sB & Ar & Br & br & -> & -> & _).
  destruct (reds_lambda_inv Γk na sA sB Ar Br br t rs) as (At & bt & -> & rA & _).
  pose proof (context_conversion_typing (wfΣ := wfΣ') hconv wΓ (reds_typing' hr rs)) as htΓ.
  rewrite LazyReadbackFacts.trbw_clos in Ecs. destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees'; [|discriminate].
  pose proof Ecs as Ecs0. apply some_eq in Ecs0. rewrite ILStepCalc.dsubst_lam in Ecs0.
  change (cnn (tLambda na sA sB At Br bt)) with (ts 0 (trans (tLambda na sA sB At Br bt))) in Ecs0.
  cbn [trans] in Ecs0. rewrite ts_lam_eq in Ecs0. destruct (ilam_inj Ecs0) as (_ & EA' & _).
  cbn [trans] in HL, HLs. rewrite LazyReflect.lv_lam in HL, HLs.
  apply Forall_app in HL as [HLA _]. pose proof HLs as HLs0. apply Forall_app in HLs0 as [HLA' _].
  destruct (inversion_tLambda hr) as (hA & _ & _). pose proof (unlift_TypUniv hA) as hA'. cbn in hA'.
  constructor. apply (vvo_head _ _ _ _ _ (tLambda na sA sB At Br bt) B); [|exact htΓ|exact Hh|apply vfr_nil].
  apply vho_lambda.
  - apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ Ar At).
    split; [exact (vsusp_twf HS P Γ A rho Hc Hrho HclA HfxA)|].
    split; [split; [|exact HLA]|].
    { change (cnn Ar) with (ts 0 (trans Ar)). rewrite <- EA. exact (vsusp_tdec P A rho es Hes HclA). }
    split; [eexists; exact hA'|]. split; [exact rA|].
    exists (ILDecode.dsubst es' 0 A). split; [unfold vsusp; rewrite LazyReadbackFacts.trbw_thunk, Ees'; reflexivity|].
    rewrite EA'. exact (img_canon' (reds_typing' hA' rA) HLA').
  - apply (lam_clos _ na sA sB At Br bt B Hh htΓ); [|cbn [trans]; rewrite LazyReflect.lv_lam; exact HLs].
    rewrite LazyReadbackFacts.trbw_clos, Ees'. exact Ecs.
Qed.

Lemma ind_of_trans {Γ0 x A0 i u targs} : typing Σ Γ0 x A0 -> trans x = Ast.mkApps (Ast.tInd i u) targs ->
  ∑ l, (x = tInd i u l) × (map trans l = targs).
Proof.
  pose proof HS as (wfΣ' & hInj & translated). intros hx E.
  destruct (Normalization.trans_spine_view (t := x) (f := Ast.tInd i u) (args := targs) eq_refl E) as (h & sp & -> & nh & [[[Eh Es]|(i' & u' & l & -> & Ef)]|(? & ? & ? & ? & _ & Ef)]).
  - apply Normalization.tred_ind_inv in Eh as ->.
    rewrite (Normalization.saturated_spine wfΣ' hInj hx (inl (existT _ i (existT _ u (existT _ [] eq_refl))))) in E, Es |- *.
    exists []. cbn in Es |- *. split; [reflexivity|exact Es].
  - injection Ef as <- <-.
    rewrite (Normalization.saturated_spine wfΣ' hInj hx (inl (existT _ i (existT _ u (existT _ l eq_refl))))) in E |- *.
    exists l. split; [reflexivity|]. cbn [mkApps trans] in E. apply (tmkApps_inj _ _ _ _ E eq_refl eq_refl).
  - discriminate Ef.
Qed.

Lemma ctor_of_trans {Γ0 x A0 i k u targs} : typing Σ Γ0 x A0 -> trans x = Ast.mkApps (Ast.tConstruct i k u) targs ->
  ∑ l, (x = tConstruct i k u l) × (map trans l = targs).
Proof.
  pose proof HS as (wfΣ' & hInj & translated). intros hx E.
  destruct (Normalization.trans_spine_view (t := x) (f := Ast.tConstruct i k u) (args := targs) eq_refl E) as (h & sp & -> & nh & [[[Eh Es]|(? & ? & ? & _ & Ef)]|(i' & k' & u' & l & -> & Ef)]).
  - apply Normalization.tred_construct_inv in Eh as ->.
    rewrite (Normalization.saturated_spine wfΣ' hInj hx (inr (existT _ i (existT _ k (existT _ u (existT _ [] eq_refl)))))) in E, Es |- *.
    exists []. cbn in Es |- *. split; [reflexivity|exact Es].
  - discriminate Ef.
  - injection Ef as <- <- <-.
    rewrite (Normalization.saturated_spine wfΣ' hInj hx (inr (existT _ i (existT _ k (existT _ u (existT _ l eq_refl)))))) in E |- *.
    exists l. split; [reflexivity|]. cbn [mkApps trans] in E. apply (tmkApps_inj _ _ _ _ E eq_refl eq_refl).
Qed.

Lemma Forall_concat_map_elim {X Y} (f : X -> list Y) (Q : Y -> Prop) l :
  Forall Q (concat (map f l)) -> Forall (fun a => Forall Q (f a)) l.
Proof.
  intros H. apply Forall_forall. intros a Ha. apply Forall_forall. intros y Hy. apply (proj1 (Forall_forall _ _) H).
  apply in_concat. exists (f a). split; [apply in_map; exact Ha|exact Hy].
Qed.

(** A list of children (arguments of a saturated node). *)
Lemma args_cw_l : forall vs xs rs ss us,
  Forall twf vs -> ILLazyDecode.tdecs vs xs -> xs = map (fun a => cnn a) rs ->
  Forall (fun a => Forall L (LazyFront.leaves_at lvl declarations 0 (trans a))) rs ->
  All (fun a => ∑ B, typing Σ Γr a B) rs -> All2 (reds_a Σk Γk) rs ss ->
  LazyReadback.trbws vs = Some us -> map img us = map trans ss ->
  Forall2 (fun v a => holds v a) vs ss.
Proof.
  intros vs xs rs ss us Hw Hd. revert rs ss us.
  induction Hd as [|v vs x xs Hd1 Hds IH]; intros rs ss us Ex HL Ht Hr Eus Eimg.
  - destruct rs; [|discriminate]. inversion Hr; subst. constructor.
  - destruct rs as [|a rs]; [discriminate|]. cbn in Ex. injection Ex as Ex Exs. subst x.
    inversion Hr as [|? a' ? ss' ra Hr']; subst.
    apply Forall_cons_iff in Hw as [Hw1 Hws]. apply Forall_cons_iff in HL as [HL1 HLs].
    inversion Ht as [|? ? Ht1 Hts]; subst.
    rewrite LazyReadbackFacts.trbws_cons in Eus.
    destruct (LazyReadback.trbw v) as [u|] eqn:Eu; [|discriminate].
    destruct (LazyReadback.trbws vs) as [us'|] eqn:Eus'; [|discriminate]. injection Eus as <-.
    cbn [map] in Eimg. injection Eimg as Ei Eis.
    constructor.
    + apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ a). split; [exact Hw1|]. split; [split; [exact Hd1|exact HL1]|].
      split; [exact Ht1|]. split; [exact ra|]. exists u. split; [exact Eu|exact Ei].
    + exact (IH Hws rs ss' us' eq_refl HLs Hts Hr' eq_refl Eis).
Qed.

Lemma ts_mkApps0 f args : ts 0 (Ast.mkApps f args) = IL.mkIApps (ts 0 f) (map (ts 0) args).
Proof. apply LazyReflect.tr_mkApps. Qed.

Lemma img_ctor_spine c us : img (IL.mkIApps (IL.Ictor c) us) =
  Ast.mkApps (let '(i, k, u) := LazyFront.tb_ctor_of tb c in Ast.tConstruct i k u) (map img us).
Proof.
  rewrite LazyReadbackWhnf.img_spine_nonatom by first [intros ? ? ?; discriminate|reflexivity]. reflexivity.
Qed.

(** A constructor spine (an accumulator or a block): the arguments held. *)
Lemma rigid_ctor c vs tas us r t B hv :
  typing Σ Γr r B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans r)) ->
  Forall twf vs -> ILLazyDecode.tdecs vs tas -> IL.mkIApps (IL.Ictor c) tas = cnn r ->
  LazyReadback.trbws vs = Some us -> IL.mkIApps (IL.Ictor c) us = cnn t ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans t)) -> reds_a Σk Γk r t ->
  ∥ vview_of Σ declarations P Γ t (let '(i, k, u) := LazyFront.tb_ctor_of T c in HConstruct i k u) (cons_app vs []) hv ∥.
Proof.
  intros hr HL Hw Hd Er Eus Et HLt rs. pose proof HS as (wfΣ' & hInj & translated).
  pose proof (reds_typing' hr rs) as ht.
  change (LazyFront.tb_ctor_of T c) with (LazyFront.tb_ctor_of tb c).
  destruct (LazyFront.tb_ctor_of tb c) as [[i k] u] eqn:Ec.
  pose proof (img_canon' hr HL) as Ir. rewrite <- Er, img_ctor_spine, Ec in Ir.
  pose proof (img_canon' ht HLt) as It. rewrite <- Et, img_ctor_spine, Ec in It.
  destruct (ctor_of_trans hr (eq_sym Ir)) as (lr & -> & Elr).
  destruct (ctor_of_trans ht (eq_sym It)) as (lt & -> & Elt).
  destruct (reds_construct_inv Γk i k u lr _ rs) as (lt' & Eq & rl). injection Eq as <-.
  assert (Etas : tas = map (fun a => cnn a) lr).
  { change (cnn (tConstruct i k u lr)) with (ts 0 (trans (tConstruct i k u lr))) in Er. cbn [trans] in Er.
    rewrite ts_mkApps0 in Er. apply LazyReflect.mkIApps_inj in Er as [_ Er];
      [|intros ? ? ?; discriminate|rewrite LazyReflect.tr_ctor; intros ? ? ?; discriminate].
    rewrite Er, map_map. reflexivity. }
  cbn [trans] in HL. rewrite LazyReflect.lv_mkApps in HL. apply Forall_app in HL as [_ HL].
  rewrite map_map in HL. apply Forall_concat_map_elim in HL.
  destruct (PCUICAlphaAdmissible.inversion_tConstruct hr) as (? & ? & ? & _ & _ & _ & hi).
  pose proof (ctx_inst_typed hi) as Hty.
  constructor. replace (cons_app vs []) with (vapp_frame vs []) by (destruct vs; reflexivity).
  apply (vvo_construct _ _ _ _ _ i k u lt vs [] hv); [|apply vfr_nil].
  exact (args_cw_l vs tas lr lt us Hw Hd Etas HL Hty rl Eus (eq_sym Elt)).
Qed.

Lemma atom_lt g a : LazyFront.tb_atom_of tb g = a -> (forall j, a <> LazyFront.AHyp j) ->
  GIdx.gidx_to_nat g < LazyFront.lp_ng (vp_P P) /\ LazyFront.tb_atom_of T g = a.
Proof.
  intros E Ha. unfold vtbd in E. cbn [ValueDepth.tb_at LazyFront.tb_atom_of] in E. rewrite GIdx.gidx_ltb_spec, vngi_nat in E.
  destruct (Nat.ltb_spec (GIdx.gidx_to_nat g) (LazyFront.lp_ng (vp_P P))) as [Hlt|Hge].
  - split; [exact Hlt|]. destruct (LazyFront.tb_atom_of T g); try exact E. exfalso. exact (Ha _ (eq_sym E)).
  - exfalso. exact (Ha _ (eq_sym E)).
Qed.

Lemma accu_id_pkg g args r : twf (Taccu (TAid g) args) -> ILLazyDecode.tdec (Taccu (TAid g) args) (cnn r) ->
  Forall twf args /\ exists tas, ILLazyDecode.tdecs args tas /\ IL.mkIApps (IL.Iatom g) tas = cnn r.
Proof.
  intros Hw Hd. inversion Hw as [| | | | | |? ? _ Hargs]; subst. split; [exact Hargs|].
  inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda; subst.
  exists tas. split; [exact Hds|reflexivity].
Qed.

(** An inductive atom applied. *)
Lemma rigid_ind g args r t B i u :
  typing Σ Γr r B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans r)) -> twf (Taccu (TAid g) args) ->
  ILLazyDecode.tdec (Taccu (TAid g) args) (cnn r) -> LazyReadback.trbw (Taccu (TAid g) args) = Some (cnn t) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans t)) -> reds_a Σk Γk r t ->
  LazyFront.tb_atom_of tb g = LazyFront.AInd i u ->
  ∥ vview_of Σ declarations P Γ t (fst (vview P (Taccu (TAid g) args))) (snd (vview P (Taccu (TAid g) args)))
      (vhead_val P (Taccu (TAid g) args)) ∥.
Proof.
  intros hr HL Hw Hd Ecs HLt rs Hg. pose proof HS as (wfΣ' & hInj & translated).
  destruct (accu_id_pkg g args r Hw Hd) as [Hargs (tas & Hds & Er)]. clear Hd.
  pose proof (reds_typing' hr rs) as ht.
  rewrite LazyReadbackFacts.trbw_accu in Ecs. cbn [LazyReadback.trbw_atom] in Ecs.
  destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate]. apply some_eq in Ecs.
  assert (Hnc : forall meta j, LazyFront.tb_atom_of tb g <> LazyFront.ACofix meta j) by (rewrite Hg; discriminate).
  pose proof (img_canon' hr HL) as Ir. rewrite <- Er, (VGFrozen.img_atom_spine tb _ _ Hnc), Hg in Ir.
  pose proof (img_canon' ht HLt) as It. rewrite <- Ecs, (VGFrozen.img_atom_spine tb _ _ Hnc), Hg in It.
  cbn [LazyReadback.atom_term] in Ir, It.
  destruct (ind_of_trans hr (eq_sym Ir)) as (lr & -> & Elr).
  destruct (ind_of_trans ht (eq_sym It)) as (lt & -> & Elt).
  destruct (reds_ind_inv Γk i u lr _ rs) as (lt' & Eq & rl). injection Eq as <-.
  assert (Etas : tas = map (fun a => cnn a) lr).
  { change (cnn (tInd i u lr)) with (ts 0 (trans (tInd i u lr))) in Er. cbn [trans] in Er.
    rewrite ts_mkApps0 in Er. apply LazyReflect.mkIApps_inj in Er as [_ Er];
      [|intros ? ? ?; discriminate|rewrite LazyReflect.tr_ind; intros ? ? ?; discriminate].
    rewrite Er, map_map. reflexivity. }
  cbn [trans] in HL. rewrite LazyReflect.lv_mkApps in HL. apply Forall_app in HL as [_ HL].
  rewrite map_map in HL. apply Forall_concat_map_elim in HL.
  destruct (PCUICAlphaAdmissible.inversion_tInd hr) as (? & ? & _ & _ & _ & hi).
  pose proof (ctx_inst_typed hi) as Hty.
  destruct (atom_lt g _ Hg ltac:(discriminate)) as [Hlt Ea].
  unfold vview. cbn [vspine vhead_val]. unfold atom_view.
  rewrite GIdx.gidx_leb_spec, vngi_nat. destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P P)) (GIdx.gidx_to_nat g)); [lia|]. rewrite Ea. cbn [fst snd].
  constructor. replace (cons_app args []) with (vapp_frame args []) by (destruct args; reflexivity).
  apply (vvo_ind _ _ _ _ _ i u lt args [] _); [|apply vfr_nil].
  exact (args_cw_l args tas lr lt us Hargs Hds Etas HL Hty rl Eus (eq_sym Elt)).
Qed.

(** A sort atom. *)
Lemma rigid_sort g args r t B s :
  typing Σ Γr r B -> twf (Taccu (TAid g) args) ->
  LazyReadback.trbw (Taccu (TAid g) args) = Some (cnn t) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans t)) -> reds_a Σk Γk r t ->
  holds (Taccu (TAid g) args) t -> rshape (trans t) ->
  LazyFront.tb_atom_of tb g = LazyFront.ASort s ->
  ∥ vview_of Σ declarations P Γ t (fst (vview P (Taccu (TAid g) args))) (snd (vview P (Taccu (TAid g) args)))
      (vhead_val P (Taccu (TAid g) args)) ∥.
Proof.
  intros hr Hw Ecs HLt rs Hh HnA Hg. pose proof HS as (wfΣ' & hInj & translated).
  pose proof (reds_typing' hr rs) as ht.
  pose proof (context_conversion_typing (wfΣ := wfΣ') hconv wΓ ht) as htΓ.
  rewrite LazyReadbackFacts.trbw_accu in Ecs. cbn [LazyReadback.trbw_atom] in Ecs.
  destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate]. apply some_eq in Ecs.
  assert (Hnc : forall meta j, LazyFront.tb_atom_of tb g <> LazyFront.ACofix meta j) by (rewrite Hg; discriminate).
  pose proof (img_canon' ht HLt) as It. rewrite <- Ecs, (VGFrozen.img_atom_spine tb _ _ Hnc), Hg in It.
  cbn [LazyReadback.atom_term] in It.
  destruct us as [|u0 us]; [|rewrite <- It in HnA; discriminate (rshape_head _ _ HnA eq_refl)].
  destruct args as [|a args]; [|rewrite LazyReadbackFacts.trbws_cons in Eus;
    destruct (LazyReadback.trbw a); [destruct (LazyReadback.trbws args)|]; discriminate Eus].
  cbn in It. apply eq_sym, LazyEngineTyped.tred_sort_inv in It as ->.
  destruct (atom_lt g _ Hg ltac:(discriminate)) as [Hlt Ea].
  unfold vview. cbn [vspine vhead_val]. unfold atom_view.
  rewrite GIdx.gidx_leb_spec, vngi_nat. destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P P)) (GIdx.gidx_to_nat g)); [lia|]. rewrite Ea. cbn [fst snd cons_app].
  constructor. apply (vvo_head _ _ _ _ _ (tSort s) B); [apply vho_sort|exact htΓ|exact Hh|apply vfr_nil].
Qed.

Lemma F_on : ILRed.f_beta (vF P) = true /\ ILRed.f_zeta (vF P) = true.
Proof. pose proof Hc as (_ & Er & _). exact (conj (f_vbeta P Er) (f_vzeta P Er)). Qed.

Lemma tdecs_susp es rho : ILLazyDecode.tdecs rho es -> forall l, forallb (IL.iclosed #|rho|) l = true ->
  ILLazyDecode.tdecs (map (fun p => vsusp P p rho) l) (map (ILDecode.dsubst es 0) l).
Proof.
  intros Hes. induction l as [|p l IH]; intros H; cbn in H |- *; [constructor|].
  apply andb_prop in H as [H1 H2]. constructor; [exact (vsusp_tdec P p rho es Hes H1)|exact (IH H2)].
Qed.

Lemma twf_susp rho : Forall twf rho -> forall l, forallb (IL.iclosed #|rho|) l = true -> forallb IL.ifix_ok l = true ->
  Forall twf (map (fun p => vsusp P p rho) l).
Proof.
  intros Hr. induction l as [|p l IH]; intros H1 H2; cbn in H1, H2 |- *; [constructor|].
  apply andb_prop in H1 as [H1 H1']. apply andb_prop in H2 as [H2 H2'].
  constructor; [exact (vsusp_twf HS P Γ p rho Hc Hr H1 H2)|exact (IH H1' H2')].
Qed.

Lemma trbws_susp rho es' : LazyReadback.trbws rho = Some es' -> forall l,
  LazyReadback.trbws (map (fun p => vsusp P p rho) l) = Some (map (ILDecode.dsubst es' 0) l).
Proof.
  intros He. induction l as [|p l IH]; [reflexivity|]. cbn [map]. rewrite LazyReadbackFacts.trbws_cons.
  unfold vsusp at 1. rewrite LazyReadbackFacts.trbw_thunk, He. rewrite IH. reflexivity.
Qed.

Lemma img_case ci pars pr tv brs : exists a b c d, img (IL.Icase ci pars pr tv brs) = Ast.tCase a b c d.
Proof.
  cbn [LazyReadback.il_to_tterm]. unfold LazyReadback.case_term.
  destruct (LazyFront.tb_inst_of tb (IL.ci_inst_i ci)) as [u o]. destruct o; eauto.
Qed.

Lemma img_nonatom h us : (forall f a, h <> IL.Iapp f a) -> LazyReadback.atom_head h = None ->
  img (IL.mkIApps h us) = Ast.mkApps (img h) (map img us).
Proof. apply LazyReadbackWhnf.img_spine_nonatom. Qed.

Lemma cofix_leaves m i : Forall L (LazyFront.leaves_at lvl declarations 0 (trans (tCoFix m i))) ->
  L (LazyFront.Latom (LazyFront.ACofix (LazyFront.cofix_meta (map OriginSyntactic.tred_erased_def m)) i)) /\
  forall k d, nth_error m k = Some d ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans (dtype d))) /\
  Forall L (LazyFront.leaves_at lvl declarations #|m| (trans (dbody d))).
Proof.
  rewrite OriginSyntactic.tred_trans_cofix, LazyReflect.lv_cofix. intros H.
  apply Forall_cons_iff in H as [Ha H]. split; [exact Ha|]. intros k d E.
  apply Forall_cons_iff in H as [_ H]. apply Forall_app in H as [_ H].
  pose proof (in_map OriginSyntactic.tred_erased_def _ _ (nth_error_In _ _ E)) as Hin.
  split; apply Forall_forall; intros x Hx; apply (proj1 (Forall_forall _ _) H); apply in_concat;
    eexists; (split; [apply in_map; exact Hin|]); cbn beta; apply in_app_iff.
  - left. exact Hx.
  - right. rewrite length_map, Nat.add_0_r. exact Hx.
Qed.

Lemma cnn_cofix_spine m i l :
  cnn (mkApps (tCoFix m i) l) =
  IL.mkIApps (IL.Iatom (LazyFront.tb_atom tb (LazyFront.ACofix (LazyFront.cofix_meta (map OriginSyntactic.tred_erased_def m)) i)))
    (LazyEngineFrag.cofix_comps_of declarations tb lvl 0 (map OriginSyntactic.tred_erased_def m) ++ map (fun a => cnn a.(aa_arg)) l).
Proof.
  change (cnn (mkApps (tCoFix m i) l)) with (ts 0 (trans (mkApps (tCoFix m i) l))).
  rewrite trans_mkApps, ts_mkApps0, OriginSyntactic.tred_trans_cofix, LazyReflect.tr_cofix, IL.mkIApps_app.
  f_equal. rewrite map_map. reflexivity.
Qed.

(** An inert cofixpoint atom applied.  The types are the encoding's
    arguments; the bodies are closures over the readbacks of the
    encoding's bodies ([cofix_body], closed, environment [[]]), whose
    witness is the held term's own body. *)
Lemma rigid_cofix g args r t B meta j :
  typing Σ Γr r B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans r)) -> twf (Taccu (TAid g) args) ->
  ILLazyDecode.tdec (Taccu (TAid g) args) (cnn r) -> LazyReadback.trbw (Taccu (TAid g) args) = Some (cnn t) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans t)) -> reds_a Σk Γk r t ->
  LazyFront.tb_atom_of tb g = LazyFront.ACofix meta j ->
  ∥ vview_of Σ declarations P Γ t (fst (vview P (Taccu (TAid g) args))) (snd (vview P (Taccu (TAid g) args)))
      (vhead_val P (Taccu (TAid g) args)) ∥.
Proof.
  intros hr HL Hw Hd Ecs HLt rs Hg. pose proof HS as (wfΣ' & hInj & translated).
  pose proof (proj1 (VGOps.inst_at HS P Γ Hc wΓ)) as FO.
  destruct (accu_id_pkg g args r Hw Hd) as [Hargs (tas & Hds & Er)]. clear Hd.
  assert (Hwa : ILLazyInv.twf_atom (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) (TAid g))
    by (inversion Hw; assumption).
  rewrite LazyReadbackFacts.trbw_accu in Ecs. cbn [LazyReadback.trbw_atom] in Ecs.
  destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate]. apply some_eq in Ecs.
  destruct (atom_lt g _ Hg ltac:(discriminate)) as [Hlt Ea].
  (* the witness is a cofixpoint spine *)
  pose proof (pfrag_r HS Γr hr) as pf.
  change (cnn r) with (ts 0 (trans r)) in Er.
  destruct (LazyEngineFrag.ts_atom_spine declarations tb lvl 0 (trans r) g tas (LazyFrontOk.pfrag_rfrag _ _ pf) (eq_sym Er))
    as (th & targs & Es & Hna & Hfh & [(Eh & Etas & Hnc)|(mfix0 & i & -> & Eg & Etas)]).
  { exfalso. pose proof HL as HL'. rewrite Es, LazyReflect.lv_mkApps in HL'. apply Forall_app in HL' as [HLh _].
    destruct (LazyEngineFrag.ts_atom_head declarations tb lvl 0 th g Hfh Hna Hnc Eh) as
      [(k & -> & _ & Eg)|[(σ & -> & Eg)|[(c & u & -> & Eg)|(i & u & -> & Eg)]]].
    all: first [rewrite LazyReflect.lv_rel in HLh | rewrite LazyReflect.lv_sort in HLh
              | rewrite LazyReflect.lv_const in HLh | rewrite LazyReflect.lv_ind in HLh].
    all: cbn [Nat.ltb Nat.leb] in HLh; apply Forall_cons_iff in HLh as [HLa _].
    all: pose proof (VGView.L_inv P Γ FO _ HLa) as Hi; cbn [LazyReadbackTrans.leaf_inv] in Hi;
         rewrite <- Eg, Hg in Hi; discriminate Hi. }
  destruct (LazyEngineTyped.origin_spine hr Es eq_refl I) as [h [spr [U' [-> [eh [ess hh]]]]]].
  destruct (trans_cofix_inv _ _ _ eh) as (mr & -> & ->). subst targs.
  destruct (leaves_spine P Γ HL) as [HLh HLa].
  destruct (cofix_leaves _ _ HLh) as [HLc HLcomp].
  pose proof (VGView.L_inv P Γ FO _ HLc) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
  rewrite <- Eg, Hg in Hi. injection Hi as Emeta0 Ej. subst meta i.
  (* the held term *)
  destruct (reds_mkApps_rigid Γk _ (rg_cofix mr j) spr t rs) as (h' & l' & -> & rh & rl).
  destruct (reds_cofix_inv _ _ _ _ rh) as (mt & -> & fc).
  pose proof (reds_typing' hr rs) as ht.
  pose proof (context_conversion_typing (wfΣ := wfΣ') hconv wΓ ht) as htΓ.
  destruct (PCUICAnnotatedSpine.annotated_mkApps_head htΓ) as [U'' hhΓ].
  destruct (PCUICAnnotatedSpine.annotated_mkApps_head ht) as [U3 hh'].
  destruct (leaves_spine P Γ HLt) as [HLht HLat].
  destruct (cofix_leaves _ _ HLht) as [_ HLcompt].
  rewrite cnn_cofix_spine in Ecs.
  apply LazyReflect.mkIApps_inj in Ecs as [Eg' Eus']; [|intros ? ? ?; discriminate|intros ? ? ?; discriminate].
  (* the arguments: the encoding, then the spine *)
  destruct fc as [Elen Hcomp].
  set (mr0 := map OriginSyntactic.tred_erased_def mr) in *.
  set (mt0 := map OriginSyntactic.tred_erased_def mt) in *.
  assert (Elr : #|mr0| = #|mr|) by apply length_map.
  assert (Elt : #|mt0| = #|mt|) by apply length_map.
  apply ILLazyDecode.tdecs_Forall2 in Hds. rewrite Etas in Hds.
  apply Forall2_app_inv_r in Hds as (A1 & A2 & HA1 & HA2 & ->).
  assert (EA1 : #|A1| = (2 * #|mr|)%nat).
  { rewrite (Forall2_length HA1). unfold LazyEngineFrag.cofix_comps_of. rewrite length_pairs. congruence. }
  destruct (trbws_app_inv A1 A2 us Eus) as (us1 & us2 & Eus1 & Eus2 & ->).
  assert (El1 : #|us1| = #|LazyEngineFrag.cofix_comps_of declarations tb lvl 0 mt0|).
  { rewrite (LazyReadbackFacts.trbws_length _ _ Eus1). unfold LazyEngineFrag.cofix_comps_of. rewrite length_pairs. lia. }
  destruct (app_inj_len _ _ _ _ El1 Eus') as [-> ->].
  apply Forall_app in Hargs as [Hw1 Hw2].
  assert (Emeta : #|LazyFront.cofix_meta mr0| = #|mr|) by (unfold LazyFront.cofix_meta; rewrite length_map; exact Elr).
  assert (Esp : cofix_split (LazyFront.cofix_meta mr0) (A1 ++ A2) = (fst (cofix_split (LazyFront.cofix_meta mr0) A1), A2))
    by (apply cofix_split_app; lia).
  destruct (cofix_split_nth (LazyFront.cofix_meta mr0) A1 ltac:(lia)) as [Elds Hnth].
  unfold vview. cbn [vspine vhead_val]. unfold atom_view.
  rewrite GIdx.gidx_leb_spec, vngi_nat. destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P P)) (GIdx.gidx_to_nat g)); [lia|]. rewrite Ea, Esp. cbn [fst snd].
  replace (#|A1 ++ A2| - #|A2|) with #|A1| by (rewrite length_app; lia).
  rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all.
  set (ds := fst (cofix_split (LazyFront.cofix_meta mr0) A1)) in *.
  constructor. apply (vvo_head _ _ _ _ _ (tCoFix mt j) U'').
  - (* the block *)
    apply vho_cofix. split.
    { unfold cofix_bodies. rewrite length_map, Elds, Emeta. exact Elen. }
    intros k na ty ra b dt Ek Edt.
    unfold cofix_bodies in Ek. rewrite nth_error_map in Ek.
    destruct (nth_error ds k) as [[[[na0 ty0] ra0] b0]|] eqn:Ek0; [|discriminate]. cbn in Ek. injection Ek as <- <- <- <-.
    destruct (Hnth k na0 ty0 ra0 b0 Ek0) as (Em & Ety & Eb).
    unfold LazyFront.cofix_meta in Em. rewrite nth_error_map in Em. unfold mr0 in Em. rewrite nth_error_map in Em.
    destruct (nth_error mr k) as [dr|] eqn:Edr; [|discriminate]. cbn in Em. injection Em as Ena Era.
    destruct (Hcomp k dr dt Edr Edt) as (Eann & rty & rbody). injection Eann as Ename Esort Erarg.
    assert (Edr0 : nth_error mr0 k = Some (OriginSyntactic.tred_erased_def dr)) by (unfold mr0; rewrite nth_error_map, Edr; reflexivity).
    assert (Edt0 : nth_error mt0 k = Some (OriginSyntactic.tred_erased_def dt)) by (unfold mt0; rewrite nth_error_map, Edt; reflexivity).
    destruct (nth_pairs (fun df => ts 0 df.(TemplateBasicAst.dtype))
      (fun df => LazyFront.hole_lams #|mr0| df.(TemplateBasicAst.dname) (IL.Iatom (LazyFront.tb_atom tb LazyFront.AHole))
                   (ts (#|mr0| + 0) df.(TemplateBasicAst.dbody))) mr0 k _ Edr0) as [Cty _].
    destruct (nth_pairs (fun df => ts 0 df.(TemplateBasicAst.dtype))
      (fun df => LazyFront.hole_lams #|mt0| df.(TemplateBasicAst.dname) (IL.Iatom (LazyFront.tb_atom tb LazyFront.AHole))
                   (ts (#|mt0| + 0) df.(TemplateBasicAst.dbody))) mt0 k _ Edt0) as [Uty Ub].
    destruct (trbws_nth A1 _ _ _ Eus1 Ety) as (uty & Euty & Nuty).
    destruct (trbws_nth A1 _ _ _ Eus1 Eb) as (ub & Eub & Nub).
    unfold LazyEngineFrag.cofix_comps_of in Nuty, Nub. rewrite Uty in Nuty. rewrite Ub in Nub.
    injection Nuty as <-. injection Nub as <-. cbn beta in Euty, Eub.
    pose proof (Forall2_nth' _ _ _ _ _ _ HA1 Ety Cty) as Hdty. cbn beta in Hdty.
    destruct (HLcomp k dr Edr) as [HLty _]. destruct (HLcompt k dt Edt) as [HLty' HLb'].
    destruct (inversion_tCoFix hh) as (decl & _ & _ & _ & htys & _ & _).
    destruct (inversion_tCoFix hh') as (decl' & _ & _ & _ & htys' & _ & _).
    destruct (inversion_tCoFix hhΓ) as (declΓ & _ & _ & _ & _ & hbodsΓ & _).
    pose proof (unlift_TypUniv (All_nth_error _ _ _ _ _ htys Edr)) as hty. cbn in hty.
    pose proof (unlift_TypUniv (All_nth_error _ _ _ _ _ htys' Edt)) as hty'. cbn in hty'.
    split; [cbn in Ename; rewrite <- Ena; congruence|]. split; [cbn in Erarg; rewrite <- Era; congruence|]. split.
    + (* the type *)
      apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ (dtype dr) (dtype dt)).
      split; [exact (proj1 (Forall_forall _ _) Hw1 _ (nth_error_In _ _ Ety))|]. split; [split; [exact Hdty|exact HLty]|].
      split; [eexists; exact hty|]. split; [exact rty|].
      exists (ts 0 (trans (dtype dt))). split; [exact Euty|]. exact (img_canon' hty' HLty').
    + (* the body: the held term's own body *)
      assert (Ek' : #|LazyFront.cofix_meta mr0| = #|fix_context mt|) by (rewrite fix_context_length; lia).
      assert (Ek'' : #|mt0| = #|fix_context mt|) by (rewrite fix_context_length; exact Elt).
      unfold cofix_body. rewrite Eub, Ek'.
      rewrite Ek'' in Eub |- *. rewrite drop_hole_lams.
      pose proof (proj2 (VGIdem.trbw_ok _ _ _ _ _ b0 (proj1 (Forall_forall _ _) Hw1 _ (nth_error_In _ _ Eb)) _ Eub)) as Hfxb.
      apply ifix_ok_hole_lams in Hfxb.
      destruct (All_nth_error _ _ _ _ _ hbodsΓ Edt) as [hb _].
      pose proof (typing_wf_local hb) as wΔ.
      assert (Ecode : ILDecode.dsubst [] #|fix_context mt| (ts (#|fix_context mt| + 0) (trans (dbody dt))) =
                      ts #|fix_context mt| (trans (dbody dt))).
      { unfold ILDecode.dsubst. rewrite IL.isubst_nil, LazyReflect.strip_tr, Nat.add_0_r. reflexivity. }
      apply (VGClosHolds.CL_vclos HS P Γ (fix_context mt) (Γ ,,, fix_context mt) (dbody dt) (dbody dt)
        (ts (#|fix_context mt| + 0) (trans (dbody dt))) [] [] []).
      * split; [exact Hc|]. split; [exact (fix_context_assumptions mt)|]. split; [exact wΔ|].
        split; [exact (cumul_ctx_pb_refl wΔ)|]. split; [eexists; exact hb|]. split; [exact (rs_refl _)|].
        rewrite fix_context_length. exact HLb'.
      * rewrite fix_context_length. intros E0. apply length_zero_iff_nil in E0. subst mt. destruct k; discriminate Edt.
      * constructor.
      * exact (LazyReflect.iclosed_tr _ _ _ _ _).
      * exact Hfxb.
      * constructor.
      * exact Ecode.
      * reflexivity.
      * exact Ecode.
      * rewrite fix_context_length. exact HLb'.
  - exact hhΓ.
  - (* the head value *)
    apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ (tCoFix mr j) (tCoFix mt j)).
    split; [constructor; [exact Hwa|exact Hw1]|]. split.
    { split; [|exact HLh]. change (cnn (tCoFix mr j)) with (cnn (mkApps (tCoFix mr j) [])). rewrite cnn_cofix_spine.
      cbn [map]. rewrite app_nil_r, Eg. constructor; [constructor|]. apply ILLazyDecode.tdecs_Forall2. exact HA1. }
    split; [eexists; exact hh|]. split; [exact rh|].
    exists (IL.mkIApps (IL.Iatom g) (LazyEngineFrag.cofix_comps_of declarations tb lvl 0 mt0)).
    split; [rewrite LazyReadbackFacts.trbw_accu; cbn [LazyReadback.trbw_atom]; rewrite Eus1; reflexivity|].
    injection Eg' as Eg'. rewrite Eg'.
    pose proof (cnn_cofix_spine mt j []) as E1. cbn [map mkApps] in E1. rewrite app_nil_r in E1.
    rewrite <- (img_canon' hh' HLht), E1. reflexivity.
  - (* the spine *)
    apply (frame_app P Γ Γr Hc Hcr wΓ wΓr hconv A2 spr l' (tCoFix mt j) [] _ Hw2).
    + rewrite map_map in HA2. apply ILLazyDecode.tdecs_Forall2. exact HA2.
    + exact HLa.
    + exact (spine_args_typed Γr hr eq_refl).
    + exact rl.
    + exists (map (fun a => cnn a.(aa_arg)) l'). split; [exact Eus2|].
      apply (args_img HS P Γ Γr Hc wΓ); [exact (spine_args_typed Γr ht eq_refl)|exact HLat].
    + apply vfr_nil.
Qed.

Theorem rigid_dispatch v r t B :
  typing Σ Γr r B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans r)) -> twf v ->
  ILLazyInv.is_thunk v = false -> ILLazyDecode.tdec v (cnn r) ->
  LazyReadback.trbw v = Some (cnn t) -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans t)) ->
  reds_a Σk Γk r t -> holds v t -> rshape (trans t) ->
  ∥ vview_of Σ declarations P Γ t (fst (vview P v)) (snd (vview P v)) (vhead_val P v) ∥.
Proof.
  intros hr HL Hw Hnt Hd Ecs HLt rs Hh RS. pose proof HS as (wfΣ' & hInj & translated).
  pose proof (reds_typing' hr rs) as ht.
  pose proof (context_conversion_typing (wfΣ := wfΣ') hconv wΓ ht) as htΓ.
  assert (Ebad : forall U, LazyReadback.trbw v = Some U -> img U = trans t)
    by (intros U EU; rewrite Ecs in EU; apply some_eq in EU; subst U; exact (img_canon' ht HLt)).
  destruct v as [c rho|f args skip|mfix rho i|o th|c np bt prho fs|na vA vB|a args|].
  - (* closure *)
    inversion Hw as [? ? _ _ _ Hl| | | | | |]; subst.
    destruct c as [| | |na A b| | | | | | | |]; try discriminate Hl.
    unfold vview. cbn [vspine vhead_val fst snd]. exact (rigid_clos na A b rho r t B hr HL Hw Hd Ecs HLt rs Hh).
  - (* partial application *)
    inversion Hw as [|? ? ? Hf Hargs Hpap| | | | |]; subst.
    pose proof Ecs as E0. rewrite LazyReadbackFacts.trbw_pap in E0.
    destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate].
    destruct f as [t0 rho| |mfix rho i| | | | |]; cbn in Hpap; try contradiction.
    + destruct Hpap as (-> & _ & Har).
      destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate].
      destruct (LazyReadbackFacts.drop_lams_lam #|args| t0 Har) as (na & A & b & Ed).
      unfold vview. cbn [vspine vhead_val]. rewrite Ed. cbn [fst snd].
      eapply (rigid_lam_rb _ t _ Hh htΓ Ecs HLt na _ _).
      rewrite LazyReadbackFacts.trbw_pap, Exs, Ees. destruct (Nat.ltb_spec #|args| (tnest_arity t0)); [|lia].
      rewrite Ed, ILStepCalc.dsubst_lam. reflexivity.
    + destruct Hpap as (df & Edf & Hsk). destruct skip.
      * destruct Hsk as (_ & _ & _ & (a & Ea & _) & Har).
        destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate].
        assert (Hlt : IL.fd_rarg df < #|args|) by (apply nth_error_Some_length in Ea; exact Ea).
        destruct (LazyReadbackFacts.drop_lams_lam #|args| _ Har) as (na & A & b & Ed).
        unfold vview. cbn [vspine vhead_val]. rewrite Edf, Ed. cbn [fst snd].
        eapply (rigid_lam_rb _ t _ Hh htΓ Ecs HLt na _ _).
        rewrite LazyReadbackFacts.trbw_pap, Exs, Ees, Edf.
        destruct (Nat.ltb_spec (IL.fd_rarg df) #|args|); [|lia]. destruct (Nat.ltb_spec #|args| (tnest_arity (IL.fd_body df))); [|lia].
        cbn [andb]. rewrite Ed, ILStepCalc.dsubst_lam. reflexivity.
      * exfalso. rewrite LazyReadbackFacts.trbw_fix in E0.
        destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate]. cbn -[canon ILDecode.dsubst] in E0.
        pose proof (Ebad _ Ecs) as E1. rewrite <- (some_eq _ _ E0) in E1.
        rewrite img_nonatom, ILStepCalc.dsubst_fix in E1 by first [intros ? ? ?; discriminate|reflexivity].
        rewrite <- E1 in RS. exact (rshape_head _ _ RS eq_refl).
  - (* fixpoint *)
    exfalso. pose proof Ecs as E0. rewrite LazyReadbackFacts.trbw_fix in E0.
    destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate].
    pose proof (Ebad _ Ecs) as E1. rewrite <- (some_eq _ _ E0), ILStepCalc.dsubst_fix in E1.
    rewrite <- E1 in RS. exact (rshape_head _ [] RS eq_refl).
  - discriminate Hnt.
  - (* block *)
    inversion Hw as [| | | | ? ? ? ? ? Hprho Hfs _ Hcl Hfx _ _| |]; subst.
    assert (Hd2 : exists es ts0, ILLazyDecode.tdecs prho es /\ ILLazyDecode.tdecs fs ts0 /\
      IL.mkIApps (IL.Ictor c) (map (ILDecode.dsubst es 0) (tblock_pars np bt) ++ ts0) = cnn r).
    { inversion Hd as [| | | | |? ? ? ? ? es ts0 Hes _ Hts E1 E2| |]; subst. exists es, ts0. auto. }
    clear Hd. destruct Hd2 as (es & ts0 & Hes & Hts & Er).
    pose proof Ecs as E0. rewrite LazyReadbackFacts.trbw_blk in E0.
    destruct (LazyReadback.trbws prho) as [es'|] eqn:Ees'; [|discriminate].
    destruct (LazyReadback.trbws fs) as [fs'|] eqn:Efs'; [|discriminate]. apply some_eq in E0.
    pose proof (rigid_ctor c (map (fun p => vsusp P p prho) (tblock_pars np bt) ++ fs) _ _ r t B
      (Tblock c np bt prho fs) hr HL
      (proj2 (List.Forall_app _ _ _) (conj (twf_susp prho Hprho _ Hcl Hfx) Hfs))
      (ILLazyDecode.tdecs_app _ _ _ _ (tdecs_susp es prho Hes _ Hcl) Hts) Er
      (LazyReadbackFacts.trbws_app _ _ _ _ (trbws_susp prho es' Ees' _) Efs') E0 HLt rs) as R.
    unfold vview. cbn [vspine vhead_val]. destruct (LazyFront.tb_ctor_of T c) as [[i k] u] eqn:Ec. exact R.
  - (* product *)
    unfold vview. cbn [vspine vhead_val fst snd]. exact (rigid_prod na vA vB r t B hr HL Hw Hd Ecs HLt rs Hh).
  - (* accumulator *)
    inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
    pose proof Ecs as E0. rewrite LazyReadbackFacts.trbw_accu in E0.
    destruct a as [g|c|w|na d A b rho0|r0 fp|p w|ci pars pr w brs rho0|w].
    + (* an atom *)
      cbn [LazyReadback.trbw_atom] in E0.
      destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate]. apply some_eq in E0.
      assert (Hbad : forall a, LazyFront.tb_atom_of tb g = a ->
        match a with LazyFront.AHyp _ | LazyFront.AConst _ _ | LazyFront.AHole => True | _ => False end -> False).
      { intros a' Ea' Hk.
        assert (Hnc : forall meta j, LazyFront.tb_atom_of tb g <> LazyFront.ACofix meta j)
          by (rewrite Ea'; destruct a'; try destruct Hk; discriminate).
        pose proof (Ebad _ Ecs) as E1. rewrite <- E0, (VGFrozen.img_atom_spine tb _ _ Hnc) in E1.
        rewrite <- E1, Ea' in RS. destruct a'; try destruct Hk; exact (rshape_head _ _ RS eq_refl). }
      pose proof (Hbad _ eq_refl) as Hb'. clear Hbad.
      destruct (LazyFront.tb_atom_of tb g) as [j|s|cn u|i u|meta j|] eqn:Hg.
      * exfalso. exact (Hb' I).
      * exact (rigid_sort g args r t B s hr Hw Ecs HLt rs Hh RS Hg).
      * exfalso. exact (Hb' I).
      * exact (rigid_ind g args r t B i u hr HL Hw Hd Ecs HLt rs Hg).
      * exact (rigid_cofix g args r t B meta j hr HL Hw Hd Ecs HLt rs Hg).
      * exfalso. exact (Hb' I).
    + (* a constructor *)
      cbn [LazyReadback.trbw_atom] in E0.
      destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate]. apply some_eq in E0.
      assert (Hd2 : exists tas, ILLazyDecode.tdecs args tas /\ IL.mkIApps (IL.Ictor c) tas = cnn r).
      { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda; subst. exists tas. auto. }
      destruct Hd2 as (tas & Hds & Er).
      pose proof (rigid_ctor c args tas us r t B (vhead_val P (Taccu (TActor c) args)) hr HL Hargs Hds Er Eus E0 HLt rs) as R.
      unfold vview. cbn [vspine]. destruct (LazyFront.tb_ctor_of T c) as [[i k] u] eqn:Ec. exact R.
    + exfalso. inversion Ha as [|? |? ? Eb _| | | | |]; subst. rewrite (proj1 F_on) in Eb. discriminate.
    + exfalso. inversion Ha as [| | |? ? ? ? ? Ez _ _ _| | | |]; subst. rewrite (proj2 F_on) in Ez. discriminate.
    + (* a blocked fixpoint *)
      exfalso. inversion Ha as [| | | |? mfix rho i pre df _ _ _ _ _ _| | |]; subst.
      rewrite LazyReadbackFacts.trbw_afix, LazyReadbackFacts.trbw_fix in E0.
      destruct (LazyReadback.trbw r0) as [tr|]; [|discriminate].
      destruct (LazyReadback.trbws rho) as [es|]; [|discriminate].
      destruct (LazyReadback.trbws pre) as [xs|]; [|discriminate].
      destruct (LazyReadback.trbws args) as [us|]; [|discriminate]. cbn -[canon ILDecode.dsubst] in E0. apply some_eq in E0.
      pose proof (Ebad _ Ecs) as E1. rewrite <- E0 in E1.
      assert (Eh : forall F, IL.mkIApps (IL.Iapp (IL.mkIApps F xs) tr) us = IL.mkIApps F (xs ++ tr :: us))
        by (intros F; rewrite IL.mkIApps_app; reflexivity).
      rewrite Eh, img_nonatom, ILStepCalc.dsubst_fix in E1 by first [intros ? ? ?; discriminate|reflexivity].
      rewrite <- E1 in RS. exact (rshape_head _ _ RS eq_refl).
    + (* a blocked projection *)
      exfalso. cbn [LazyReadback.trbw_atom] in E0.
      destruct (LazyReadback.trbw w) as [tw|]; [|discriminate].
      destruct (LazyReadback.trbws args) as [us|]; [|discriminate]. cbn -[canon ILDecode.dsubst] in E0. apply some_eq in E0.
      pose proof (Ebad _ Ecs) as E1. rewrite <- E0, img_nonatom in E1 by first [intros ? ? ?; discriminate|reflexivity].
      rewrite <- E1 in RS. exact (rshape_head _ _ RS eq_refl).
    + (* a blocked match *)
      exfalso. rewrite LazyReadbackFacts.trbw_aswitch in E0.
      destruct (LazyReadback.trbw w) as [tw|]; [|discriminate].
      destruct (LazyReadback.trbws rho0) as [es|]; [|discriminate].
      destruct (LazyReadback.trbws args) as [us|]; [|discriminate]. cbn -[canon ILDecode.dsubst] in E0. apply some_eq in E0.
      pose proof (Ebad _ Ecs) as E1. rewrite <- E0, img_nonatom in E1 by first [intros ? ? ?; discriminate|reflexivity].
      unfold ILDecode.switch_term in E1.
      destruct (img_case ci (map (ILDecode.dsubst es 0) pars) (ILDecode.dsubst es #|IL.ci_pnames ci| pr) tw
        (ILDecode.dbrs es brs)) as (? & ? & ? & ? & Ec). rewrite Ec in E1.
      rewrite <- E1 in RS. exact (rshape_head _ _ RS eq_refl).
    + (* a product applied *)
      inversion Ha as [| | | | | | |na vA vB Hwp]; subst.
      cbn [LazyReadback.trbw_atom] in E0.
      destruct (LazyReadback.trbw (Tprod na vA vB)) as [U|] eqn:EU; [|discriminate].
      destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate]. apply some_eq in E0.
      destruct us as [|u1 us].
      * destruct args as [|a args]; [|rewrite LazyReadbackFacts.trbws_cons in Eus;
          destruct (LazyReadback.trbw a); [destruct (LazyReadback.trbws args)|]; discriminate Eus].
        cbn -[canon ILDecode.dsubst] in E0. subst U.
        assert (Hd2 : ILLazyDecode.tdec (Tprod na vA vB) (cnn r)).
        { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda as [| | | | | | |? ? Hdv E3 E4]; subst. inversion Hds; subst. exact Hdv. }
        assert (Hh' : holds (Tprod na vA vB) t).
        { apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ r t).
          split; [exact Hwp|]. split; [split; [exact Hd2|exact HL]|]. split; [eexists; exact hr|].
          split; [exact rs|]. exists (cnn t). split; [exact EU|exact (img_canon' ht HLt)]. }
        unfold vview. cbn [vspine vhead_val cons_app].
        exact (rigid_prod na vA vB r t B hr HL Hwp Hd2 EU HLt rs Hh').
      * exfalso. pose proof EU as EU'. rewrite LazyReadbackFacts.trbw_prod in EU'.
        destruct (LazyReadback.trbw vA) as [tA|]; [|discriminate].
        destruct (LazyReadback.trbw vB) as [[| | |? ? B'| | | | | | | |]|]; try discriminate.
        cbn in EU'. apply some_eq in EU'. subst U.
        pose proof (Ebad _ Ecs) as E1. rewrite <- E0, img_nonatom in E1 by first [intros ? ? ?; discriminate|reflexivity].
        rewrite <- E1 in RS. discriminate (rshape_head _ _ RS eq_refl).
  - exfalso. exact (ILLazyInv.twf_not_bot _ _ _ _ _ Hw).
Qed.

End Rigid.

Lemma rshape_spine h l : match h with Ast.tInd _ _ | Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => True | _ => False end ->
  rshape (Ast.mkApps h l).
Proof. intros H. destruct l; destruct h; try destruct H; cbn; exact I. Qed.

Section Top2.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).

(** [view_holds] (the spec's clause over the mirror inductives), for
    every δ: a neutral or (δ off) δ-flexible held term has a frozen
    witness at [renv] ([view_holds_split]); a rigid one is dispatched by
    shape ([rigid_dispatch]). *)
Theorem view_holds_c n P Γ v t h K :
  vholds Σ declarations P Γ v t -> VGWhnf.vwhnfc n P v = Some v -> vview P v = (h, K) ->
  ∥ vview_of Σ declarations P Γ t h K (VGSteps.vhead_val P v) ∥ /\
  VGWhnf.vwhnfc n P (VGSteps.vhead_val P v) = Some (VGSteps.vhead_val P v).
Proof.
  intros Hh E Hv. split; [|exact (VGHeadFixed.vhead_fixed_c HS n P Γ t v Hh E)].
  destruct (view_holds_split HS n P Γ v t h K Hh E Hv) as [R|[_ (u0 & Hshape & Hh0)]]; [exact R|].
  pose proof HS as (wfΣ' & hInj & translated).
  pose proof (VGView.whnf_fixed_not_thunk (VGWhnf.vwhnfc_fixed HS n P Γ t v Hh E)) as Hnt.
  pose proof Hh as Hh'. destruct Hh' as (Hc & Hw & [Hrep] & Hdec).
  destruct Hrep as (Γr & (Hcr & wΓ & wΓr & hconv) & (r & B & [Hd HL] & hr & rs)).
  pose proof Hc as (Ed & _). rewrite Ed in Hd, HL.
  destruct (held_canon HS Hh) as [(w & Bw & hw & HLw & Ex & Et)]. rewrite Et in Ex, HLw.
  assert (RS : rshape (trans t)).
  { destruct Hh0 as (_ & _ & _ & Hdec0). rewrite Hdec in Hdec0. apply some_eq in Hdec0. rewrite Hdec0.
    destruct Hshape as [(s & ->)|[(na & sA & sB & A & B' & ->)|[(na & sA & sB & A & B' & b & ->)|[(i & u & args & ->)|
      [(i & k & u & args & ->)|(m & i & args & ->)]]]]]; cbn [trans]; try exact I.
    - apply rshape_spine. exact I.
    - apply rshape_spine. exact I.
    - rewrite trans_mkApps. apply rshape_spine. exact I. }
  pose proof (rigid_dispatch HS P Γ Γr Hc Hcr wΓ wΓr hconv v r t B hr HL Hw Hnt Hd Ex HLw rs Hh RS) as R.
  rewrite Hv in R. exact R.
Qed.

End Top2.
