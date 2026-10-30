(* Distributed under the terms of the MIT license. *)
(** * VGViewHolds.v — flag-generic twin of ValueViewHolds.v: [view_holds] for the instance (W3b-3, HOLDS-PLAN §5)

    The view of a held weak-head value [v] is a view of its held term [t].  The held
    invariant pins [t] to the readback [rb h] of a closure-typing derivation
    [h : vty Γ v r B] (amendment A1).  [vspine] descends the value; the derivation
    descends with it ([vty_nc] strips the casts, keeping the readback), and every child
    value is held at its own readback ([VGInstance.holds_of_vty_rb]).

    Flag-generic: values are [twf_nb] at the machine flags [vF P] ([vtwf P]).

    - §1: the spec's view inductives over the instance's [holds].
    - §2: helpers (also used by [ValueTreeGoodViewExact]).
    - §3: the spine, case by case on the value ([VH], [vh_all]).
    - §4: the top level. *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICClosedTyp PCUICAlphaAdmissible.
From MetaRocq.Lazy Require Import LazyGuard.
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
From MetaRocq.Lazy Require ValueTyped ValueTypedReadback ValueTypedView ValueTypedSubst ValueTypedPlug ValueTypedRowsEval ValueTypedRowsCase ValueTypedRowsIota ValueWhnf VGWhnf VGFrozen Red1aCtx Normalization TemplateRed OriginSyntactic VGClosHolds VGHeadFixed
  VGIdem.
From MetaRocq.PCUIC Require PCUICWeakeningTyp PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAnnotatedSpine PCUICEquality.
From MetaRocq.PCUIC Require PCUICClosed PCUICClosedTyp PCUICCases PCUICWeakeningEnvTyp.
Import (notations) PCUICLiftSubst.
Local Notation fix_context_gen := PCUICLiftSubst.fix_context_gen.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound PCUICNormalCertificate PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require TemplateCaseCompleteness TemplateConversionFoundations.
From MetaRocq.LazyLegacy Require TemplateCaseCompletenessFuel TemplateConversionFoundationsFuel.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import PCUICAnnotatedTypingBoundary.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ILLazyMachine.

(** ** 1. The view inductives over the instance's [holds] *)

Section Mirror.
(* The generated recursors take minutes (and are not needed: the
   view facts are only built). *)
Local Unset Elimination Schemes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext) (declarations : Ast.Env.global_declarations).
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

(** ** 2b. PCUIC facts *)

Section Aux.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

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

(** ** 2. Helpers *)

Section Helpers.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (P : vprog) (Γ : context).
Hypotheses (Hc : vctx_ok declarations P Γ) (wΓ : wf_local Σ Γ).
Local Abbreviation tb := (vtbd P #|Γ|).
Local Abbreviation T := (LazyFront.lp_tb (vp_P P)).
Local Abbreviation L := (vL P #|Γ|).
Local Abbreviation img := (LazyReadback.il_to_tterm (vtbd P #|Γ|) 0).
Local Abbreviation ts := (LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy).
Local Abbreviation cnn x := (canon (decls := declarations) (vtbd P #|Γ|) (trans x)).
Local Abbreviation twf := (ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
Local Abbreviation holds := (vholds Σ declarations P Γ).


Lemma leaves_mkApps_of {h l} : Forall L (LazyFront.leaves_at lvl declarations 0 (trans h)) ->
  Forall (fun a => Forall L (LazyFront.leaves_at lvl declarations 0 (trans a.(aa_arg)))) l ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans (mkApps h l))).
Proof.
  intros Hh Hl. rewrite trans_mkApps, LazyReflect.lv_mkApps.
  apply Forall_forall. intros x Hx. apply in_app_iff in Hx as [Hx|Hx]; [exact (proj1 (Forall_forall _ _) Hh x Hx)|].
  apply in_concat in Hx as (ls & Hls & Hx). rewrite map_map in Hls.
  apply in_map_iff in Hls as (a & <- & Ha). exact (proj1 (Forall_forall _ _) (proj1 (Forall_forall _ _) Hl a Ha) x Hx).
Qed.

Lemma FO_Γ : LazyFrontOk.front_ok declarations (trans_local Γ) lvl tb (LazyFront.lp_rd (vp_P P))
  (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_body (vp_P P)) L.
Proof. exact (proj1 (VGOps.inst_at HS P Γ Hc wΓ)). Qed.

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

(** W3b-3: the head of a loaded (non-hypothesis) atom ([ValueViewHolds.atom_loaded_view]'s twin). *)
Lemma atom_loaded_view a args acc : L (LazyFront.Latom a) -> (forall j, a <> LazyFront.AHyp j) ->
  vspine P (Taccu (TAid (LazyFront.tb_atom tb a)) args) acc =
    (match a with LazyFront.AHyp _ => HLevel 0 | LazyFront.ASort s => HSort s | LazyFront.AConst c u => HConst c u
     | LazyFront.AInd i u => HInd i u end, cons_app args acc).
Proof.
  intros HLa Hn. destruct (VGView.atom_loaded P Γ FO_Γ Hng (vctx_len Hc) _ HLa Hn) as (Ea & Hg & Hi).
  cbn [vspine]. unfold atom_view. rewrite Ea.
  rewrite GIdx.gidx_leb_spec, vngi_nat. destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P P)) (GIdx.gidx_to_nat (LazyFront.tb_atom T a))); [lia|].
  rewrite Hi. destruct a; [exfalso; exact (Hn _ eq_refl)|reflexivity..].
Qed.

(** The head of an atom code ([ValueViewHolds.id_atom]'s twin). *)
Lemma id_atom g t0 A args acc : ValueTyped.is_atom_term t0 = true ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ 0 (IL.Iatom g) t0 -> Σ ;;; Γ |- t0 : A ->
  ∑ hd, vhead_of Σ declarations P Γ t0 hd × (vspine P (Taccu (TAid g) args) acc = (hd, cons_app args acc)).
Proof.
  intros Ha [e [hl _]] ht. pose proof Hc as (Ed & _). unfold ValueTyped.tsd in e. rewrite Ed in e, hl.
  destruct t0; try discriminate Ha; cbn [IL.strip trans] in e, hl.
  - cbn in e. injection e as ->. rewrite LazyReflect.lv_rel in hl. cbn in hl. rewrite Nat.sub_0_r in hl.
    pose proof (Forall_inv hl) as HLj.
    assert (Hj : n < #|Γ|).
    { pose proof (LazyEngineTyped.typed_rel (fst HS) Γ (tRel n) A ht n [] (LazyEngineFrag.tp_refl _)) as H.
      unfold trans_local in H. rewrite length_map in H. exact H. }
    destruct (atom_hyp_view n args acc HLj Hj) as [Ev _]. rewrite !Nat.sub_0_r.
    exists (HLevel (#|Γ| - 1 - n)). split; [|exact Ev].
    replace (tRel n) with (tRel (#|Γ| - 1 - (#|Γ| - 1 - n))) at 1 by (f_equal; lia). apply vho_level. lia.
  - cbn in e. injection e as ->. rewrite LazyReflect.lv_sort in hl.
    eexists; split; [apply vho_sort|exact (atom_loaded_view _ args acc (Forall_inv hl) ltac:(discriminate))].
  - cbn in e. injection e as ->. rewrite LazyReflect.lv_const in hl.
    eexists; split; [apply vho_const|exact (atom_loaded_view _ args acc (Forall_inv hl) ltac:(discriminate))].
Qed.

Lemma ind_atom g ind u args acc :
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ 0 (IL.Iatom g) (tInd ind u []) ->
  vspine P (Taccu (TAid g) args) acc = (HInd ind u, cons_app args acc).
Proof.
  intros [e [hl _]]. pose proof Hc as (Ed & _). unfold ValueTyped.tsd in e. rewrite Ed in e, hl.
  cbn [IL.strip trans map Ast.mkApps] in e, hl. cbn in e. injection e as ->. rewrite LazyReflect.lv_ind in hl.
  exact (atom_loaded_view _ args acc (Forall_inv hl) ltac:(discriminate)).
Qed.


Lemma ts_fix_eq m i : cnn (tFix m i) = IL.Ifix (map (fun df => (TemplateBasicAst.dname df, ts 0 (TemplateBasicAst.dtype df),
      TemplateBasicAst.rarg df, ts (#|map OriginSyntactic.tred_erased_def m| + 0) (TemplateBasicAst.dbody df)))
      (map OriginSyntactic.tred_erased_def m)) i.
Proof. change (cnn (tFix m i)) with (ts 0 (trans (tFix m i))). rewrite OriginSyntactic.tred_trans_fix. apply LazyReflect.tr_fix. Qed.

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


Lemma ind_of_trans {Γ0 x A0 i u targs} : typing Σ Γ0 x A0 -> trans x = Ast.mkApps (Ast.tInd i u) targs ->
  ∑ l, (x = tInd i u l) × (map trans l = targs).
Proof.
  pose proof HS as (wfΣ' & hInj & translated). intros hx E.
  destruct (Normalization.trans_spine_view (t := x) (f := Ast.tInd i u) (args := targs) eq_refl E) as (h & sp & -> & nh & [[[Eh Es]|(i' & u' & l & -> & Ef)]|(? & ? & ? & ? & _ & Ef)]).
  - apply Normalization.tred_ind_inv in Eh as ->.
    rewrite (Normalization.saturated_spine wfΣ' hInj hx (inl (i; (u; ([]; eq_refl))))) in E, Es |- *.
    exists []. cbn in Es |- *. split; [reflexivity|exact Es].
  - injection Ef as <- <-.
    rewrite (Normalization.saturated_spine wfΣ' hInj hx (inl (i; (u; (l; eq_refl))))) in E |- *.
    exists l. split; [reflexivity|]. cbn [mkApps trans] in E. apply (tmkApps_inj _ _ _ _ E eq_refl eq_refl).
  - discriminate Ef.
Qed.

Lemma ctor_of_trans {Γ0 x A0 i k u targs} : typing Σ Γ0 x A0 -> trans x = Ast.mkApps (Ast.tConstruct i k u) targs ->
  ∑ l, (x = tConstruct i k u l) × (map trans l = targs).
Proof.
  pose proof HS as (wfΣ' & hInj & translated). intros hx E.
  destruct (Normalization.trans_spine_view (t := x) (f := Ast.tConstruct i k u) (args := targs) eq_refl E) as (h & sp & -> & nh & [[[Eh Es]|(? & ? & ? & _ & Ef)]|(i' & k' & u' & l & -> & Ef)]).
  - apply Normalization.tred_construct_inv in Eh as ->.
    rewrite (Normalization.saturated_spine wfΣ' hInj hx (inr (i; (k; (u; ([]; eq_refl)))))) in E, Es |- *.
    exists []. cbn in Es |- *. split; [reflexivity|exact Es].
  - discriminate Ef.
  - injection Ef as <- <- <-.
    rewrite (Normalization.saturated_spine wfΣ' hInj hx (inr (i; (k; (u; (l; eq_refl)))))) in E |- *.
    exists l. split; [reflexivity|]. cbn [mkApps trans] in E. apply (tmkApps_inj _ _ _ _ E eq_refl eq_refl).
Qed.

Lemma Forall_concat_map_elim {X Y} (f : X -> list Y) (Q : Y -> Prop) l :
  Forall Q (concat (map f l)) -> Forall (fun a => Forall Q (f a)) l.
Proof.
  intros H. apply Forall_forall. intros a Ha. apply Forall_forall. intros y Hy. apply (proj1 (Forall_forall _ _) H).
  apply in_concat. exists (f a). split; [apply in_map; exact Ha|exact Hy].
Qed.

(** A list of children (arguments of a saturated node). *)

(** The decoded components of a fixpoint code against its canonical image. *)
Lemma fix_canon_dec es mfix m i : ILDecode.dsubst es 0 (IL.Ifix mfix i) = cnn (tFix m i) ->
  ILStepCalc.fix_dec es mfix = LazyReflect.fixmap declarations (vtbd P #|Γ|) lvl 0 (map OriginSyntactic.tred_erased_def m).
Proof.
  intros E. change (cnn (tFix m i)) with (ts 0 (trans (tFix m i))) in E.
  rewrite ILStepCalc.dsubst_fix, OriginSyntactic.tred_trans_fix, LazyReflect.tr_fix in E. injection E as E. exact E.
Qed.

(** A fixpoint's types lie in the fragment when the fixpoint does. *)
Lemma rfrag_fix_types mfix0 i : LazyReflect.rfrag declarations (Ast.tFix mfix0 i) = true ->
  forallb (fun df => LazyReflect.rfrag declarations df.(TemplateBasicAst.dtype)) mfix0 = true.
Proof.
  intros Hrf. unfold LazyReflect.rfrag in Hrf. cbn [LazyAstLemmas.htest] in Hrf. LazyAstLemmas.bsplit. LazyAstLemmas.fall.
  apply LazyAstLemmas.forallb_Forall_iff.
  match goal with H : Forall _ mfix0 |- _ => eapply Forall_impl; [exact H|] end.
  intros y Hy. cbn beta in Hy. apply andb_prop in Hy as [Hy _]. exact Hy.
Qed.

End Helpers.

(** ** 3. The spine *)

Section Core.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (P : vprog) (Γ : context).
Hypotheses (Hc : vctx_ok declarations P Γ) (wΓ : wf_local Σ Γ).
Local Abbreviation T := (LazyFront.lp_tb (vp_P P)).
Local Abbreviation tb := (vtbd P #|Γ|).
Local Abbreviation L := (vL P #|Γ|).
Local Abbreviation holds := (vholds Σ declarations P Γ).
Local Abbreviation vty := (ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ).
Local Abbreviation rb := ValueTypedReadback.rb.

(** The frames below a spine node never start with an application: the node's own
    arguments are its first frame ([cons_app]).  So the leading application run of a
    fixpoint head is its own arguments ([vframes_lead_args], [vfix_lead_ok]). *)
Definition lead_free (K : list (vframe tvalue)) : Prop :=
  match K with FApp _ :: _ => False | _ => True end.

Definition VH (w : tvalue) : Type := forall r B (h : vty w r B) acc t,
  vtwf P w -> ILLazyInv.is_thunk w = false ->
  vframes_of Σ declarations P Γ (rb h) acc t -> lead_free acc ->
  ∥ vview_of Σ declarations P Γ t (fst (vspine P w acc)) (snd (vspine P w acc)) (vhead_val P w) ∥.

Lemma wfΣc : wf Σ. Proof. exact (fst HS). Qed.

Lemma FOc : LazyFrontOk.front_ok declarations (trans_local Γ) lvl tb (LazyFront.lp_rd (vp_P P))
  (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_body (vp_P P)) L.
Proof. exact (proj1 (VGOps.inst_at HS P Γ Hc wΓ)). Qed.

Lemma F_beta : ILRed.f_beta (vF P) = true.
Proof. pose proof Hc as (_ & Er & _). exact (f_vbeta P Er). Qed.

Lemma F_zeta : ILRed.f_zeta (vF P) = true.
Proof. pose proof Hc as (_ & Er & _). exact (f_vzeta P Er). Qed.

Lemma F_fix : ILRed.f_fix (vF P) = true.
Proof. pose proof Hc as (_ & Er & _). exact (f_vfix P Er). Qed.

(** A child value is held at its derivation's readback. *)
Lemma hold_rb {w r B} (h : vty w r B) : vtwf P w -> holds w (rb h).
Proof. intros Hw. exact (proj1 (holds_of_vty_rb HS P Γ w r B Hc wΓ Hw h)). Qed.

(** A held child's readback is typed at the child's type and converts to its term. *)
Lemma rb_ty {w r B} (h : vty w r B) : vtwf P w -> ∥ typing Σ Γ (rb h) B × cumulSpec0 typing Σ Γ Conv r (rb h) B ∥.
Proof. intros Hw. exact (proj2 (holds_of_vty_rb HS P Γ w r B Hc wΓ Hw h)). Qed.

Lemma hold_spine {vs sp} (hs : ValueTyped.vspine Σ (vp_decls P) (vtbd P) (vL P) Γ vs sp) : Forall (vtwf P) vs ->
  Forall2 holds vs (map aa_arg (ValueTypedReadback.rbsp hs)).
Proof.
  induction hs as [|v vs a sp hv hs IH]; intros Hw; cbn [ValueTypedReadback.rbsp map]; constructor.
  - exact (hold_rb hv (Forall_inv Hw)).
  - exact (IH (Forall_inv_tail Hw)).
Qed.

Lemma hold_args {vs ts} (hs : ValueTyped.vargs Σ (vp_decls P) (vtbd P) (vL P) Γ vs ts) : Forall (vtwf P) vs ->
  Forall2 holds vs (ValueTypedReadback.rbargs hs).
Proof.
  induction hs as [|v vs a ts A hv hs IH]; intros Hw; cbn [ValueTypedReadback.rbargs]; constructor.
  - exact (hold_rb hv (Forall_inv Hw)).
  - exact (IH (Forall_inv_tail Hw)).
Qed.

Lemma frame_app {x vs sp acc t} : Forall2 holds vs (map aa_arg sp) ->
  vframes_of Σ declarations P Γ (mkApps x sp) acc t -> vframes_of Σ declarations P Γ x (cons_app vs acc) t.
Proof.
  intros H D. destruct vs as [|v vs].
  - destruct sp as [|a sp]; [exact D|exfalso; inversion H].
  - eapply vfr_app; [exact H|exact D].
Qed.

(** The constructor a constructor code names. *)
Lemma ctor_code r ind k u : ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ 0 (IL.Ictor r) (tConstruct ind k u []) ->
  LazyFront.tb_ctor_of T r = (ind, k, u).
Proof.
  intros [e [hl _]]. pose proof Hc as (Ed & _). unfold ValueTyped.tsd in e. rewrite Ed in e, hl.
  cbn [IL.strip trans map Ast.mkApps] in e, hl. autorewrite with tr in e.
  injection e as ->. rewrite LazyReadbackTrans.lv_construct in hl.
  pose proof (VGView.L_inv P Γ FOc _ (Forall_inv hl)) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
  exact Hi.
Qed.

Ltac nc h := let t' := fresh "t'" in let A' := fresh "A'" in let h' := fresh "h'" in
  let e1 := fresh "e1" in let e2 := fresh "e2" in let e3 := fresh "e3" in let ncm := fresh "ncm" in
  destruct (ValueTypedView.vty_nc h) as (t' & A' & h' & e1 & e2 & e3 & ncm).

Lemma vh_id g args : VH (Taccu (TAid g) args).
Proof.
  intros r B h acc t Hw _ D _. nc h. rewrite <- e1 in D. clear e1 e2 e3 h.
  assert (Hargs : Forall (vtwf P) args) by (inversion Hw; assumption).
  assert (Hw0 : vtwf P (Taccu (TAid g) [])) by (inversion Hw; constructor; [assumption|constructor]).
  revert D ncm. remember (Taccu (TAid g) args) as w eqn:Ew in *.
  destruct h'; intros D ncm; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  - cbn [rb] in D. revert D. remember (TAid g) as a0 eqn:Ea in *.
    match goal with ha : ValueTyped.vatom _ _ _ _ _ _ _ |- _ => destruct ha end;
      intros D; try discriminate Ea; injection Ea; intros; subst.
    cbn [ValueTypedReadback.rba] in D.
    match goal with hi : ValueTyped.is_atom_term _ = true, hc : ValueTyped.code_at _ _ _ _ _ _ ?t0,
                    ht0 : Σ ;;; Γ |- ?t0 : ?A0, hsp : ValueTyped.vspine _ _ _ _ _ _ _ |- _ =>
      destruct (id_atom HS P Γ Hc wΓ _ _ _ args acc hi hc ht0) as (hd & hv & Ev);
      pose proof (hold_rb (ValueTyped.vty_accu _ _ _ _ _ (TAid _) [] t0 [] A0
        (ValueTyped.va_id _ _ _ _ _ _ _ _ hi hc ht0) (ValueTyped.vsp_nil _ _ _ _ _) ht0) Hw0) as Hh;
      pose proof (frame_app (hold_spine hsp Hargs) D) as D'
    end.
    rewrite Ev. cbn [fst snd vhead_val]. constructor.
    eapply vvo_head; [exact hv|eassumption|exact Hh|exact D'].
  - match goal with hc : ValueTyped.code_at _ _ _ _ _ _ (tInd _ _ []), hts : ValueTyped.vargs _ _ _ _ _ _ _ |- _ =>
      rewrite (ind_atom HS P Γ Hc wΓ _ _ _ args acc hc); pose proof (hold_args hts Hargs) as Hh end.
    cbn [fst snd vhead_val]. constructor.
    match goal with |- context [cons_app ?l ?K] => replace (cons_app l K) with (vapp_frame l K) by (destruct l; reflexivity) end.
    exact (vvo_ind _ _ _ _ _ _ _ _ _ _ _ Hh D).
Qed.
Lemma vh_actor c args : VH (Taccu (TActor c) args).
Proof.
  intros r B h acc t Hw _ D _. nc h. rewrite <- e1 in D. clear e1 e2 e3 h.
  revert D ncm. remember (Taccu (TActor c) args) as w eqn:Ew in *.
  destruct h'; intros D ncm; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  - match goal with ha : ValueTyped.vatom _ _ _ _ _ _ _ |- _ => inversion ha end.
  - match goal with hc : ValueTyped.code_at _ _ _ _ _ _ _ |- _ => pose proof (ctor_code _ _ _ _ hc) as Ec end.
    assert (Hargs : Forall (vtwf P) args) by (inversion Hw; assumption).
    cbn [vspine vhead_val]. rewrite Ec. cbn [fst snd]. constructor.
    match goal with |- context [cons_app ?l ?K] => replace (cons_app l K) with (vapp_frame l K) by (destruct l; reflexivity) end.
    exact (vvo_construct _ _ _ _ _ _ _ _ _ _ _ _ (hold_args _ Hargs) D).
Qed.
Lemma vh_aclos w args : VH (Taccu (TAclos w) args).
Proof.
  intros r B h acc t Hw. exfalso.
  inversion Hw as [| | | | | |? ? Ha _]; subst. inversion Ha as [|? |? ? Eb _| | | | |]; subst.
  rewrite F_beta in Eb. discriminate.
Qed.
Lemma vh_alet na d A b rho args : VH (Taccu (TAlet na d A b rho) args).
Proof.
  intros r B h acc t Hw. exfalso.
  inversion Hw as [| | | | | |? ? Ha _]; subst. inversion Ha as [| | |? ? ? ? ? Ez _ _ _| | | |]; subst.
  rewrite F_zeta in Ez. discriminate.
Qed.
(** No [vatom] rule for an applied product (W-PLAN P5). *)
Lemma vh_aapp w args : VH (Taccu (TAapp w) args).
Proof.
  intros r B h acc t _ _ _ _. nc h. clear e1 e2 e3 h.
  revert ncm. remember (Taccu (TAapp w) args) as w0 eqn:Ew in *.
  destruct h'; intros ncm; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  match goal with ha : ValueTyped.vatom _ _ _ _ _ _ _ |- _ => inversion ha end.
Qed.
(** The projection a projection code names. *)
Lemma proj_code p pr u pars sp :
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ 1 (IL.Iproj p (IL.Irel 0)) (tProj pr u pars sp (tRel 0)) ->
  LazyFront.tb_proj_of T p = pr.
Proof.
  intros [e [hl _]]. pose proof Hc as (Ed & _). unfold ValueTyped.tsd in e. rewrite Ed in e, hl.
  cbn [IL.strip trans] in e, hl. rewrite LazyReflect.tr_proj in e. injection e as Ep.
  rewrite LazyReflect.lv_proj in hl.
  pose proof (VGView.L_inv P Γ FOc _ (Forall_inv hl)) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
  subst p. exact Hi.
Qed.

Lemma vh_proj p w args : VH w -> VH (Taccu (TAproj p w) args).
Proof.
  intros IH r B h acc t Hw _ D _. nc h. rewrite <- e1 in D. clear e1 e2 e3 h.
  revert D ncm. remember (Taccu (TAproj p w) args) as w0 eqn:Ew in *.
  destruct h'; intros D ncm; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  assert (Hargs : Forall (vtwf P) args) by (inversion Hw; assumption).
  assert (Hw' : vtwf P w /\ ILLazyInv.is_thunk w = false).
  { inversion Hw; subst. match goal with H : ILLazyInv.ktwf_atom _ _ _ _ _ (TAproj _ _) |- _ => inversion H; subst; auto end. }
  destruct Hw' as [Hw1 Hw2].
  lazymatch goal with ha : ValueTyped.vatom _ _ _ _ _ (TAproj _ _) _, hsp : ValueTyped.vspine _ _ _ _ _ _ ?spine,
                      ht : _ ;;; _ |- mkApps _ ?spine : _ |- _ =>
    revert D; revert ht; remember (TAproj p w) as a eqn:Ea in *; destruct ha; try discriminate Ea;
    injection Ea as -> ->; intros Ht D
  end.
  lazymatch goal with hv : vty w ?t1 _, hc : ValueTyped.code_at _ _ _ _ _ (IL.Iproj _ _) (tProj ?pr ?u ?pars ?sp _),
                      hsp : ValueTyped.vspine _ _ _ _ _ _ _ |- _ =>
    pose proof (proj_code _ _ _ _ _ hc) as Ep;
    assert (D' : vframes_of Σ declarations P Γ (mkApps (tProj pr u pars sp (rb hv)) (ValueTypedReadback.rbsp hsp)) acc t) by exact D;
    cbn [vspine vhead_val]; rewrite Ep;
    refine (IH _ _ hv (FProj pr :: cons_app args acc) _ Hw1 Hw2 _ I); eapply vfr_proj; exact (frame_app (hold_spine hsp Hargs) D')
  end.
Qed.
(** The domain and body codes of a λ code. *)
Lemma code_lam_dom {d na A b t0} : ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ d (IL.Ilam na A b) t0 ->
  ∑ sA sB A0 B0 b0, (t0 = tLambda na sA sB A0 B0 b0) ×
    ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ d A A0 × ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ (S d) b b0.
Proof.
  intros hc. destruct (ValueTypedRowsEval.code_lam_sub _ _ _ hc) as (sA & sB & A0 & B0 & b0 & -> & hb).
  exists sA, sB, A0, B0, b0. split; [reflexivity|split; [|exact hb]].
  destruct hc as [e [L N]]. split; [|split].
  - cbn [IL.strip] in e. unfold ValueTyped.tsd in e |- *. cbn [trans] in e. autorewrite with tr in e.
    injection e as eA _. exact eA.
  - cbn [trans] in L. autorewrite with lv in L. apply Forall_app in L. exact (proj1 L).
  - IL.nmh_inv N. assumption.
Qed.

(** A λ-closure: the head is its λ, the domain the suspension of the domain code
    ([VGInject.vsusp_vty_rb]), the body [CL_lam] at the closure's readback. *)
Lemma vh_clos c rho : VH (Tclos c rho).
Proof.
  pose proof HS as (wfΣ' & hInj & _).
  intros r B h acc t Hw _ D _. pose proof (hold_rb h Hw) as Hh. destruct (rb_ty h Hw) as [(hrb & _)].
  destruct (ValueTypedReadback.trbw_rb wfΣ' hInj _ _ _ _ _ h (vtwf_twf P _ Hw)) as [(Etr & _ & _ & HLV)].
  nc h. rewrite <- e1 in D, Hh, hrb, Etr, HLV. clear e1 e2 e3 h.
  revert D ncm Hh hrb Etr HLV. remember (Tclos c rho) as w eqn:Ew in *.
  destruct h'; intros D ncm Hh hrb Etr HLV; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  rename v into hs, c1 into hcode, t1 into ht, A into Aty.
  match goal with D : vframes_of _ _ _ _ (rb ?hh) _ _ |- _ =>
    assert (Erb : rb hh = subst0 (ValueTypedReadback.rbs hs) t0) by reflexivity;
    rewrite Erb in D, Hh, hrb, Etr, HLV; clear Erb end.
  inversion Hw as [? ? Hrho Hcl Hfx Hl| | | | | |]; subst.
  destruct c as [| | |na A b| | | | | | | |]; try discriminate Hl.
  destruct (code_lam_dom hcode) as (sA & sB & A0 & B0 & b0 & -> & hcA & hcb).
  cbn [subst] in D, Hh, hrb, Etr, HLV.
  set (s' := ValueTypedReadback.rbs hs) in *.
  destruct (inversion_tLambda ht) as (hA & _ & _). pose proof (hA' := unlift_TypUniv hA). cbn in hA'.
  cbn [IL.iclosed IL.ifix_ok] in Hcl, Hfx. apply andb_prop in Hcl as [HclA _]. apply andb_prop in Hfx as [HfxA _].
  destruct (VGInject.vsusp_vty_rb HS P Γ A rho Δ s A0 _ Hc wΓ Hrho HclA HfxA hs hcA hA') as [(hd & Ed)].
  pose proof (hold_rb hd (VGInject.vsusp_twf HS P Γ A rho Hc Hrho HclA HfxA)) as Hdom. rewrite Ed in Hdom.
  cbn [vspine vhead_val fst snd]. constructor.
  eapply vvo_head; [|exact hrb|exact Hh|exact D].
  apply vho_lambda; [exact Hdom|].
  apply (VGClosHolds.CL_lam HS P Γ _ _ _ _ _ _ _ Hc Hh).
  eexists; split; [exact Etr|split].
  - clearbody s'. pose proof Hc as (Ed' & _). unfold ValueTyped.tsd. rewrite Ed'. cbn [trans]. autorewrite with tr.
    cbn [LazyReadback.drop_lams]. reflexivity.
  - clearbody s'. pose proof Hc as (Ed' & _). rewrite Ed' in HLV. cbn [trans] in HLV. autorewrite with lv in HLV.
    apply Forall_app in HLV. exact (proj2 HLV).
Qed.
(** The code of a λ: its domain's and its body's codes. *)
Lemma tsd_lam_inv2 d t0 na A b : ValueTyped.tsd (vp_decls P) (vtbd P) Γ d t0 = IL.Ilam na A b ->
  ∑ sA sB A0 B0 b0, (t0 = tLambda na sA sB A0 B0 b0) ×
    (A = ValueTyped.tsd (vp_decls P) (vtbd P) Γ d A0) × (b = ValueTyped.tsd (vp_decls P) (vtbd P) Γ (S d) b0).
Proof.
  unfold ValueTyped.tsd. intros e. destruct t0; cbn [trans] in e; autorewrite with tr in e; try discriminate e.
  all: try first [ (destruct (Nat.ltb _ _); discriminate e)
             | (rewrite LazyReflect.tr_mkApps in e; destruct (ValueTypedReadback.mkIApps_case_lam _ _ _ _ _ e) as [e1 e2]; first [discriminate e1|discriminate e2])
             | (destruct (ValueTypedReadback.mkIApps_case_lam _ _ _ _ _ e) as [_ e2]; discriminate e2) ].
  - injection e as -> <- <-. do 5 eexists. split; [reflexivity|split; reflexivity].
  - destruct prim as [tg pm]; destruct pm; cbn in e; autorewrite with tr in e; discriminate e.
Qed.

(** GF-4: the domain of a pap of a λ-nest is the domain code suspended over the extended
    environment, as the kernel's (cClosure.ml:798-815, conversion.ml:537-547): typed by
    [ValueTypedRowsCase.pap_dom_clos]/[_fix] ([vsusp_vty_rb] over the extended environment's
    [vtys]); its readback is the domain of [rb h]. *)
Lemma pap_dom_hold_clos c rho args r B (h : vty (Tpap (Tclos c rho) args false) r B) :
  vtwf P (Tpap (Tclos c rho) args false) ->
  ∥ ∑ na0 sA sB X B0 b0, (rb h = tLambda na0 sA sB X B0 b0) × holds (VGView.pap_dom P (Tpap (Tclos c rho) args false)) X ∥.
Proof.
  pose proof HS as (wfΣ' & hInj & _).
  intros Hw. inversion Hw as [|? ? ? Hwf Hargs Hpap| | | | |]; subst.
  destruct Hpap as (_ & _ & hk).
  inversion Hwf as [? ? Hrho Hcl Hfx Hl| | | | | |]; subst.
  destruct (LazyReadbackFacts.drop_lams_lam _ _ hk) as (na & A & b & E).
  destruct (ValueTypedRowsCase.pap_dom_clos wfΣ' hInj (vp_decls P) (vtbd P) (vL P) h hk) as (s & Δ & t1 & B1 & hs & hc1 & ht1 & er).
  rewrite E in hc1. destruct (code_lam_dom hc1) as (sA & sB & A0 & B0 & b0 & -> & hcA & _).
  destruct (inversion_tLambda ht1) as (hA & _ & _). pose proof (hA' := unlift_TypUniv hA). cbn in hA'.
  assert (Henv : Forall (vtwf P) (List.rev args ++ rho)) by (apply List.Forall_app; split; [apply Forall_rev; exact Hargs|exact Hrho]).
  pose proof (LazyReadbackFacts.iclosed_drop_lams #|args| c #|rho| ltac:(lia) Hcl) as HclD.
  pose proof (LazyReadbackFacts.ifix_ok_drop_lams #|args| c Hfx) as HfxD.
  rewrite E in HclD, HfxD. cbn [IL.iclosed IL.ifix_ok] in HclD, HfxD.
  apply andb_prop in HclD as [HclA _]. apply andb_prop in HfxD as [HfxA _].
  assert (HclA' : IL.iclosed #|List.rev args ++ rho| A = true) by (rewrite length_app, List.length_rev; exact HclA).
  destruct (VGInject.vsusp_vty_rb HS P Γ A _ Δ s A0 _ Hc wΓ Henv HclA' HfxA hs hcA hA') as [(hd & Ed)].
  pose proof (hold_rb hd (VGInject.vsusp_twf HS P Γ A _ Hc Henv HclA' HfxA)) as Hdom. rewrite Ed in Hdom.
  constructor. exists na, sA, sB, (subst0 (ValueTypedReadback.rbs hs) A0), (subst (ValueTypedReadback.rbs hs) 1 B0),
    (subst (ValueTypedReadback.rbs hs) 1 b0).
  split; [rewrite er; reflexivity|]. cbn [VGView.pap_dom]. rewrite E. exact Hdom.
Qed.

Lemma pap_dom_hold_fix mfix rho i args r B (h : vty (Tpap (Tfix mfix rho i) args true) r B) :
  vtwf P (Tpap (Tfix mfix rho i) args true) ->
  ∥ ∑ na0 sA sB X B0 b0, (rb h = tLambda na0 sA sB X B0 b0) × holds (VGView.pap_dom P (Tpap (Tfix mfix rho i) args true)) X ∥.
Proof.
  pose proof HS as (wfΣ' & hInj & _).
  intros Hw. inversion Hw as [|? ? ? Hwf Hargs Hpap| | | | |]; subst.
  destruct Hpap as (d & Ed & _ & Hrel & _ & (a & Ea & Hctor) & hk).
  assert (Hr : IL.fd_rarg d < #|args|) by (apply nth_error_Some; rewrite Ea; discriminate).
  pose proof (ILLazyInv.ktwf_tfix_env_from _ _ _ _ _ mfix rho i #|mfix| Hwf (le_n _)) as Hfe.
  inversion Hwf as [| |? ? ? Hrho Hcl Hfx| | | |]; subst.
  destruct (LazyReadbackFacts.fix_body_scoped #|rho| mfix i d Ed Hcl Hfx) as [Hclb Hfxb].
  destruct (LazyReadbackFacts.drop_lams_lam _ _ hk) as (na & A & b & E).
  destruct (ValueTypedRowsCase.pap_dom_fix wfΣ' hInj (vp_decls P) (vtbd P) (vL P) h Ed Hrel Ea Hctor Hr hk)
    as (s & Δ & t1 & B1 & hs & hc1 & ht1 & er).
  rewrite E in hc1. destruct (code_lam_dom hc1) as (sA & sB & A0 & B0 & b0 & -> & hcA & _).
  destruct (inversion_tLambda ht1) as (hA & _ & _). pose proof (hA' := unlift_TypUniv hA). cbn in hA'.
  assert (Henv : Forall (vtwf P) (List.rev args ++ ILLazyMachine.tfix_env_from mfix rho #|mfix|))
    by (apply List.Forall_app; split; [apply Forall_rev; exact Hargs|exact Hfe]).
  pose proof (LazyReadbackFacts.iclosed_drop_lams #|args| (IL.fd_body d) _ ltac:(lia) Hclb) as HclD.
  pose proof (LazyReadbackFacts.ifix_ok_drop_lams #|args| (IL.fd_body d) Hfxb) as HfxD.
  rewrite E in HclD, HfxD. cbn [IL.iclosed IL.ifix_ok] in HclD, HfxD.
  apply andb_prop in HclD as [HclA _]. apply andb_prop in HfxD as [HfxA _].
  assert (HclA' : IL.iclosed (length (List.rev args ++ ILLazyMachine.tfix_env_from mfix rho #|mfix|)) A = true)
    by (rewrite length_app, List.length_rev, ILLazyInv.length_tfix_env_from; exact HclA).
  destruct (VGInject.vsusp_vty_rb HS P Γ A _ Δ s A0 _ Hc wΓ Henv HclA' HfxA hs hcA hA') as [(hd & Ed')].
  pose proof (hold_rb hd (VGInject.vsusp_twf HS P Γ A _ Hc Henv HclA' HfxA)) as Hdom. rewrite Ed' in Hdom.
  constructor. exists na, sA, sB, (subst0 (ValueTypedReadback.rbs hs) A0), (subst (ValueTypedReadback.rbs hs) 1 B0),
    (subst (ValueTypedReadback.rbs hs) 1 b0).
  split; [rewrite er; reflexivity|]. cbn [VGView.pap_dom]. rewrite Ed, E. exact Hdom.
Qed.

(** A value whose readback is a λ: the view from the readback alone (the domain [pap_dom], the
    suspension of the readback's domain code; the body [CL_lam]). *)
Lemma lam_rb_view w r B (h : vty w r B) acc t na A' b' : vtwf P w ->
  vframes_of Σ declarations P Γ (rb h) acc t -> LazyReadback.trbw w = Some (IL.Ilam na A' b') ->
  ∥ ∑ na0 sA sB X B0 b0, (rb h = tLambda na0 sA sB X B0 b0) × holds (VGView.pap_dom P w) X ∥ ->
  ∥ vview_of Σ declarations P Γ t (HLambda na (VGView.pap_dom P w) w) acc w ∥.
Proof.
  pose proof HS as (wfΣ' & hInj & _).
  intros Hw D E HD. pose proof (hold_rb h Hw) as Hh. destruct (rb_ty h Hw) as [(hrb & _)].
  destruct (ValueTypedReadback.trbw_rb wfΣ' hInj _ _ _ _ _ h (vtwf_twf P _ Hw)) as [(Etr & _ & _ & HLV)].
  rewrite Etr in E. injection E as E.
  destruct (tsd_lam_inv2 _ _ _ _ _ E) as (sA & sB & A0 & B0 & b0 & Er & EA & Eb).
  destruct HD as [(na0 & sA0 & sB0 & X & B1 & b1 & EX & Hdom)].
  rewrite Er in EX. injection EX as _ _ _ EX _ _. subst X.
  rewrite Er in D, Hh, hrb, Etr, HLV. clear E Er.
  pose proof Hc as (Ed' & _).
  constructor. eapply vvo_head; [|exact hrb|exact Hh|exact D].
  apply vho_lambda; [exact Hdom|].
  apply (VGClosHolds.CL_lam HS P Γ _ _ _ _ _ _ _ Hc Hh).
  eexists; split; [exact Etr|split].
  - unfold ValueTyped.tsd. rewrite Ed'. cbn [trans]. autorewrite with tr.
    cbn [LazyReadback.drop_lams]. reflexivity.
  - rewrite Ed' in HLV. cbn [trans] in HLV. autorewrite with lv in HLV.
    apply Forall_app in HLV. exact (proj2 HLV).
Qed.

(** *** The fixpoint head (W3b-3): the block from the readback ([vty_fix]'s code and typing,
    the environment's substitution [vtys_rb]), the leading run from the frames. *)
Lemma subst_fix_context0 (m : mfixpoint) s :
  fix_context (map (map_def (subst s 0) (subst s #|m|)) m) = subst_context s 0 (fix_context m).
Proof.
  unfold fix_context.
  assert (H : mapi (fun i d => vass (dname d) (dsort d) (lift0 i (dtype d))) (map (map_def (subst s 0) (subst s #|m|)) m)
    = mapi (fun i d => map_decl (subst s (i + 0)) d) (mapi (fun i (d : def sort term) => vass (dname d) (dsort d) (lift0 i (dtype d))) m)).
  { rewrite mapi_mapi, mapi_map. apply mapi_ext. intros n d. unfold map_decl, vass; cbn; f_equal.
    rewrite Nat.add_0_r. exact (PCUICLiftSubst.commut_lift_subst_rec _ _ _ 0 0 (le_n 0)). }
  rewrite H, rev_mapi. unfold subst_context. rewrite fold_context_k_alt, List.length_rev. reflexivity.
Qed.

Lemma code_fix_type {d mfix i mfix0 j dd} :
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ d (IL.Ifix mfix i) (tFix mfix0 i) -> nth_error mfix j = Some dd ->
  ∑ d0, (nth_error mfix0 j = Some d0) × ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ d (IL.fd_type dd) (dtype d0).
Proof.
  intros hc hj. destruct (ValueTypedReadback.code_fix_comp hc hj) as (d0 & hd0 & _ & _ & ety).
  exists d0. split; [exact hd0|split; [exact ety|split]].
  2:{ destruct dd as [[[na ty] ra] b]. exact (proj1 (IL.nmh_fix_comp _ _ _ _ _ _ _ (proj2 (proj2 hc)) hj)). }
  destruct hc as [_ [HL _]]. cbn [trans] in HL. autorewrite with lv in HL.
  rewrite Forall_forall in HL |- *. intros x hx. apply HL. apply in_concat.
  eexists. split.
  - apply in_map_iff. eexists. split; [reflexivity|]. apply in_map_iff. exists d0. split; [reflexivity|].
    exact (nth_error_In _ _ hd0).
  - cbn. apply in_or_app. left. exact hx.
Qed.

Lemma lead_nil {x K t} (D : vframes_of Σ declarations P Γ x K t) : lead_free K -> vframes_lead_args Σ declarations D = [].
Proof. destruct D; cbn; [reflexivity|intros []|reflexivity..]. Qed.

Lemma frame_app_lead {x vs sp acc t} : Forall2 holds vs (map aa_arg sp) ->
  vframes_of Σ declarations P Γ (mkApps x sp) acc t -> lead_free acc ->
  ∑ D' : vframes_of Σ declarations P Γ x (cons_app vs acc) t, vframes_lead_args Σ declarations D' = sp.
Proof.
  intros H D Hl. destruct vs as [|v vs].
  - destruct sp as [|a sp]; [|exfalso; inversion H]. exists D. exact (lead_nil D Hl).
  - exists (vfr_app _ _ _ _ _ (v :: vs) sp acc t H D). cbn [vframes_lead_args]. rewrite (lead_nil D Hl). apply app_nil_r.
Qed.

(** The block of a fixpoint value: its components' types are the suspensions of the type
    codes ([VGInject.vsusp_vty_rb]), its bodies the closures of the body codes ([CL_vclos]). *)
Lemma fix_block_rb mfix rho i Ξ s mfix0 A m' B
  (hs : ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Ξ) :
  vtwf P (Tfix mfix rho i) ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ #|Ξ| (IL.Ifix mfix i) (tFix mfix0 i) ->
  Σ ;;; Γ ,,, Ξ |- tFix mfix0 i : A ->
  subst0 (ValueTypedReadback.rbs hs) (tFix mfix0 i) = tFix m' i ->
  LazyReadback.trbw (Tfix mfix rho i) = Some (ValueTyped.tsd (vp_decls P) (vtbd P) Γ 0 (tFix m' i)) ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans (tFix m' i))) ->
  Σ ;;; Γ |- tFix m' i : B ->
  vblock_of Σ declarations P Γ (fix_vals P mfix rho) m'.
Proof.
  pose proof HS as (wfΣ' & hInj & _).
  intros Hw hc ht Em Etr HLV htm. unfold vblock_of.
  inversion Hw as [| |? ? ? Hrho Hcl Hfx| | | |]; subst.
  cbn [subst] in Em. injection Em as Em. rewrite Nat.add_0_r in Em.
  pose proof Hc as (Ed & _).
  rewrite LazyReadbackFacts.trbw_fix in Etr.
  destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees; [|discriminate Etr].
  assert (Etr' : ILDecode.dsubst es' 0 (IL.Ifix mfix i) = canon (decls := declarations) (vtbd P #|Γ|) (trans (tFix m' i))).
  { unfold ValueTyped.tsd in Etr. rewrite Ed in Etr. exact (VGView.some_eq _ _ Etr). }
  pose proof (proj2 (Forall_forall _ rho) (fun x Hx => vtwf_twf P x (proj1 (Forall_forall _ _) Hrho x Hx))) as Hrho'.
  pose proof (Elen0 := ValueTypedReadback.code_fix_len hc).
  destruct (ValueTypedReadback.vtys_rb wfΣ' hInj _ _ _ _ _ hs Hrho' es' Ees) as [(_ & hcs & _)].
  split; [subst m'; unfold fix_vals; rewrite !length_map; exact Elen0|].
  intros k na ty ra b d Ek Ed'.
  unfold fix_vals in Ek. rewrite nth_error_map in Ek.
  destruct (nth_error mfix k) as [[[[na0 ty0] ra0] b0]|] eqn:Emk; [|discriminate]. injection Ek as <- <- <- <-.
  destruct (fix_code_nth P Γ es' mfix m' i k _ _ _ _ Etr' Emk) as (Elm & d1 & Ed1 & En & Er & _ & Eb).
  rewrite Ed' in Ed1. injection Ed1 as <-.
  destruct (code_fix_type hc Emk) as (d0 & Ed0 & hcty).
  destruct (ValueTypedRowsCase.code_fix_body (vp_decls P) (vtbd P) (vL P) hc Emk) as (d0' & Ed0' & _ & hcb & _).
  rewrite Ed0 in Ed0'. injection Ed0' as <-.
  assert (Edd : d = map_def (subst (ValueTypedReadback.rbs hs) 0) (subst (ValueTypedReadback.rbs hs) #|mfix0|) d0).
  { subst m'. rewrite nth_error_map, Ed0 in Ed'. injection Ed' as <-. reflexivity. }
  destruct (fix_iclosed_nth _ _ _ _ _ _ _ _ Hcl Hfx Emk) as (Hcty & Hcb & Hfty & Hfb).
  destruct (fix_leaves_nth P Γ _ _ _ _ HLV Ed') as [_ HLb].
  destruct (inversion_tFix ht) as (decl & _ & _ & _ & htys & hbods & _).
  pose proof (unlift_TypUniv (All_nth_error _ _ _ _ _ htys Ed0)) as hty. cbn in hty.
  destruct (All_nth_error _ _ _ _ _ hbods Ed0) as [hb _].
  destruct (inversion_tFix htm) as (decl' & _ & _ & _ & _ & hbods' & _).
  destruct (All_nth_error _ _ _ _ _ hbods' Ed') as [hb' _].
  split; [exact En|]. split; [exact Er|]. split.
  - destruct (VGInject.vsusp_vty_rb HS P Γ ty0 rho Ξ s (dtype d0) _ Hc wΓ Hrho Hcty Hfty hs hcty hty) as [(hd & Ehd)].
    pose proof (hold_rb hd (VGInject.vsusp_twf HS P Γ ty0 rho Hc Hrho Hcty Hfty)) as H. rewrite Ehd in H.
    rewrite Edd. exact H.
  - assert (Ek' : #|fix_context m'| = #|mfix|) by (rewrite fix_context_length; congruence).
    rewrite <- Ek'.
    apply (VGClosHolds.CL_vclos HS P Γ (fix_context m') (fix_context mfix0) (dbody d) b0 rho Ξ s
      (ValueTypedReadback.rbs hs) (dbody d0) (lift0 #|fix_context mfix0| (dtype d0)) es' Hc).
    + exact (fix_context_assumptions m').
    + exact (typing_wf_local hb').
    + rewrite fix_context_length. apply nth_error_Some_length in Ed'. lia.
    + exact Hrho.
    + rewrite Ek'. exact Hcb.
    + exact Hfb.
    + exact hs.
    + exact hcs.
    + rewrite fix_context_length. exact hcb.
    + exact hb.
    + subst m'. apply subst_fix_context0.
    + rewrite Edd, fix_context_length. reflexivity.
    + exact Ees.
    + rewrite Ek', Eb, Elm. reflexivity.
    + rewrite fix_context_length. exact HLb.
Qed.

(** The recursive index of a fixpoint value's readback is the code's. *)
Lemma fix_rb_rarg mfix rho i tf Tf (hf : vty (Tfix mfix rho i) tf Tf) m' d :
  vtwf P (Tfix mfix rho i) -> rb hf = tFix m' i -> nth_error mfix i = Some d ->
  ∥ ∑ dm, (nth_error m' i = Some dm) × (IL.fd_rarg d = rarg dm) ∥.
Proof.
  pose proof HS as (wfΣ' & hInj & _). intros Hw Er Ed.
  destruct (ValueTypedReadback.trbw_rb wfΣ' hInj _ _ _ _ _ hf (vtwf_twf P _ Hw)) as [(Etr & _ & _ & _)].
  rewrite Er, LazyReadbackFacts.trbw_fix in Etr.
  destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees; [|discriminate Etr].
  pose proof Hc as (Ec & _).
  assert (Etr' : ILDecode.dsubst es' 0 (IL.Ifix mfix i) = canon (decls := declarations) (vtbd P #|Γ|) (trans (tFix m' i))).
  { unfold ValueTyped.tsd in Etr. rewrite Ec in Etr. exact (VGView.some_eq _ _ Etr). }
  destruct d as [[[na ty] ra] b].
  destruct (fix_code_nth P Γ es' mfix m' i i _ _ _ _ Etr' Ed) as (_ & dm & Edm & _ & Era & _).
  constructor. exists dm. split; [exact Edm|exact Era].
Qed.

(** An irrelevant recursive argument (FixRel off for it): any spine of the read-back fixpoint
    satisfies the leading-run condition ([VGFrozen.fix_arg_relevance]). *)
Lemma fix_irrel_lead mfix rho i tf Tf (hf : vty (Tfix mfix rho i) tf Tf) m' d sp T :
  vtwf P (Tfix mfix rho i) -> rb hf = tFix m' i -> nth_error mfix i = Some d -> ILRed.fd_rel_ok d = false ->
  typing Σ Γ (mkApps (tFix m' i) sp) T -> vfix_lead_ok m' i sp.
Proof.
  pose proof HS as (wfΣ' & hInj & translated). intros Hw Er Ed Hrel hsp.
  destruct (ValueTypedReadback.trbw_rb wfΣ' hInj _ _ _ _ _ hf (vtwf_twf P _ Hw)) as [(Etr & hfix & _ & _)].
  rewrite Er in Etr, hfix. rewrite LazyReadbackFacts.trbw_fix in Etr.
  destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees; [|discriminate Etr].
  pose proof Hc as (Ec & _).
  assert (Etr' : ILDecode.dsubst es' 0 (IL.Ifix mfix i) = canon (decls := declarations) (vtbd P #|Γ|) (trans (tFix m' i))).
  { unfold ValueTyped.tsd in Etr. rewrite Ec in Etr. exact (VGView.some_eq _ _ Etr). }
  pose proof (fix_canon_dec P Γ es' mfix m' i Etr') as Ef'.
  assert (Hfx : IL.ifix_ok (IL.Ifix mfix i) = true).
  { inversion Hw as [| |? ? ? _ _ Hfxo| | | |]; subst. exact Hfxo. }
  intros narg fn arg Unf Hn.
  pose proof (VGFrozen.fix_arg_relevance wfΣ' hInj hsp Unf Hn) as Hra.
  destruct (relevance_of_sort (aa_sdom arg)) eqn:Erl; [exfalso|reflexivity].
  pose proof (ValueOrigin.pfrag_of' wfΣ' translated hfix) as pfm. rewrite OriginSyntactic.tred_trans_fix in pfm.
  pose proof (LazyReflect.fix_rel_ok_ts_conv declarations (vtbd P #|Γ|) lvl 0 _ i
    (rfrag_fix_types _ _ (LazyFrontOk.pfrag_rfrag _ _ pfm)) Hra) as Hok.
  rewrite <- Ef' in Hok.
  destruct (LazyReadbackFacts.fix_dec_nth es' mfix i _ Ed) as (d' & Ed' & _ & Hrd).
  unfold ILRed.fix_rel_ok in Hok. rewrite Ed' in Hok.
  rewrite (Hrd (LazyReadbackFacts.fix_tele_nth mfix i _ Hfx Ed)) in Hok. congruence.
Qed.

(** A fixpoint value applied (below the frames' leading run): the head [HFix]. *)
Lemma fix_head_view mfix rho i tf Tf (hf : vty (Tfix mfix rho i) tf Tf) vs sp acc t :
  vtwf P (Tfix mfix rho i) -> Forall2 holds vs (map aa_arg sp) ->
  vframes_of Σ declarations P Γ (mkApps (rb hf) sp) acc t -> lead_free acc ->
  (forall m', rb hf = tFix m' i -> vfix_lead_ok m' i sp) ->
  ∥ vview_of Σ declarations P Γ t (HFix (fix_vals P mfix rho) i) (cons_app vs acc) (Tfix mfix rho i) ∥.
Proof.
  pose proof HS as (wfΣ' & hInj & _).
  intros Hw Hvs D Hlf Hlead.
  pose proof (hold_rb hf Hw) as Hh. destruct (rb_ty hf Hw) as [(hrb & _)].
  destruct (ValueTypedReadback.trbw_rb wfΣ' hInj _ _ _ _ _ hf (vtwf_twf P _ Hw)) as [(Etr & _ & _ & HLV)].
  nc hf. rewrite <- e1 in D, Hh, hrb, Etr, HLV, Hlead. clear e1 e2 e3 hf.
  revert D Hh hrb Etr HLV Hlead ncm. remember (Tfix mfix rho i) as w eqn:Ew in *.
  destruct h'; intros D Hh hrb Etr HLV Hlead ncm; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  lazymatch goal with hs : ValueTyped.vtys _ _ _ _ _ _ ?s ?Ξ, hc : ValueTyped.code_at _ _ _ _ _ _ (tFix ?m0 _),
                  ht : _ ;;; _ ,,, _ |- tFix _ _ : _ |- _ =>
    set (m' := map (map_def (subst (ValueTypedReadback.rbs hs) 0) (subst (ValueTypedReadback.rbs hs) (#|m0| + 0))) m0) in *;
    assert (Em : subst0 (ValueTypedReadback.rbs hs) (tFix m0 i) = tFix m' i) by reflexivity;
    lazymatch type of D with context [mkApps ?X sp] => assert (Em0 : X = tFix m' i) by reflexivity end;
    rewrite Em0 in D, Hh, hrb, Etr, HLV, Hlead;
    let Ec := fresh "Ec" in pose proof Hc as (Ec & _); rewrite Ec in HLV;
    pose proof (fix_block_rb _ _ _ _ _ _ _ _ _ hs Hw hc ht Em Etr HLV hrb) as Hblk
  end.
  destruct (frame_app_lead Hvs D Hlf) as [D' ED].
  constructor. eapply vvo_fix with (D := D'); [exact Hblk|exact hrb|exact Hh|].
  rewrite ED. exact (Hlead m' eq_refl).
Qed.

(** A blocked fixpoint application: descend into a relevant recursive argument, else the fixpoint heads. *)
Lemma vh_afix r fp args : VH r -> VH (Taccu (TAfix r fp) args).
Proof.
  intros IH r1 B h acc t Hw _ D Hlf.
  destruct (rb_ty h Hw) as [(hty & _)].
  nc h. rewrite <- e1 in D, hty. clear e1 e2 e3 h.
  revert D hty ncm. remember (Taccu (TAfix r fp) args) as w0 eqn:Ew in *.
  destruct h'; intros D hty ncm; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  rename v into ha, v0 into hsp, t0 into htsp.
  change (vframes_of Σ declarations P Γ (mkApps (ValueTypedReadback.rba ha) (ValueTypedReadback.rbsp hsp)) acc t) in D.
  change (Σ ;;; Γ |- mkApps (ValueTypedReadback.rba ha) (ValueTypedReadback.rbsp hsp) : B) in hty.
  revert D hty htsp. remember (TAfix r fp) as a0 eqn:Ea in *. destruct ha; try discriminate Ea.
  injection Ea as -> ->. intros D hty htsp. clear htsp.
  rename v into hr, v0 into hfp.
  change (vframes_of Σ declarations P Γ (mkApps (mkApps (ValueTypedReadback.rbapp hfp) [ValueTypedReadback.set_arg a (rb hr)])
    (ValueTypedReadback.rbsp hsp)) acc t) in D.
  change (Σ ;;; Γ |- mkApps (mkApps (ValueTypedReadback.rbapp hfp) [ValueTypedReadback.set_arg a (rb hr)]) (ValueTypedReadback.rbsp hsp) : B) in hty.
  assert (Hargs : Forall (vtwf P) args) by (inversion Hw; assumption).
  inversion Hw as [| | | | | |? ? Ha _]; subst.
  inversion Ha as [| | | |? mfix rho i pre d Hr0 Hfx Hpre Ed Hlpre Hnc| | |]; subst.
  nc hfp. rewrite <- e2 in D, hty. clear e1 e2 e3 hfp.
  revert D hty ncm. remember (Tpap (Tfix mfix rho i) pre true) as w eqn:Ew' in *.
  destruct h'; intros D hty ncm; try discriminate Ew'; try destruct ncm; injection Ew'; intros; subst.
  rename h' into hf, v into hsp', t0 into htp.
  change (vframes_of Σ declarations P Γ (mkApps (mkApps (mkApps (rb hf) (ValueTypedReadback.rbsp hsp'))
    [ValueTypedReadback.set_arg a (rb hr)]) (ValueTypedReadback.rbsp hsp)) acc t) in D.
  change (Σ ;;; Γ |- mkApps (mkApps (mkApps (rb hf) (ValueTypedReadback.rbsp hsp'))
    [ValueTypedReadback.set_arg a (rb hr)]) (ValueTypedReadback.rbsp hsp) : B) in hty.
  cbn [vspine vhead_val]. unfold ILRed.fix_rel_ok. rewrite Ed. destruct (ILRed.fd_rel_ok d) eqn:Erel.
  - (* a relevant recursive argument: descend into it, the pending fixpoint as a frame *)
    pose proof Hc as (_ & Er & _). destruct (Hnc (f_vfix P Er) eq_refl) as [_ Hth].
    refine (IH _ _ hr (FFix (Tpap (Tfix mfix rho i) pre false) :: cons_app args acc) t Hr0 Hth _ I).
    pose proof (frame_app (hold_spine hsp Hargs) D) as D1.
    eapply vfr_fix with (f := mkApps (rb hf) (ValueTypedReadback.rbsp hsp')); [|exact D1].
    assert (Hw' : vtwf P (Tpap (Tfix mfix rho i) pre false)).
    { constructor; [exact Hfx|exact Hpre|]. exists d. split; [exact Ed|lia]. }
    exact (hold_rb (ValueTyped.vty_pap Σ (vp_decls P) (vtbd P) (vL P) Γ (Tfix mfix rho i) pre false tf Tf spine0 A0 hf hsp' htp) Hw').
  - (* an irrelevant one: the fixpoint is the head, over the whole spine *)
    cbn [fst snd].
    assert (E : mkApps (mkApps (mkApps (rb hf) (ValueTypedReadback.rbsp hsp')) [ValueTypedReadback.set_arg a (rb hr)])
        (ValueTypedReadback.rbsp hsp) =
      mkApps (rb hf) (ValueTypedReadback.rbsp hsp' ++ ValueTypedReadback.set_arg a (rb hr) :: ValueTypedReadback.rbsp hsp))
      by (rewrite mkApps_app; reflexivity).
    rewrite E in D, hty.
    refine (fix_head_view mfix rho i tf Tf hf (pre ++ r :: args) _ acc t Hfx _ D Hlf _).
    + rewrite map_app. apply Forall2_app; [exact (hold_spine hsp' Hpre)|].
      constructor; [exact (hold_rb hr Hr0)|exact (hold_spine hsp Hargs)].
    + intros m' Em. rewrite Em in hty. exact (fix_irrel_lead mfix rho i tf Tf hf m' d _ B Hfx Em Ed Erel hty).
Qed.
(** A fixpoint pap below its recursive argument: the fixpoint head (with [vh_fix]). *)
Lemma vh_pap_fix mfix rho i args : VH (Tpap (Tfix mfix rho i) args false).
Proof.
  intros r B h acc t Hw _ D Hlf.
  inversion Hw as [|? ? ? Hwf Hargs Hpap| | | | |]; subst.
  destruct Hpap as (d & Ed & Hle).
  cbn [vspine vhead_val fst snd].
  nc h. rewrite <- e1 in D. clear e1 e2 e3 h.
  revert D ncm. remember (Tpap (Tfix mfix rho i) args false) as w eqn:Ew in *.
  destruct h'; intros D ncm; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  rename h' into hf, v into hsp.
  change (vframes_of Σ declarations P Γ (mkApps (rb hf) (ValueTypedReadback.rbsp hsp)) acc t) in D.
  refine (fix_head_view mfix rho i _ _ hf args (ValueTypedReadback.rbsp hsp) acc t Hwf
            (hold_spine hsp Hargs) D Hlf _).
  intros m' Em narg fn arg Hu Hn.
  destruct (fix_rb_rarg mfix rho i _ _ hf m' d Hwf Em Ed) as [(dm & Edm & Era)].
  unfold unfold_fix in Hu. rewrite Edm in Hu. injection Hu as <- _.
  pose proof (ValueTypedWeaken.rbsp_length hsp) as Elen.
  exfalso. apply nth_error_Some_length in Hn. lia.
Qed.

(** A partial application of a λ-nest (a closure, or a fixpoint past its recursive argument):
    its readback is a λ ([lam_rb_view]). *)
Lemma vh_pap f args skip : VH (Tpap f args skip).
Proof.
  intros r B h acc t Hw Ht D Hlf.
  inversion Hw as [|? ? ? Hwf Hargs Hpap| | | | |]; subst.
  destruct (LazyEngineProofs.trbw_total _ _ _ _ _ _ (vtwf_twf P _ Hw)) as [x hx].
  pose proof hx as hx'. rewrite LazyReadbackFacts.trbw_pap in hx'.
  destruct (LazyReadback.trbws args) as [ts|]; [|discriminate hx'].
  destruct f as [c rho| |mfix rho i| | | | |]; cbn [ILLazyInv.pap_ok] in Hpap; try contradiction.
  - destruct Hpap as (-> & _ & Hlt). cbn [vspine vhead_val].
    destruct (LazyReadbackFacts.drop_lams_lam _ _ Hlt) as (na & A & b & E). rewrite E. cbn [fst snd].
    destruct (LazyReadback.trbws rho) as [es|]; [|discriminate hx'].
    destruct (Nat.ltb_spec #|args| (tnest_arity c)); [|lia].
    rewrite E, ILStepCalc.dsubst_lam in hx'. injection hx' as <-.
    exact (lam_rb_view _ _ _ h acc t _ _ _ Hw D hx (pap_dom_hold_clos c rho args r B h Hw)).
  - destruct skip; [|exact (vh_pap_fix mfix rho i args r B h acc t Hw Ht D Hlf)].
    destruct Hpap as (d & Ed & _ & _ & _ & (a & Ea & _) & Hlt). cbn [vspine vhead_val]. rewrite Ed.
    destruct (LazyReadbackFacts.drop_lams_lam _ _ Hlt) as (na & A & b & E). rewrite E. cbn [fst snd].
    destruct (LazyReadback.trbws rho) as [es|]; [|discriminate hx'].
    rewrite Ed in hx'.
    assert (Hr : IL.fd_rarg d < #|args|) by (apply nth_error_Some; rewrite Ea; discriminate).
    destruct (Nat.ltb_spec (IL.fd_rarg d) #|args|); [|lia].
    destruct (Nat.ltb_spec #|args| (tnest_arity (IL.fd_body d))); [|lia]. cbn [andb] in hx'.
    rewrite E, ILStepCalc.dsubst_lam in hx'. injection hx' as <-.
    exact (lam_rb_view _ _ _ h acc t _ _ _ Hw D hx (pap_dom_hold_fix mfix rho i args r B h Hw)).
Qed.
Lemma vh_fix mfix rho i : VH (Tfix mfix rho i).
Proof.
  intros r B h acc t Hw _ D Hlf. cbn [vspine vhead_val fst snd].
  refine (fix_head_view mfix rho i r B h [] [] acc t Hw (Forall2_nil _) D Hlf _).
  intros m' _ narg fn arg _ Hn. destruct narg; discriminate Hn.
Qed.
(** The suspended parameters of a block hold at their instances ([VGInject.vsusp_vty_rb]). *)
Lemma hold_pars {rho s Δ} (hs : ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Δ) ps ps0 :
  Forall (vtwf P) rho -> forallb (IL.iclosed #|rho|) ps = true -> forallb IL.ifix_ok ps = true ->
  All2 (fun p p0 => ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ #|Δ| p p0 × ∑ T, Σ ;;; Γ ,,, Δ |- p0 : T) ps ps0 ->
  Forall2 holds (map (fun p => VGView.vsusp P p rho) ps) (map (subst0 (ValueTypedReadback.rbs hs)) ps0).
Proof.
  intros Hrho Hcl Hfx H. induction H as [|p p0 ps ps0 [hc [T ht]] H IH]; cbn [map]; constructor.
  - cbn [forallb] in Hcl, Hfx. apply andb_prop in Hcl as [Hcl _]. apply andb_prop in Hfx as [Hfx _].
    destruct (VGInject.vsusp_vty_rb HS P Γ p rho Δ s p0 T Hc wΓ Hrho Hcl Hfx hs hc ht) as [(hp & Ep)].
    rewrite <- Ep. apply hold_rb. exact (VGInject.vsusp_twf HS P Γ p rho Hc Hrho Hcl Hfx).
  - cbn [forallb] in Hcl, Hfx. apply andb_prop in Hcl as [_ Hcl]. apply andb_prop in Hfx as [_ Hfx].
    exact (IH Hcl Hfx).
Qed.

Lemma vh_block c np bt prho fs : VH (Tblock c np bt prho fs).
Proof.
  intros r B h acc t Hw _ D _. nc h. rewrite <- e1 in D. clear e1 e2 e3 h.
  revert D ncm. remember (Tblock c np bt prho fs) as w eqn:Ew in *.
  destruct h'; intros D ncm; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  match goal with hc : ValueTyped.code_at _ _ _ _ _ _ (tConstruct _ _ _ []) |- _ => pose proof (ctor_code _ _ _ _ hc) as Ec end.
  inversion Hw as [| | | |? ? ? ? ? Hrho Hfs _ Hcl Hfx _ _| |]; subst.
  cbn [vspine vhead_val]. rewrite Ec. cbn [fst snd]. constructor.
  match goal with |- context [cons_app ?l ?K] => replace (cons_app l K) with (vapp_frame l K) by (destruct l; reflexivity) end.
  cbn [ValueTypedReadback.rb] in D.
  refine (vvo_construct _ _ _ _ _ _ _ _ _ _ _ _ _ D).
  apply Forall2_app; [|exact (hold_args _ Hfs)].
  eapply hold_pars; eassumption.
Qed.
(** The frame data of a case's code: its info, instance, predicate names and branch names. *)
Lemma code_case_info {d ci pars pr c brs ci0 p0 c0 brs0} :
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ d (IL.Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) ->
  (case_info_of P ci = ci0) × (LazyFront.tb_inst_of T (IL.ci_inst_i ci) = (puinst p0, Some #|pindices p0|)) ×
  (IL.ci_pnames ci = map decl_name (pcontext p0)) ×
  (forall n ctx b br0, nth_error brs n = Some (ctx, b) -> nth_error brs0 n = Some br0 ->
     map fst ctx = map decl_name (bcontext br0)) × (#|brs| = #|brs0|).
Proof.
  intros [e [hl _]]. unfold ValueTyped.tsd in e. cbn [trans] in e, hl. rewrite LazyReflect.tr_case in e.
  cbn [IL.strip] in e. injection e as eci _ _ _ ebrs.
  rewrite LazyFrontIx.lv_case_eq in hl.
  pose proof (VGView.L_inv P Γ FOc _ (Forall_inv hl)) as Hi1. cbn [LazyReadbackTrans.leaf_inv] in Hi1.
  pose proof (VGView.L_inv P Γ FOc _ (Forall_inv (Forall_inv_tail hl))) as Hi2. cbn [LazyReadbackTrans.leaf_inv] in Hi2.
  split; [|split; [|split; [|split]]].
  - rewrite eci. unfold case_info_of. cbn [IL.ci_ind_i IL.ci_npar_i IL.ci_rel_i LazyFront.cinfo_of].
    change (LazyFront.tb_ind_of T) with (LazyFront.tb_ind_of tb). rewrite Hi1. destruct ci0; reflexivity.
  - rewrite eci. cbn [IL.ci_inst_i LazyFront.cinfo_of]. change (LazyFront.tb_inst_of T) with (LazyFront.tb_inst_of tb).
    rewrite Hi2. unfold LazyFront.ninv. cbn. rewrite length_map. reflexivity.
  - rewrite eci. reflexivity.
  - intros n ctx b br0 hn hn0.
    assert (h1 := f_equal (fun l => nth_error l n) ebrs). cbn beta in h1.
    rewrite nth_error_map, hn in h1. cbn in h1.
    assert (hn1 := f_equal (option_map (fun b : branch term => {| Ast.bcontext := map decl_name b.(bcontext);
      Ast.bbody := trans b.(bbody) |})) hn0). rewrite <- nth_error_map in hn1. cbn in hn1.
    match type of h1 with context [LazyReflect.case_ctxs ?a ?b ?c ?d ?e ?f] =>
      pose proof (Forall2_flip (LazyReadbackTrans.case_ctxs_names a b c d e f)) as Hn;
      change (LazyReadbackTrans.case_ctxs a b c d e f) with (LazyReflect.case_ctxs a b c d e f) in Hn end.
    pose proof (ValueTypedInst.combine_nth_F2 _ _ _ _ n _ _ _ Hn (eq_sym h1) hn1) as h2.
    cbn in h2. rewrite map_map in h2. cbn in h2. exact h2.
  - match type of ebrs with context [LazyReflect.case_ctxs ?a ?b ?c ?d ?e ?f] =>
      pose proof (Forall2_length (LazyReadbackTrans.case_ctxs_names a b c d e f)) as Hn;
      change (LazyReadbackTrans.case_ctxs a b c d e f) with (LazyReflect.case_ctxs a b c d e f) in Hn end.
    apply (f_equal (@length _)) in ebrs. rewrite length_map, length_combine, !length_map in ebrs.
    rewrite length_map in Hn. lia.
Qed.
Lemma subst_inst_case_predicate_context s p : closedn_ctx #|pparams p| (pcontext p) ->
  inst_case_predicate_context (map_predicate_k id (subst s) 0 p) = subst_context s 0 (inst_case_predicate_context p).
Proof.
  intros cl. unfold inst_case_predicate_context, inst_case_context; cbn.
  rewrite ValueTypedRowsIota.IotaPcuic.subst_context_distr_closed;
    [rewrite <- map_rev; reflexivity|rewrite List.length_rev, PCUICClosed.closedn_subst_instance_context; exact cl].
Qed.

Lemma F2_firstn {A B} (R : A -> B -> Prop) n l l' : Forall2 R l l' -> Forall2 R (firstn n l) (firstn n l').
Proof. intros H. revert n. induction H as [|x y l l' r H IH]; intros [|n]; cbn; constructor; auto. Qed.

(** A stuck case's frame and its [vcase_of], from the case's code under the environment [rho]
    and the typing of the instance (the readback [rbs hs] of the slots substituted). *)
Lemma switch_vcase {rho s Ξ} (hs : ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Ξ)
    ci pars pr c brs ci0 p0 c0 brs0 A cv B' :
  Forall (vtwf P) rho -> ILDecode.switch_closed #|rho| ci pars pr brs = true ->
  IL.ifix_ok (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) = true ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ #|Ξ| (IL.Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) ->
  Σ ;;; Γ ,,, Ξ |- tCase ci0 p0 c0 brs0 : A ->
  Σ ;;; Γ |- tCase ci0 (map_predicate_k id (subst (ValueTypedReadback.rbs hs)) 0 p0) cv
               (map_branches_k (subst (ValueTypedReadback.rbs hs)) id 0 brs0) : B' ->
  ∥ ∑ mdecl idecl pv pinvs, declared_inductive Σ ci0.(ci_ind) mdecl idecl ×
    (case_frame P ci pars pr brs rho = FCase ci0 (puinst p0) pv (Some pinvs) (map decl_name (pcontext p0))
       (case_pred P ci pars pr brs rho) (map (fun br => (map fst (fst br), vclos P #|fst br| (snd br) rho)) brs)) ×
    vcase_of Σ declarations P Γ ci0 (map_predicate_k id (subst (ValueTypedReadback.rbs hs)) 0 p0)
      (map_branches_k (subst (ValueTypedReadback.rbs hs)) id 0 brs0) mdecl idecl pv pinvs
      (case_pred P ci pars pr brs rho) (map (fun br => (map fst (fst br), vclos P #|fst br| (snd br) rho)) brs) ∥.
Proof.
  pose proof HS as (wfΣ' & hInj & _).
  intros Hrho Hsc Hfx hcode ht0 hinst.
  pose proof (proj2 (Forall_forall _ rho) (fun x Hx => vtwf_twf P x (proj1 (Forall_forall _ _) Hrho x Hx))) as Hrho'.
  pose proof (proj2 (Forall_forall _ rho) (fun x Hx => LazyEngineProofs.trbw_total _ _ _ _ _ x (proj1 (Forall_forall _ _) Hrho' x Hx))) as Hok.
  destruct (LazyEngineProofs.trbws_ok _ Hok) as [es' Ees'].
  destruct (ValueTypedReadback.vtys_rb wfΣ' hInj _ _ _ _ _ hs Hrho' es' Ees') as [(Ees & hcs & hls)].
  set (s' := ValueTypedReadback.rbs hs) in *.
  destruct (ValueTypedSubst.csub_length hcs) as [l1 l2].
  destruct (code_case_info hcode) as (Hcio & Hu & Hpn & Hnm & Hlb).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht0) as (ps & md & id & hd & hp & hc & hsc & hb).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts hinst) as (ps' & md' & id' & hd' & hp' & hc' & hsc' & hb').
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ') hd)
    (declared_inductive_to_gen (wfΣ := wfΣ') hd')) as [Emd Eid]. subst md' id'.
  pose proof hsc as [_ wf_pred _ _ conv_pctx _ _ ind_inst _ _ _ _].
  pose proof hsc' as [_ wf_pred' _ _ conv_pctx' _ _ _ _ _ _ _].
  pose proof Hsc as Hsc0. unfold ILDecode.switch_closed in Hsc0. cbn [IL.iclosed] in Hsc0.
  apply andb_prop in Hsc0 as [Hsc0 Hcbrs]. apply andb_prop in Hsc0 as [Hsc0 _].
  apply andb_prop in Hsc0 as [Hcpars Hcpr].
  pose proof Hfx as Hfx0. cbn [IL.ifix_ok] in Hfx0.
  apply andb_prop in Hfx0 as [Hfx0 Hfbrs]. apply andb_prop in Hfx0 as [Hfx0 _].
  apply andb_prop in Hfx0 as [Hfpars Hfpr].
  pose proof (cpars := ValueTypedRowsIota.code_case_pars _ _ _ hcode).
  pose proof (Elp := All2_length cpars). rewrite length_app in Elp.
  pose proof (tyI := ValueTypedRowsIota.ctx_inst_typed ind_inst).
  assert (Hpars : Forall2 holds (map (fun p => vsusp P p rho) pars) (map (subst0 s') (pparams p0) ++ map (subst0 s') (pindices p0))).
  { rewrite <- map_app. apply (hold_pars hs); [exact Hrho|exact Hcpars|exact Hfpars|].
    exact (All2_All_mix_right tyI cpars). }
  constructor.
  exists md, id, (firstn #|pparams p0| (map (fun p => vsusp P p rho) pars)), (skipn #|pparams p0| (map (fun p => vsusp P p rho) pars)).
  split; [exact hd|]. split.
  { unfold case_frame. rewrite Hu. cbn [split_pars]. rewrite Hcio, Hpn, length_map.
    replace (#|pars| - #|pindices p0|) with #|pparams p0| by lia. reflexivity. }
  split; [|split; [|split; [|split]]].
  - pose proof (F2_firstn _ #|pparams p0| _ _ Hpars) as H. rewrite firstn_app_left in H; [exact H|now rewrite length_map].
  - pose proof (Forall2_skipn _ _ _ _ _ #|pparams p0| Hpars) as H.
    rewrite <- (length_map (subst0 s') (pparams p0)), skipn_all_app, length_map in H. exact H.
  - intros HΔ.
    destruct (ValueTypedPlug.code_case_pred hcode) as [cpr _].
    assert (ElΔ : #|case_predicate_context ci0.(ci_ind) md id (map_predicate_k Datatypes.id (subst s') 0 p0)| = #|pcontext p0|)
      by exact (PCUICCases.case_predicate_context_length (ci := ci0) wf_pred').
    assert (ElΔ0 : #|case_predicate_context ci0.(ci_ind) md id p0| = #|pcontext p0|)
      by exact (PCUICCases.case_predicate_context_length (ci := ci0) wf_pred).
    assert (Enp : #|pparams p0| = context_assumptions md.(ind_params)).
    { pose proof (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := wfΣ') hd) as [oi _]. rewrite (onNpars oi). exact (proj1 wf_pred). }
    assert (Hcl : closedn_ctx #|pparams p0| (pcontext p0)).
    { apply (ValueTypedRowsIota.IotaPcuic.closedn_ctx_upto_names conv_pctx). rewrite Enp.
      exact (PCUICClosed.closed_ind_predicate_context hd (PCUICClosedTyp.declared_minductive_closed (wfΣ := wfΣ') (proj1 hd))). }
    assert (Ha0 : tnest_arity pr = 0).
    { destruct pr; try reflexivity. exfalso.
      destruct (ValueTypedRowsEval.code_lam_sub _ _ _ cpr) as (? & ? & ? & ? & ? & E & _).
      rewrite E in hp. exact (lambda_not_sort wfΣ' hInj hp). }
    apply (VGClosHolds.CL_case_pred HS P Γ _ (case_predicate_context ci0.(ci_ind) md id p0) _ ci pars pr brs rho Ξ s s'
      (preturn p0) (tSort ps) es' Hc HΔ (typing_wf_local hp'));
      [rewrite Hpn, length_map, ElΔ; reflexivity
      |rewrite (PCUICCases.case_predicate_context_length_indices (ci := ci0) wf_pred'); discriminate
      |exact Ha0|exact Hrho|exact Hsc|exact Hfx|exact hs|exact hcs|rewrite ElΔ0; exact cpr|exact hp| | |exact Ees'| |].
    + rewrite (PCUICRenameTyp.case_predicate_context_eq conv_pctx'), (PCUICRenameTyp.case_predicate_context_eq conv_pctx).
      exact (subst_inst_case_predicate_context s' p0 Hcl).
    + rewrite ElΔ0. unfold map_predicate_k. cbn [preturn]. rewrite Nat.add_0_r. reflexivity.
    + rewrite ElΔ. unfold map_predicate_k. cbn [preturn]. rewrite Nat.add_0_r.
      pose proof (Ei := ValueTypedView.code_inst_at (k := #|pcontext p0|) (d := #|Ξ|) cpr l2). pose proof Hc as (Ed & _).
      rewrite Ees. unfold ValueTyped.tsd in Ei |- *. rewrite Ed in Ei |- *. exact Ei.
    + rewrite ElΔ. unfold map_predicate_k. cbn [preturn]. rewrite Nat.add_0_r.
      pose proof Hc as (Ed & _). rewrite <- Ed.
      apply ValueTyped.lv_trans_subst; [exact hls|]. rewrite l2. exact (proj1 (proj2 cpr)).
  - rewrite length_map, Hlb. symmetry. apply length_map.
  - intros i names b br cdecl hn hn0 hcd.
    rewrite nth_error_map in hn. destruct (nth_error brs i) as [[ctx bc]|] eqn:hk; [|discriminate].
    cbn in hn. injection hn as <- <-.
    rewrite nth_error_map in hn0.
    destruct (nth_error brs0 i) as [br0|] eqn:hk0; [|discriminate]. cbn in hn0. injection hn0 as <-.
    pose proof (Hnm _ _ _ _ hk hk0) as En.
    destruct (ValueTypedRowsIota.code_case_branch _ _ _ hcode hk) as (br0' & hk0' & cbr).
    rewrite hk0 in hk0'. injection hk0' as <-.
    split; [exact En|].
    destruct (ValueTypedRowsIota.case_branch_facts wfΣ' ht0 hk0) as [[A0 hbody0] hcl0].
    assert (hk1 : nth_error (map_branches_k (subst s') Datatypes.id 0 brs0) i = Some (map_branch_k (subst s') Datatypes.id 0 br0))
      by (rewrite nth_error_map, hk0; reflexivity).
    destruct hb' as [_ hbt'].
    destruct (All2i_nth_error_r _ _ _ _ _ _ hbt' hk1) as [cd [hcd' [alpha' [_ [hbody' _]]]]].
    cbn in hcd'. rewrite hcd in hcd'. injection hcd' as <-.
    rewrite PCUICCases.case_branch_type_fst in hbody'.
    match goal with |- assumptions ?D -> _ => set (Δ := D) in * end.
    intros HΔ. pose proof (wΔ := typing_wf_local hbody').
    assert (EΔ : Δ = subst_context s' 0 (inst_case_branch_context p0 br0)).
    { unfold Δ. rewrite (PCUICRenameTyp.case_branch_context_eq alpha').
      exact (ValueTypedRowsIota.IotaPcuic.subst_inst_case_branch_context s' p0 br0 hcl0). }
    assert (ElΔ : #|Δ| = #|bcontext br0|) by (rewrite EΔ, subst_context_length; apply PCUICCases.inst_case_branch_context_length).
    assert (Elc : #|ctx| = #|bcontext br0|) by (apply (f_equal (@length _)) in En; rewrite !length_map in En; exact En).
    pose proof (proj1 (forallb_forall _ _) Hcbrs _ (nth_error_In _ _ hk)) as Hcb.
    pose proof (proj1 (forallb_forall _ _) Hfbrs _ (nth_error_In _ _ hk)) as Hfb.
    cbn beta in Hcb, Hfb. apply andb_prop in Hcb as [_ Hcb]. apply andb_prop in Hfb as [_ Hfb].
    cbn [fst snd] in Hcb, Hfb. rewrite Elc in Hcb.
    destruct (Nat.eq_dec #|bcontext br0| 0) as [E0|E0].
    + rewrite Elc, E0.
      assert (E0' : inst_case_branch_context p0 br0 = []).
      { apply length_zero_iff_nil. rewrite PCUICCases.inst_case_branch_context_length. exact E0. }
      rewrite E0' in hbody0. rewrite E0 in cbr, Hcb.
      apply (VGClosHolds.CL_susp HS P Γ Δ _ bc rho es' Ξ s (bbody br0) A0
        (Hc, (HΔ, (wΔ, (_; hbody')))) (eq_trans ElΔ E0) Hrho Hcb Hfb hs cbr hbody0); [| exact Ees' | |].
      * exists (subst0 s A0). cbn [bbody map_branch_k]. rewrite E0.
        exact (ValueTypedSubst.csub_conv wfΣ' hInj hcs _ _ hbody0).
      * cbn [bbody map_branch_k]. rewrite E0.
        pose proof (Ei := ValueTypedView.code_inst_at (k := 0) (d := #|Ξ|) cbr l2). pose proof Hc as (Ed & _).
        rewrite Ees. unfold ValueTyped.tsd in Ei |- *. rewrite Ed in Ei |- *. exact Ei.
      * cbn [bbody map_branch_k]. rewrite E0.
        pose proof Hc as (Ed & _). rewrite <- Ed.
        apply ValueTyped.lv_trans_subst; [exact hls|]. rewrite l2. exact (proj1 (proj2 cbr)).
    + rewrite Elc, <- ElΔ. rewrite <- ElΔ in Hcb.
      assert (El0 : #|inst_case_branch_context p0 br0| = #|bcontext br0|) by apply PCUICCases.inst_case_branch_context_length.
      apply (VGClosHolds.CL_vclos HS P Γ Δ (inst_case_branch_context p0 br0) _ bc rho Ξ s s' (bbody br0) A0 es'
        Hc HΔ wΔ); [rewrite ElΔ; exact E0|exact Hrho|exact Hcb|exact Hfb|exact hs|exact hcs
        |rewrite El0; exact cbr|exact hbody0|exact EΔ| |exact Ees'| |].
      * cbn [bbody map_branch_k]. rewrite El0, Nat.add_0_r. reflexivity.
      * cbn [bbody map_branch_k]. rewrite ElΔ, Nat.add_0_r.
        pose proof (Ei := ValueTypedView.code_inst_at (k := #|bcontext br0|) (d := #|Ξ|) cbr l2). pose proof Hc as (Ed & _).
        rewrite Ees. unfold ValueTyped.tsd in Ei |- *. rewrite Ed in Ei |- *. exact Ei.
      * cbn [bbody map_branch_k]. rewrite ElΔ, Nat.add_0_r.
        pose proof Hc as (Ed & _). rewrite <- Ed.
        apply ValueTyped.lv_trans_subst; [exact hls|]. rewrite l2. exact (proj1 (proj2 cbr)).
Qed.

Lemma vh_switch ci pars pr w brs rho args : VH w -> VH (Taccu (TAswitch ci pars pr w brs rho) args).
Proof.
  intros IH r1 B h acc t Hw _ D _.
  destruct (rb_ty h Hw) as [(hty & _)].
  nc h. rewrite <- e1 in D, hty. clear e1 e2 e3 h.
  revert D hty ncm. remember (Taccu (TAswitch ci pars pr w brs rho) args) as w0 eqn:Ew in *.
  destruct h'; intros D hty ncm; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  rename v into ha, v0 into hsp, t0 into htsp.
  change (vframes_of Σ declarations P Γ (mkApps (ValueTypedReadback.rba ha) (ValueTypedReadback.rbsp hsp)) acc t) in D.
  change (Σ ;;; Γ |- mkApps (ValueTypedReadback.rba ha) (ValueTypedReadback.rbsp hsp) : B) in hty.
  assert (Hargs : Forall (vtwf P) args) by (inversion Hw; assumption).
  assert (Hw0 : vtwf P (Taccu (TAswitch ci pars pr w brs rho) [])) by (inversion Hw; constructor; [assumption|constructor]).
  inversion Hw as [| | | | | |? ? Ha _]; subst.
  inversion Ha as [| | | | | |? ? ? ? ? ? Hw1 Hw2 _ Hrho Hsc Hfx|]; subst.
  pose proof (frame_app (hold_spine hsp Hargs) D) as D'.
  destruct (PCUICAnnotatedSpine.annotated_mkApps_head hty) as [B' hB'].
  destruct (PCUICAnnotatedSpine.annotated_mkApps_head htsp) as [A0 hA0].
  pose proof (Hh := hold_rb (ValueTyped.vty_accu _ _ _ _ _ _ [] _ [] A0 ha (ValueTyped.vsp_nil _ _ _ _ _) hA0) Hw0).
  revert D D' hty hB' Hh. remember (TAswitch ci pars pr w brs rho) as a0 eqn:Ea in *. destruct ha; try discriminate Ea.
  intros Dk Dk' hty0 hB0 Hh0. injection Ea; intros; subst.
  rename v0 into hs, v1 into hv, t1 into ht0, c0 into hcode.
  destruct (ValueTypedRowsCase.code_case_sub (vp_decls P) (vtbd P) (vL P) hcode) as (ci0 & p0 & c0 & brs0 & -> & _).
  set (s' := ValueTypedReadback.rbs hs) in *.
  set (x := tCase ci0 (map_predicate_k id (subst s') 0 p0) (rb hv) (map_branches_k (subst s') id 0 brs0)).
  change (vframes_of Σ declarations P Γ x (cons_app args acc) t) in Dk'.
  change (Σ ;;; Γ |- x : B') in hB0.
  change (holds (Taccu (TAswitch ci pars pr w brs rho) []) x) in Hh0.
  destruct (switch_vcase hs ci pars pr c brs ci0 p0 c0 brs0 T (rb hv) B' Hrho Hsc Hfx hcode ht0 hB0)
    as [(md & id & pv & pinvs & hd & Ef & hvc)].
  cbn [vspine vhead_val]. destruct (VGView.frozen P ci).
  - (* frozen: the stuck case is the head *)
    cbn [fst snd]. unfold case_head. rewrite Ef. constructor.
    exact (vvo_head _ _ _ _ _ x B' _ _ _ (vho_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hvc (hold_rb hv Hw1)) hB0 Hh0 Dk').
  - (* not frozen: descend into the scrutinee, the case as a frame *)
    rewrite Ef.
    exact (IH _ _ hv _ t Hw1 Hw2 (vfr_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hvc Dk') I).
Qed.

Lemma vh_prod na vA vB : VH (Tprod na vA vB).
Proof.
  pose proof HS as (wfΣ' & hInj & _).
  intros r B h acc t Hw _ D _. pose proof (hold_rb h Hw) as Hh. destruct (rb_ty h Hw) as [(hrb & _)].
  nc h. rewrite <- e1 in D, Hh, hrb. clear e1 e2 e3 h.
  revert D ncm Hh hrb. remember (Tprod na vA vB) as w eqn:Ew in *.
  destruct h'; intros D ncm Hh hrb; try discriminate Ew; try destruct ncm; injection Ew; intros; subst.
  rename t0 into htp, c into hcp, c0 into hcv, v into hs, B0 into Bc, B1 into B0.
  match goal with D : vframes_of _ _ _ _ (rb ?hh) _ _ |- _ =>
    assert (Erb : rb hh = tProd na sA sB (rb h') (subst (ValueTypedReadback.rbs hs) 1 B0)) by reflexivity;
    rewrite Erb in D, Hh, hrb; clear Erb end.
  pose proof (Hw' := ILLazyInv.ktwf_rel _ _ _ _ _ _ (ILRed.ired_nb_ired _ _ _) _ Hw).
  inversion Hw as [| | | | |? ? ? ? HwA Hwc|]; subst.
  inversion Hw' as [| | | | |? ? ? ? HwA' Hwc'|]; subst.
  inversion Hwc' as [? ? Hrho' _ _ _| | | | | |]; subst.
  destruct (LazyEngineProofs.trbw_total _ _ _ _ _ _ Hwc') as [x hx].
  rewrite LazyReadbackFacts.trbw_clos in hx. destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees'; [|discriminate].
  destruct (ValueTypedReadback.vtys_rb wfΣ' hInj _ _ _ _ _ hs Hrho' es' Ees') as [(Ees & hcs & hls)].
  set (s' := ValueTypedReadback.rbs hs) in *.
  destruct (ValueTypedSubst.csub_length hcs) as [l1 l2].
  destruct (ValueTypedRowsEval.code_prod_sub _ _ _ hcp) as (sA' & sB' & A1 & B2 & E & cA0 & cB).
  injection E; intros; subst.
  destruct (inversion_tProd (wfΣ := wfΣ') htp) as [hA0 hB0]. pose proof (unlift_TypUniv hA0) as hA0'. cbn in hA0'.
  assert (Ha0 : tnest_arity Bc = 0).
  { destruct Bc as [| | |nb Ab bb| | | | | | | |]; try reflexivity. exfalso.
    destruct (ValueTypedRowsEval.code_lam_sub _ _ _ cB) as (? & ? & ? & ? & ? & -> & _). exact (lambda_not_sort wfΣ' hInj hB0). }
  destruct (rb_ty h' HwA) as [(hAr & cr)].
  pose proof (ca := ValueTypedSubst.csub_conv wfΣ' hInj hcs _ _ hA0'). cbn in ca.
  pose proof (cv := ValueTypedSubst.conv_trans wfΣ' (ValueTypedSubst.conv_sym cr)
    (ValueTypedSubst.conv_trans wfΣ' (ValueTypedSubst.conv_sym hcv) ca)).
  pose proof (hAs := ValueTypedSubst.conv_r wfΣ' ca).
  pose proof (J := ValueTypedSubst.wf_local_vass_inv (typing_wf_local hB0)).
  destruct J as [hu [s0 [hty [es hr]]]].
  constructor. eapply vvo_head; [|exact hrb|exact Hh|exact D].
  apply vho_prod; [exact (hold_rb h' HwA)|].
  cbn in es. subst s0.
  set (Δc := [vass na sA' (subst0 s' A1)]).
  assert (wΔc : wf_local Σ (Γ ,,, Δc)) by (apply localenv_cons_abs; [exact wΓ|exact (tt, (sA'; (hAs, conj eq_refl hr)))]).
  assert (wΔ' : wf_local Σ (Γ ,,, [vass na sA' (rb h')]))
    by (apply localenv_cons_abs; [exact wΓ|exact (tt, (sA'; (hAr, conj eq_refl hr)))]).
  assert (cc : conv_ctx Σ (Γ ,,, [vass na sA' (rb h')]) (Γ ,,, Δc)).
  { constructor; [exact (cumul_ctx_pb_refl wΓ)|]. eapply all_decls_alpha_vass; [reflexivity|apply compare_sort_refl|].
    split; [exact cv|exact hAs]. }
  apply (VGClosHolds.vholds_clos_cc HS P Γ _ Δc _ _ Hc); [repeat constructor|repeat constructor|exact wΔc|exact wΔ'|exact cc|].
  apply (VGClosHolds.CL_prod_cod HS P Γ Δc [vass na sA' A1] (subst s' 1 B2) na A Bc rho Δ s s' B2 (tSort sB') (map (ValueTyped.tsd (vp_decls P) (vtbd P) Γ 0) s') Hc);
    [repeat constructor|exact wΔc|reflexivity|exact Ha0|exact Hwc|exact hs|exact hcs|exact cB|exact hB0|reflexivity|reflexivity|exact Ees'| |].
  - pose proof (Ei := ValueTypedView.code_inst_at (k := 1) (d := #|Δ|) cB l2). pose proof Hc as (Ed & _).
    unfold ValueTyped.tsd in Ei |- *. rewrite Ed in Ei |- *. exact Ei.
  - pose proof Hc as (Ed & _). rewrite <- Ed.
    apply ValueTyped.lv_trans_subst; [exact hls|]. rewrite l2. exact (proj1 (proj2 cB)).
Qed.

Lemma vh_thunk o th : VH (Tthunk o th).
Proof. intros r B h acc t Hw Ht. discriminate Ht. Qed.

Lemma vh_bot : VH Tbot.
Proof. intros r B h acc t Hw. exfalso. inversion Hw. Qed.

Fixpoint vh_all (w : tvalue) {struct w} : VH w :=
  match w with
  | Taccu a args =>
      match a with
      | TAid g => vh_id g args
      | TActor c => vh_actor c args
      | TAclos v => vh_aclos v args
      | TAlet na d A b rho => vh_alet na d A b rho args
      | TAfix r fp => vh_afix r fp args (vh_all r)
      | TAproj p v => vh_proj p v args (vh_all v)
      | TAswitch ci pars pr v brs rho => vh_switch ci pars pr v brs rho args (vh_all v)
      | TAapp v => vh_aapp v args
      end
  | Tclos c rho => vh_clos c rho
  | Tpap f args skip => vh_pap f args skip
  | Tfix mfix rho i => vh_fix mfix rho i
  | Tthunk o th => vh_thunk o th
  | Tblock c np bt prho fs => vh_block c np bt prho fs
  | Tprod na vA vB => vh_prod na vA vB
  | Tbot => vh_bot
  end.

End Core.

(** ** 4. The top level *)

Section Top2.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).

(** [view_holds] (the spec's clause over the mirror inductives), for every δ. *)
Theorem view_holds_c n P Γ v t h K :
  vholds Σ declarations P Γ v t -> VGWhnf.vwhnfc n P v = Some v -> vview P v = (h, K) ->
  ∥ vview_of Σ declarations P Γ t h K (VGSteps.vhead_val P v) ∥ /\
  VGWhnf.vwhnfc n P (VGSteps.vhead_val P v) = Some (VGSteps.vhead_val P v).
Proof.
  intros Hh E Hv. split; [|exact (VGHeadFixed.vhead_fixed_c HS n P Γ t v Hh E)].
  pose proof HS as (wfΣ' & hInj & _).
  pose proof (VGView.whnf_fixed_not_thunk (VGWhnf.vwhnfc_fixed HS n P Γ t v Hh E)) as Hnt.
  destruct Hh as (Hc & Hw & [(r & B & hv & Et)] & _).
  destruct (ValueTypedReadback.trbw_rb wfΣ' hInj _ _ _ _ _ hv (vtwf_twf P v Hw)) as [(_ & ht & _)].
  pose proof (typing_wf_local ht) as wΓ.
  unfold vview in Hv. subst t.
  replace h with (fst (vspine P v [])) by (rewrite Hv; reflexivity).
  replace K with (snd (vspine P v [])) by (rewrite Hv; reflexivity).
  exact (vh_all HS P Γ Hc wΓ v r B hv [] _ Hw Hnt (vfr_nil _ _ _ _ _) I).
Qed.

End Top2.
