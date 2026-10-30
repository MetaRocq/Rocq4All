(* Distributed under the terms of the MIT license. *)
(** * VGRename.v — M-a at δ off: [red1a] in the body-stripped environment under renaming (WP-V2 §15, R1-nb)

    [Red1aRename]'s [Section Rename] with the two roles of [Σ] split: [Σ]
    types the term ([wf Σ]); [Σk] reduces it.  [Σk] owes [Σ] its
    inductives ([hind]) and closed constant bodies ([hcst]).  The
    reduction context is decoupled from the typing context: [Pren Γ t u]
    quantifies over EVERY typing context [Γt] of [t], since the typing is
    used only for subterm typing and the case facts, and the one rule that
    reads the reduction context ([ra_rel]) needs only the renaming premise
    on it.  Instance: [Σk := nb Σ] (no constant bodies: [hcst] vacuous),
    reduction context [nbc Γ]: [red1a_lift0_nb], [reds_lift_nb]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec
  PCUICLiftSubst PCUICSigmaCalculus PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICTelescopeWf PCUICOnFreeVars PCUICOnOne PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Syntax Require Import PCUICRenameDef.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICWeakeningConv PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICClosedTyp.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
From MetaRocq.LazyLegacy Require TemplateConversionFoundationsFuel.
Import TemplateConversionFoundations.TemplateConversionCase.
From MetaRocq.Lazy Require EngineSpec ValueRep Normalization.
From MetaRocq.Lazy Require Import OriginTyped VGNbDefs.
From Stdlib Require Import ssrbool.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Rename2.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (Σk : global_env_ext).

(** What the reduction environment [Σk] owes the typing environment [Σ]. *)
Context (hind : forall ind mdecl idecl, declared_inductive Σk ind mdecl idecl -> declared_inductive Σ ind mdecl idecl)
        (hcst : forall c decl body, declared_constant Σk c decl -> decl.(cst_body) = Some body -> closed body).

Abbreviation red1a := EngineSpec.red1a.

Definition ren_ok (Γ Δ : context) (f : nat -> nat) : Type := urenaming xpredT Γ Δ f.

Lemma shiftnP_xpredT k : shiftnP k xpredT ≐1 xpredT.
Proof. intros i. unfold shiftnP. now rewrite orb_true_r. Qed.

Lemma ren_vass {Γ Δ f} na s A : ren_ok Γ Δ f ->
  ren_ok (Γ ,, vass na s A) (Δ ,, vass na s (rename f A)) (shiftn 1 f).
Proof. intros h. eapply urenaming_ext; [apply shiftnP_xpredT|reflexivity|exact (urenaming_vass _ _ _ _ _ _ _ h)]. Qed.

Lemma ren_vdef {Γ Δ f} na s b B : ren_ok Γ Δ f ->
  ren_ok (Γ ,, vdef na s b B) (Δ ,, vdef na s (rename f b) (rename f B)) (shiftn 1 f).
Proof. intros h. eapply urenaming_ext; [apply shiftnP_xpredT|reflexivity|exact (urenaming_vdef _ _ _ _ _ _ _ _ h)]. Qed.

Lemma ren_ctx {Γ Δ f} Ξ : ren_ok Γ Δ f ->
  ren_ok (Γ ,,, Ξ) (Δ ,,, rename_context f Ξ) (shiftn #|Ξ| f).
Proof. intros h. eapply urenaming_ext; [apply shiftnP_xpredT|reflexivity|exact (urenaming_context _ _ _ _ _ h)]. Qed.

Definition Pren (Γ : context) (t u : term) : Type :=
  forall Γt T Δ f, typing Σ Γt t T -> ren_ok Γ Δ f -> red1a Σk Δ (rename f t) (rename f u).

Abbreviation RPr := (fun Γ x y => red1a Σk Γ x y × Pren Γ x y).

(** Typed members of a typed argument walk. *)
Lemma ctx_inst_typed {Γ l Ξ} : ctx_inst (typing Σ) Γ l Ξ -> All (fun x => ∑ T, typing Σ Γ x T) l.
Proof.
  induction 1 as [|na s t i inst Δ hi hinst ih|na s b t inst Δ hinst ih].
  - constructor.
  - constructor; [eexists; exact hi|exact ih].
  - exact ih.
Qed.

Lemma OnOne2_ren {Γt Γ Δ f l l'} : All (fun x => ∑ T, typing Σ Γt x T) l -> OnOne2 (RPr Γ) l l' -> ren_ok Γ Δ f ->
  OnOne2 (red1a Σk Δ) (map (rename f) l) (map (rename f) l').
Proof.
  intros ha o hf. induction o as [x x' tl [_ ih]|x tl tl' o IH].
  - inversion ha as [|? ? [T hx] _]; subst. constructor. exact (ih _ _ _ _ hx hf).
  - inversion ha; subst. constructor. exact (IH X0).
Qed.

(** *** Head rules *)

Lemma r_beta Γ na sA sB A B na' sA' sB' A' B' t a :
  Pren Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a}).
Proof. intros Γt T Δ f _ _. cbn [rename]. rewrite rename_subst10. apply EngineSpec.ra_beta. Qed.

Lemma r_zeta Γ na sA a A t B : Pren Γ (tLetIn na sA a A t B) (t {0 := a}).
Proof. intros Γt T Δ f _ _. cbn [rename]. rewrite rename_subst10. apply EngineSpec.ra_zeta. Qed.

Lemma r_rel Γ i decl body :
  nth_error Γ i = Some decl -> decl.(decl_body) = Some body -> Pren Γ (tRel i) (lift0 (S i) body).
Proof.
  intros hnth hbody Γt T Δ f _ hf.
  destruct (hf i decl eq_refl hnth) as [decl' [e' [eqann [hr hbo]]]].
  rewrite hbody in hbo. cbn in hbo.
  destruct (decl_body decl') as [body'|] eqn:hdecl; cbn in hbo; [|discriminate].
  injection hbo as hb.
  assert (e2 : rename f (lift0 (S i) body) = lift0 (S (f i)) body').
  { rewrite lift0_rename, rename_compose. rewrite (lift0_rename (S (f i)) body'). exact hb. }
  cbn [rename]. rewrite e2. eapply EngineSpec.ra_rel; eassumption.
Qed.

Lemma r_delta Γ c decl body u :
  declared_constant Σk c decl -> decl.(cst_body) = Some body -> Pren Γ (tConst c u) body@[u].
Proof.
  intros hd hb Γt T Δ f _ _.
  assert (ebo : rename f body@[u] = body@[u]).
  { rewrite rename_subst_instance. f_equal. apply rename_closed.
    eapply hcst; eassumption. }
  cbn [rename]. rewrite ebo. eapply EngineSpec.ra_delta; eassumption.
Qed.

Lemma r_fix Γ mfix idx args narg fn arg :
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg -> isSortRel arg.(aa_sdom) Relevant ->
  Pren Γ (mkApps (tFix mfix idx) args) (mkApps fn args).
Proof.
  intros hu hc hn hr Γt T Δ f _ _. rewrite !rename_mkApps. cbn [rename].
  eapply EngineSpec.ra_fix.
  - eapply rename_unfold_fix; exact hu.
  - rewrite map_aa_arg_rename. rewrite <- is_constructor_rename. exact hc.
  - rewrite nth_error_map, hn. reflexivity.
  - exact hr.
Qed.

Lemma r_cofix_proj Γ p u pars s mfix idx args narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  Pren Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) (tProj p u pars s (mkApps fn args)).
Proof.
  intros hu Γt T Δ f _ _. cbn [rename]. rewrite !rename_mkApps. cbn [rename].
  eapply EngineSpec.ra_cofix_proj. eapply rename_unfold_cofix; exact hu.
Qed.

Lemma r_proj Γ p u pars s u' args arg :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  Pren Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg.
Proof.
  intros hn Γt T Δ f _ _. cbn [rename]. apply EngineSpec.ra_proj. rewrite nth_error_map, hn. reflexivity.
Qed.

(** *** Congruences without binders *)

Lemma r_prod_l Γ na sA sB A A' B :
  red1a Σk Γ A A' -> Pren Γ A A' -> Pren Γ (tProd na sA sB A B) (tProd na sA sB A' B).
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_prod_l.
  exact (ih _ _ _ _ (unlift_TypUniv (annotated_prod_decl ht)) hf).
Qed.

Lemma r_prod_r Γ na sA sB A B B' :
  red1a Σk (Γ ,, vass na sA A) B B' -> Pren (Γ ,, vass na sA A) B B' ->
  Pren Γ (tProd na sA sB A B) (tProd na sA sB A B').
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_prod_r.
  exact (ih _ _ _ _ (inversion_Prod_codom ht) (ren_vass na sA A hf)).
Qed.

Lemma r_lam_l Γ na sA sB A A' B t :
  red1a Σk Γ A A' -> Pren Γ A A' -> Pren Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t).
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_lam_l.
  exact (ih _ _ _ _ (unlift_TypUniv (fst (ComputationalSoundness.annotated_lambda_parts ht))) hf).
Qed.

Lemma r_lam_r Γ na sA sB A B t t' :
  red1a Σk (Γ ,, vass na sA A) t t' -> Pren (Γ ,, vass na sA A) t t' ->
  Pren Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t').
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_lam_r.
  exact (ih _ _ _ _ (snd (snd (ComputationalSoundness.annotated_lambda_parts ht))) (ren_vass na sA A hf)).
Qed.

Lemma r_let_d Γ na sA a a' A t B :
  red1a Σk Γ a a' -> Pren Γ a a' -> Pren Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B).
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_let_d.
  exact (ih _ _ _ _ (unlift_TermTyp (fst (annotated_let_body ht))) hf).
Qed.

Lemma r_let_ty Γ na sA a A A' t B :
  red1a Σk Γ A A' -> Pren Γ A A' -> Pren Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B).
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_let_ty.
  exact (ih _ _ _ _ (unlift_TypUniv (fst (annotated_let_body ht))) hf).
Qed.

Lemma r_let_b Γ na sA a A t t' B :
  red1a Σk (Γ ,, vdef na sA a A) t t' -> Pren (Γ ,, vdef na sA a A) t t' ->
  Pren Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B).
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_let_b.
  exact (ih _ _ _ _ (snd (annotated_let_body ht)) (ren_vdef na sA a A hf)).
Qed.

Lemma r_app_l Γ na sA sB A B f0 f0' a :
  red1a Σk Γ f0 f0' -> Pren Γ f0 f0' -> Pren Γ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0' a).
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_app_l.
  exact (ih _ _ _ _ (annotated_app_head ht) hf).
Qed.

Lemma r_app_r Γ na sA sB A B f0 a a' :
  red1a Σk Γ a a' -> Pren Γ a a' -> Pren Γ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0 a').
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_app_r.
  exact (ih _ _ _ _ (annotated_app_argument ht) hf).
Qed.

Lemma r_ind_arg Γ ind u args args' :
  OnOne2 (RPr Γ) args args' -> Pren Γ (tInd ind u args) (tInd ind u args').
Proof.
  intros o Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_ind_arg.
  destruct (inversion_tInd ht) as [md [id [_ [_ [_ hi]]]]].
  exact (OnOne2_ren (ctx_inst_typed hi) o hf).
Qed.

Lemma r_construct_arg Γ ind k u args args' :
  OnOne2 (RPr Γ) args args' -> Pren Γ (tConstruct ind k u args) (tConstruct ind k u args').
Proof.
  intros o Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_construct_arg.
  destruct (inversion_tConstruct ht) as [md [id [cd [_ [_ [_ hi]]]]]].
  exact (OnOne2_ren (ctx_inst_typed hi) o hf).
Qed.

Lemma r_proj_c Γ p u pars s c c' :
  red1a Σk Γ c c' -> Pren Γ c c' -> Pren Γ (tProj p u pars s c) (tProj p u pars s c').
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_proj_c.
  destruct (inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  exact (ih _ _ _ _ hc hf).
Qed.

Lemma r_case_scr Γ ci p c c' brs :
  red1a Σk Γ c c' -> Pren Γ c c' -> Pren Γ (tCase ci p c brs) (tCase ci p c' brs).
Proof.
  intros _ ih Γt T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_case_scr.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  exact (ih _ _ _ _ hc hf).
Qed.

(** *** Case nodes *)

Lemma r_case_par Γ ci p params' c brs :
  OnOne2 (RPr Γ) p.(pparams) params' ->
  Pren Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).
Proof.
  intros o Γt T Δ f ht hf.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (template_case_parameters wfΣ hd hs) as pw.
  exact (EngineSpec.ra_case_par Σk Δ ci (rename_predicate f p) (map (rename f) params') (rename f c)
    (map (rename_branch f) brs) (OnOne2_ren (ctx_inst_typed pw) o hf)).
Qed.

Lemma r_case_ind Γ ci p indices' c brs :
  OnOne2 (RPr Γ) p.(pindices) indices' ->
  Pren Γ (tCase ci p c brs)
    (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                 puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs).
Proof.
  intros o Γt T Δ f ht hf.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct hs as [_ _ _ _ _ _ _ ind_inst _ _ _ _].
  pose proof (snd (All_app (ctx_inst_typed ind_inst))) as hi.
  exact (EngineSpec.ra_case_ind Σk Δ ci (rename_predicate f p) (map (rename f) indices') (rename f c)
    (map (rename_branch f) brs) (OnOne2_ren hi o hf)).
Qed.

Lemma r_case_ret Γ ci mdecl idecl p ret' c brs :
  declared_inductive Σk ci.(ci_ind) mdecl idecl ->
  red1a Σk (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  Pren (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  Pren Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs).
Proof.
  intros hd0 _ ih Γt T Δ f ht hf.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd (hind _ _ _ hd0)) as [-> ->].
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  pose proof (ih _ _ _ _ hp (ren_ctx _ hf)) as r.
  rewrite (rename_case_predicate_context (Σ := Σ) (wfΣ := wfΣ) (f := f) (hind _ _ _ hd0) wfp) in r.
  rewrite (case_predicate_context_length (ci := ci) wfp) in r.
  exact (EngineSpec.ra_case_ret Σk Δ ci mdecl idecl (rename_predicate f p) (rename (shiftn #|p.(pcontext)| f) ret')
    (rename f c) (map (rename_branch f) brs) hd0 r).
Qed.

Lemma wf_branches_nth {idecl brs i cdecl br} : wf_branches idecl brs ->
  nth_error idecl.(ind_ctors) i = Some cdecl -> nth_error brs i = Some br -> wf_branch cdecl br.
Proof.
  unfold wf_branches. intros h. revert i. induction h as [|x y l l' hxy _ IH]; intros [|i]; cbn; try discriminate.
  - intros E1 E2. injection E1 as <-. injection E2 as <-. exact hxy.
  - apply IH.
Qed.

Lemma r_case_br Γ ci mdecl idecl p c brs i br cdecl b' :
  declared_inductive Σk ci.(ci_ind) mdecl idecl ->
  nth_error brs i = Some br ->
  nth_error idecl.(ind_ctors) i = Some cdecl ->
  red1a Σk (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody) b' ->
  Pren (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody) b' ->
  Pren Γ (tCase ci p c brs)
    (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs)).
Proof.
  intros hd0 hbr hcd _ ih Γt T Δ f ht hf.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd (hind _ _ _ hd0)) as [-> ->].
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  destruct hb as [wfb hbt].
  destruct (All2i_nth_error hbt hcd hbr) as [he [hw [hbody hty]]].
  rewrite case_branch_type_fst in hbody.
  pose proof (wf_branches_nth wfb hcd hbr) as wfbr.
  assert (declc : declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl) by (split; [exact (hind _ _ _ hd0)|assumption]).
  pose proof (ih _ _ _ _ hbody (ren_ctx _ hf)) as r.
  rewrite (rename_case_branch_context_gen _ _ _ _ _ _ (declared_inductive_closed_params (hind _ _ _ hd0))) in r.
  2:{ unfold forget_types. rewrite length_map. exact (wf_branch_length wfbr). }
  2:{ rewrite (wf_predicate_length_pars wfp). exact (declared_minductive_ind_npars (proj1 (hind _ _ _ hd0))). }
  rewrite (rename_closed_constructor_body mdecl cdecl f (declared_constructor_closed declc)) in r.
  rewrite (case_branch_context_length wfbr) in r.
  cbn [rename].
  match goal with |- red1a _ _ _ (tCase _ _ _ ?l) =>
    replace l with (firstn i (map (rename_branch f) brs) ++ rename_branch f {| bcontext := br.(bcontext); bbody := b' |}
                      :: skipn (S i) (map (rename_branch f) brs)) end.
  2:{ rewrite List.map_app. cbn [List.map]. rewrite List.firstn_map, List.skipn_map. reflexivity. }
  exact (EngineSpec.ra_case_br Σk Δ ci mdecl idecl (rename_predicate f p) (rename f c) (map (rename_branch f) brs) i
    (rename_branch f br) cdecl (rename (shiftn #|br.(bcontext)| f) b') hd0
    ltac:(rewrite nth_error_map, hbr; reflexivity) hcd r).
Qed.

Lemma r_iota Γ ci mdecl idecl c u args p brs br :
  declared_inductive Σk ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  Pren Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs) (iota_red ci.(ci_npar) p args br).
Proof.
  intros hd0 hrel hbr hlen Γt T Δ f ht hf.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd (hind _ _ _ hd0)) as [-> ->].
  pose proof (type_is_open_term (wfΣ := wfΣ) hc) as hop. cbn in hop. rewrite forallb_app in hop.
  apply andb_prop in hop as [hpars _].
  destruct (case_open_facts_typing (wfΣ := wfΣ) (wf_local_closed_context (typing_wf_local hc)) (hind _ _ _ hd0) hp hs hb hpars)
    as [_ _ hbrsf _ _].
  pose proof (nth_error_all hbr hbrsf) as hb1. apply andb_prop in hb1 as [hbctx _].
  assert (hclbctx : closedn_ctx #|p.(pparams)| br.(bcontext)).
  { rewrite closedn_ctx_on_free_vars. rewrite test_context_k_closed_on_free_vars_ctx in hbctx. exact hbctx. }
  assert (hskip : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext))
    by (rewrite length_skipn, hlen; lia).
  cbn [rename]. rewrite (rename_iota_red f p ci.(ci_npar) args br hskip hclbctx).
  eapply EngineSpec.ra_iota; [exact hd0|exact hrel| |].
  - rewrite List.nth_error_map, hbr. reflexivity.
  - rewrite length_map. exact hlen.
Qed.

(** *** (Co)fixpoint blocks *)

Definition ren_mfix (f : nat -> nat) (mfix : mfixpoint) : mfixpoint :=
  map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix.

Lemma OnOne2_ren_ty {Γt Γ Δ f mfix mfix'} :
  All (on_def_type (lift_typing1 (typing Σ)) Γt) mfix ->
  OnOne2 (fixdef_step RPr Γ) mfix mfix' -> ren_ok Γ Δ f -> forall n,
  OnOne2 (fun d d' => red1a Σk Δ d.(dtype) d'.(dtype) ×
      ((d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg))))
    (map (map_def (rename f) (rename (shiftn n f))) mfix) (map (map_def (rename f) (rename (shiftn n f))) mfix').
Proof.
  intros ha o hf n. induction o as [d d' tl [[_ ih] e]|d tl tl' o IH].
  - inversion ha as [|? ? hd _]; subst. constructor. cbn.
    split; [exact (ih _ _ _ _ (unlift_TypUniv hd) hf)|].
    destruct d, d'; cbn in e |- *. injection e as -> -> -> ->. reflexivity.
  - inversion ha; subst. constructor. exact (IH X0).
Qed.

Lemma OnOne2_ren_body {Γt Γ Δ f mfix0 mfix mfix'} :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix0) Γt) mfix ->
  OnOne2 (fixbody_step RPr Γ mfix0) mfix mfix' ->
  ren_ok (Γ ,,, fix_context mfix0) (Δ ,,, rename_context f (fix_context mfix0)) (shiftn #|mfix0| f) ->
  OnOne2 (fun d d' => red1a Σk (Δ ,,, rename_context f (fix_context mfix0)) d.(dbody) d'.(dbody) ×
      ((d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg))))
    (map (map_def (rename f) (rename (shiftn #|mfix0| f))) mfix)
    (map (map_def (rename f) (rename (shiftn #|mfix0| f))) mfix').
Proof.
  intros ha o hf. induction o as [d d' tl [[_ ih] e]|d tl tl' o IH].
  - inversion ha as [|? ? hd _]; subst. constructor. cbn.
    split; [exact (ih _ _ _ _ (unlift_TermTyp hd) hf)|].
    destruct d, d'; cbn in e |- *. injection e as -> -> -> ->. reflexivity.
  - inversion ha; subst. constructor. exact (IH X0).
Qed.

Lemma r_fix_ty Γ mfix mfix' idx :
  OnOne2 (fixdef_step RPr Γ) mfix mfix' -> Pren Γ (tFix mfix idx) (tFix mfix' idx).
Proof.
  intros o Γt T Δ f ht hf.
  destruct (inversion_tFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  cbn [rename]. rewrite <- (OnOne2_length o).
  apply EngineSpec.ra_fix_ty. exact (OnOne2_ren_ty htys o hf _).
Qed.

Lemma r_cofix_ty Γ mfix mfix' idx :
  OnOne2 (fixdef_step RPr Γ) mfix mfix' -> Pren Γ (tCoFix mfix idx) (tCoFix mfix' idx).
Proof.
  intros o Γt T Δ f ht hf.
  destruct (inversion_tCoFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  cbn [rename]. rewrite <- (OnOne2_length o).
  apply EngineSpec.ra_cofix_ty. exact (OnOne2_ren_ty htys o hf _).
Qed.

Lemma r_fix_body Γ mfix mfix' idx :
  OnOne2 (fixbody_step RPr Γ mfix) mfix mfix' -> Pren Γ (tFix mfix idx) (tFix mfix' idx).
Proof.
  intros o Γt T Δ f ht hf.
  destruct (inversion_tFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  pose proof (ren_ctx (fix_context mfix) hf) as hf'. rewrite fix_context_length in hf'.
  cbn [rename]. rewrite <- (OnOne2_length o).
  apply EngineSpec.ra_fix_body. rewrite rename_fix_context.
  exact (OnOne2_ren_body hbods o hf').
Qed.

Lemma r_cofix_body Γ mfix mfix' idx :
  OnOne2 (fixbody_step RPr Γ mfix) mfix mfix' -> Pren Γ (tCoFix mfix idx) (tCoFix mfix' idx).
Proof.
  intros o Γt T Δ f ht hf.
  destruct (inversion_tCoFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  pose proof (ren_ctx (fix_context mfix) hf) as hf'. rewrite fix_context_length in hf'.
  cbn [rename]. rewrite <- (OnOne2_length o).
  apply EngineSpec.ra_cofix_body. rewrite rename_fix_context.
  exact (OnOne2_ren_body hbods o hf').
Qed.

(** ** M-a *)

Theorem red1a_rename2 {Γ t u} : red1a Σk Γ t u -> Pren Γ t u.
Proof.
  intros r.
  refine (red1a_rect_nested Σk Pren r_beta r_zeta r_rel r_delta r_iota r_fix r_cofix_proj r_proj
    r_prod_l r_prod_r r_lam_l r_lam_r r_let_d r_let_ty r_let_b r_app_l r_app_r
    r_ind_arg r_construct_arg r_case_par r_case_ind r_case_ret r_case_scr r_case_br r_proj_c
    r_fix_ty r_fix_body r_cofix_ty r_cofix_body Γ t u r).
Qed.

(** Weakening of the reduction context by an arbitrary [Δ]; [t] typed in any [Γt]. *)
Corollary red1a_lift0_2 {Γt Γ Δ t u T} :
  typing Σ Γt t T -> red1a Σk Γ t u -> red1a Σk (Γ ,,, Δ) (lift0 #|Δ| t) (lift0 #|Δ| u).
Proof.
  intros ht r. rewrite !lift_rename.
  exact (red1a_rename2 r _ _ _ _ ht (weakening_renaming Γ [] Δ)).
Qed.

End Rename2.

(** ** The instance [Σk := nb Σ] *)

Section Nb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma in_nb {kn d} : In (kn, d) (declarations (nb Σ)) ->
  exists d0, d = nb_gd d0 /\ In (kn, d0) (declarations Σ).
Proof.
  cbn. intros h. apply in_map_iff in h.
  destruct h as [[kn' d0] [e hin]]. cbn in e. injection e as e1 e2. subst kn d.
  exists d0. split; [reflexivity|exact hin].
Qed.

Lemma declared_inductive_nb {ind mdecl idecl} :
  declared_inductive (nb Σ) ind mdecl idecl -> declared_inductive Σ ind mdecl idecl.
Proof.
  intros [hm hn]. split; [|exact hn].
  destruct (in_nb hm) as [[cb|md] [e hin]]; cbn in e; [discriminate|]. injection e as <-. exact hin.
Qed.

Lemma declared_constant_nb_body {c decl} : declared_constant (nb Σ) c decl -> decl.(cst_body) = None.
Proof.
  intros hc. destruct (in_nb hc) as [[cb|md] [e _]]; cbn in e; [|discriminate]. injection e as ->. reflexivity.
Qed.

Lemma nb_hcst c decl body : declared_constant (nb Σ) c decl -> decl.(cst_body) = Some body -> closed body.
Proof. intros hc hb. rewrite (declared_constant_nb_body hc) in hb. discriminate. Qed.

Lemma nbc_app Γ Δ : nbc (Γ ,,, Δ) = nbc Γ ,,, nbc Δ.
Proof. unfold nbc, app_context. apply map_app. Qed.

Lemma nbc_length Γ : #|nbc Γ| = #|Γ|.
Proof. unfold nbc. apply length_map. Qed.

Corollary red1a_lift0_nb {Γ Δ t u T} :
  typing Σ Γ t T -> EngineSpec.red1a (nb Σ) (nbc Γ) t u ->
  EngineSpec.red1a (nb Σ) (nbc (Γ ,,, Δ)) (lift0 #|Δ| t) (lift0 #|Δ| u).
Proof.
  intros ht r. rewrite nbc_app, <- (nbc_length Δ).
  exact (red1a_lift0_2 wfΣ (nb Σ) (@declared_inductive_nb) nb_hcst ht r).
Qed.

(** The chain version: intermediate terms are typed by subject reduction
    in [Σ], through the inclusion of δ-free steps ([incl], discharged by
    [VGNb.red1a_nb_incl]). *)
Context (hInj : PCUICNormalInjectivity.Property1 Σ)
  (incl : forall Γ t u, EngineSpec.red1a (nb Σ) (nbc Γ) t u -> EngineSpec.red1a Σ Γ t u).

Lemma reds_lift_nb {Γ Δ t u T} : typing Σ Γ t T ->
  ValueRep.reds_a (nb Σ) (nbc Γ) t u -> ValueRep.reds_a (nb Σ) (nbc (Γ ,,, Δ)) (lift0 #|Δ| t) (lift0 #|Δ| u).
Proof.
  intros ht rs. induction rs as [t|t u w r _ IH] in T, ht |- *; [apply ValueRep.rs_refl|].
  exact (ValueRep.rs_step _ _ _ (red1a_lift0_nb ht r) (IH _ (Normalization.red1a_typing wfΣ hInj ht (incl _ _ _ r)))).
Qed.

End Nb.
