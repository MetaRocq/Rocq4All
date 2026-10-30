(* Distributed under the terms of the MIT license. *)
(** * Red1aRename.v — M-a: [red1a] under renaming, hence under weakening

    [red1a_rename]: a [red1a] step of a TYPED term is a step after any
    renaming that respects the let bodies of the contexts
    ([urenaming xpredT]); [red1a_weaken] is its instance at the weakening
    renaming ([weakening_renaming]), for an ARBITRARY inserted context
    [Δ] (lets included), under an arbitrary context [Γ'].

    Why the typing premise: [red1a]'s rules carry no well-formedness of
    the case nodes, and [lift] leaves a branch's [bcontext] alone
    ([map_branches_k (lift n) id]); an ι-step on a branch whose let-bound
    [bcontext] mentions a free variable then does not commute with
    weakening.  Counterexample (any [Σ] with a relevant inductive whose
    constructor 0 has no argument, [ci_npar = 0]):
    [br := {| bcontext := [vdef na s (tRel 0) A]; bbody := tRel 0 |}],
    [t := tCase ci p (tConstruct ind 0 u []) [br]];
    [red1a Γ t (tRel 0)] by ι ([expand_lets] substitutes the let body),
    but [lift0 1 t] steps only to [tRel 0], never to [lift0 1 (tRel 0)].
    Typing makes the branch contexts closed ([case_open_facts_typing])
    and the predicates well formed, which is all the renaming lemmas
    ([rename_iota_red], [rename_case_predicate_context],
    [rename_case_branch_context_gen]) ask. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec
  PCUICLiftSubst PCUICSigmaCalculus PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICTelescopeWf PCUICOnFreeVars PCUICOnOne PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Syntax Require Import PCUICRenameDef.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICWeakeningConv PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICClosedTyp.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
From MetaRocq.LazyLegacy Require TemplateConversionFoundationsFuel.
Import TemplateConversionFoundations.TemplateConversionCase.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import OriginTyped.
From Stdlib Require Import ssrbool.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Rename.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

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
  forall T Δ f, typing Σ Γ t T -> ren_ok Γ Δ f -> red1a Σ Δ (rename f t) (rename f u).

Abbreviation RPr := (fun Γ x y => red1a Σ Γ x y × Pren Γ x y).

(** Typed members of a typed argument walk. *)
Lemma ctx_inst_typed {Γ l Ξ} : ctx_inst (typing Σ) Γ l Ξ -> All (fun x => ∑ T, typing Σ Γ x T) l.
Proof.
  induction 1 as [|na s t i inst Δ hi hinst ih|na s b t inst Δ hinst ih].
  - constructor.
  - constructor; [eexists; exact hi|exact ih].
  - exact ih.
Qed.

Lemma OnOne2_ren {Γ Δ f l l'} : All (fun x => ∑ T, typing Σ Γ x T) l -> OnOne2 (RPr Γ) l l' -> ren_ok Γ Δ f ->
  OnOne2 (red1a Σ Δ) (map (rename f) l) (map (rename f) l').
Proof.
  intros ha o hf. induction o as [x x' tl [_ ih]|x tl tl' o IH].
  - inversion ha as [|? ? [T hx] _]; subst. constructor. exact (ih _ _ _ hx hf).
  - inversion ha; subst. constructor. exact (IH X0).
Qed.

(** *** Head rules *)

Lemma r_beta Γ na sA sB A B na' sA' sB' A' B' t a :
  Pren Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a}).
Proof. intros T Δ f _ _. cbn [rename]. rewrite rename_subst10. apply EngineSpec.ra_beta. Qed.

Lemma r_zeta Γ na sA a A t B : Pren Γ (tLetIn na sA a A t B) (t {0 := a}).
Proof. intros T Δ f _ _. cbn [rename]. rewrite rename_subst10. apply EngineSpec.ra_zeta. Qed.

Lemma r_rel Γ i decl body :
  nth_error Γ i = Some decl -> decl.(decl_body) = Some body -> Pren Γ (tRel i) (lift0 (S i) body).
Proof.
  intros hnth hbody T Δ f _ hf.
  destruct (hf i decl eq_refl hnth) as [decl' [e' [eqann [hr hbo]]]].
  rewrite hbody in hbo. cbn in hbo.
  destruct (decl_body decl') as [body'|] eqn:hdecl; cbn in hbo; [|discriminate].
  injection hbo as hb.
  assert (e2 : rename f (lift0 (S i) body) = lift0 (S (f i)) body').
  { rewrite lift0_rename, rename_compose. rewrite (lift0_rename (S (f i)) body'). exact hb. }
  cbn [rename]. rewrite e2. eapply EngineSpec.ra_rel; eassumption.
Qed.

Lemma r_delta Γ c decl body u :
  declared_constant Σ c decl -> decl.(cst_body) = Some body -> Pren Γ (tConst c u) body@[u].
Proof.
  intros hd hb T Δ f _ _.
  assert (ebo : rename f body@[u] = body@[u]).
  { rewrite rename_subst_instance. f_equal. apply rename_closed.
    eapply declared_constant_closed_body; eassumption. }
  cbn [rename]. rewrite ebo. eapply EngineSpec.ra_delta; eassumption.
Qed.

Lemma r_fix Γ mfix idx args narg fn arg :
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg -> isSortRel arg.(aa_sdom) Relevant ->
  Pren Γ (mkApps (tFix mfix idx) args) (mkApps fn args).
Proof.
  intros hu hc hn hr T Δ f _ _. rewrite !rename_mkApps. cbn [rename].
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
  intros hu T Δ f _ _. cbn [rename]. rewrite !rename_mkApps. cbn [rename].
  eapply EngineSpec.ra_cofix_proj. eapply rename_unfold_cofix; exact hu.
Qed.

Lemma r_proj Γ p u pars s u' args arg :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  Pren Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg.
Proof.
  intros hn T Δ f _ _. cbn [rename]. apply EngineSpec.ra_proj. rewrite nth_error_map, hn. reflexivity.
Qed.

(** *** Congruences without binders *)

Lemma r_prod_l Γ na sA sB A A' B :
  red1a Σ Γ A A' -> Pren Γ A A' -> Pren Γ (tProd na sA sB A B) (tProd na sA sB A' B).
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_prod_l.
  exact (ih _ _ _ (unlift_TypUniv (annotated_prod_decl ht)) hf).
Qed.

Lemma r_prod_r Γ na sA sB A B B' :
  red1a Σ (Γ ,, vass na sA A) B B' -> Pren (Γ ,, vass na sA A) B B' ->
  Pren Γ (tProd na sA sB A B) (tProd na sA sB A B').
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_prod_r.
  exact (ih _ _ _ (inversion_Prod_codom ht) (ren_vass na sA A hf)).
Qed.

Lemma r_lam_l Γ na sA sB A A' B t :
  red1a Σ Γ A A' -> Pren Γ A A' -> Pren Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t).
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_lam_l.
  exact (ih _ _ _ (unlift_TypUniv (fst (ComputationalSoundness.annotated_lambda_parts ht))) hf).
Qed.

Lemma r_lam_r Γ na sA sB A B t t' :
  red1a Σ (Γ ,, vass na sA A) t t' -> Pren (Γ ,, vass na sA A) t t' ->
  Pren Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t').
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_lam_r.
  exact (ih _ _ _ (snd (snd (ComputationalSoundness.annotated_lambda_parts ht))) (ren_vass na sA A hf)).
Qed.

Lemma r_let_d Γ na sA a a' A t B :
  red1a Σ Γ a a' -> Pren Γ a a' -> Pren Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B).
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_let_d.
  exact (ih _ _ _ (unlift_TermTyp (fst (annotated_let_body ht))) hf).
Qed.

Lemma r_let_ty Γ na sA a A A' t B :
  red1a Σ Γ A A' -> Pren Γ A A' -> Pren Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B).
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_let_ty.
  exact (ih _ _ _ (unlift_TypUniv (fst (annotated_let_body ht))) hf).
Qed.

Lemma r_let_b Γ na sA a A t t' B :
  red1a Σ (Γ ,, vdef na sA a A) t t' -> Pren (Γ ,, vdef na sA a A) t t' ->
  Pren Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B).
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_let_b.
  exact (ih _ _ _ (snd (annotated_let_body ht)) (ren_vdef na sA a A hf)).
Qed.

Lemma r_app_l Γ na sA sB A B f0 f0' a :
  red1a Σ Γ f0 f0' -> Pren Γ f0 f0' -> Pren Γ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0' a).
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_app_l.
  exact (ih _ _ _ (annotated_app_head ht) hf).
Qed.

Lemma r_app_r Γ na sA sB A B f0 a a' :
  red1a Σ Γ a a' -> Pren Γ a a' -> Pren Γ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0 a').
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_app_r.
  exact (ih _ _ _ (annotated_app_argument ht) hf).
Qed.

Lemma r_ind_arg Γ ind u args args' :
  OnOne2 (RPr Γ) args args' -> Pren Γ (tInd ind u args) (tInd ind u args').
Proof.
  intros o T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_ind_arg.
  destruct (inversion_tInd ht) as [md [id [_ [_ [_ hi]]]]].
  exact (OnOne2_ren (ctx_inst_typed hi) o hf).
Qed.

Lemma r_construct_arg Γ ind k u args args' :
  OnOne2 (RPr Γ) args args' -> Pren Γ (tConstruct ind k u args) (tConstruct ind k u args').
Proof.
  intros o T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_construct_arg.
  destruct (inversion_tConstruct ht) as [md [id [cd [_ [_ [_ hi]]]]]].
  exact (OnOne2_ren (ctx_inst_typed hi) o hf).
Qed.

Lemma r_proj_c Γ p u pars s c c' :
  red1a Σ Γ c c' -> Pren Γ c c' -> Pren Γ (tProj p u pars s c) (tProj p u pars s c').
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_proj_c.
  destruct (inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  exact (ih _ _ _ hc hf).
Qed.

Lemma r_case_scr Γ ci p c c' brs :
  red1a Σ Γ c c' -> Pren Γ c c' -> Pren Γ (tCase ci p c brs) (tCase ci p c' brs).
Proof.
  intros _ ih T Δ f ht hf. cbn [rename]. apply EngineSpec.ra_case_scr.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  exact (ih _ _ _ hc hf).
Qed.

(** *** Case nodes *)

Lemma r_case_par Γ ci p params' c brs :
  OnOne2 (RPr Γ) p.(pparams) params' ->
  Pren Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).
Proof.
  intros o T Δ f ht hf.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (template_case_parameters wfΣ hd hs) as pw.
  exact (EngineSpec.ra_case_par Σ Δ ci (rename_predicate f p) (map (rename f) params') (rename f c)
    (map (rename_branch f) brs) (OnOne2_ren (ctx_inst_typed pw) o hf)).
Qed.

Lemma r_case_ind Γ ci p indices' c brs :
  OnOne2 (RPr Γ) p.(pindices) indices' ->
  Pren Γ (tCase ci p c brs)
    (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                 puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs).
Proof.
  intros o T Δ f ht hf.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct hs as [_ _ _ _ _ _ _ ind_inst _ _ _ _].
  pose proof (snd (All_app (ctx_inst_typed ind_inst))) as hi.
  exact (EngineSpec.ra_case_ind Σ Δ ci (rename_predicate f p) (map (rename f) indices') (rename f c)
    (map (rename_branch f) brs) (OnOne2_ren hi o hf)).
Qed.

Lemma r_case_ret Γ ci mdecl idecl p ret' c brs :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  red1a Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  Pren (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  Pren Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs).
Proof.
  intros hd0 _ ih T Δ f ht hf.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd hd0) as [-> ->].
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  pose proof (ih _ _ _ hp (ren_ctx _ hf)) as r.
  rewrite (rename_case_predicate_context (Σ := Σ) (wfΣ := wfΣ) (f := f) hd0 wfp) in r.
  rewrite (case_predicate_context_length (ci := ci) wfp) in r.
  exact (EngineSpec.ra_case_ret Σ Δ ci mdecl idecl (rename_predicate f p) (rename (shiftn #|p.(pcontext)| f) ret')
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
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  nth_error brs i = Some br ->
  nth_error idecl.(ind_ctors) i = Some cdecl ->
  red1a Σ (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody) b' ->
  Pren (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody) b' ->
  Pren Γ (tCase ci p c brs)
    (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs)).
Proof.
  intros hd0 hbr hcd _ ih T Δ f ht hf.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd hd0) as [-> ->].
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  destruct hb as [wfb hbt].
  destruct (All2i_nth_error hbt hcd hbr) as [he [hw [hbody hty]]].
  rewrite case_branch_type_fst in hbody.
  pose proof (wf_branches_nth wfb hcd hbr) as wfbr.
  assert (declc : declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl) by (split; assumption).
  pose proof (ih _ _ _ hbody (ren_ctx _ hf)) as r.
  rewrite (rename_case_branch_context_gen _ _ _ _ _ _ (declared_inductive_closed_params hd0)) in r.
  2:{ unfold forget_types. rewrite length_map. exact (wf_branch_length wfbr). }
  2:{ rewrite (wf_predicate_length_pars wfp). exact (declared_minductive_ind_npars (proj1 hd0)). }
  rewrite (rename_closed_constructor_body mdecl cdecl f (declared_constructor_closed declc)) in r.
  rewrite (case_branch_context_length wfbr) in r.
  cbn [rename].
  match goal with |- red1a _ _ _ (tCase _ _ _ ?l) =>
    replace l with (firstn i (map (rename_branch f) brs) ++ rename_branch f {| bcontext := br.(bcontext); bbody := b' |}
                      :: skipn (S i) (map (rename_branch f) brs)) end.
  2:{ rewrite List.map_app. cbn [List.map]. rewrite List.firstn_map, List.skipn_map. reflexivity. }
  exact (EngineSpec.ra_case_br Σ Δ ci mdecl idecl (rename_predicate f p) (rename f c) (map (rename_branch f) brs) i
    (rename_branch f br) cdecl (rename (shiftn #|br.(bcontext)| f) b') hd0
    ltac:(rewrite nth_error_map, hbr; reflexivity) hcd r).
Qed.

Lemma r_iota Γ ci mdecl idecl c u args p brs br :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  Pren Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs) (iota_red ci.(ci_npar) p args br).
Proof.
  intros hd0 hrel hbr hlen T Δ f ht hf.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd hd0) as [-> ->].
  pose proof (type_is_open_term (wfΣ := wfΣ) hc) as hop. cbn in hop. rewrite forallb_app in hop.
  apply andb_prop in hop as [hpars _].
  destruct (case_open_facts_typing (wfΣ := wfΣ) (wf_local_closed_context (typing_wf_local hc)) hd0 hp hs hb hpars)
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

Lemma OnOne2_ren_ty {Γ Δ f mfix mfix'} :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  OnOne2 (fixdef_step RPr Γ) mfix mfix' -> ren_ok Γ Δ f -> forall n,
  OnOne2 (fun d d' => red1a Σ Δ d.(dtype) d'.(dtype) ×
      ((d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg))))
    (map (map_def (rename f) (rename (shiftn n f))) mfix) (map (map_def (rename f) (rename (shiftn n f))) mfix').
Proof.
  intros ha o hf n. induction o as [d d' tl [[_ ih] e]|d tl tl' o IH].
  - inversion ha as [|? ? hd _]; subst. constructor. cbn.
    split; [exact (ih _ _ _ (unlift_TypUniv hd) hf)|].
    destruct d, d'; cbn in e |- *. injection e as -> -> -> ->. reflexivity.
  - inversion ha; subst. constructor. exact (IH X0).
Qed.

Lemma OnOne2_ren_body {Γ Δ f mfix0 mfix mfix'} :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix0) Γ) mfix ->
  OnOne2 (fixbody_step RPr Γ mfix0) mfix mfix' ->
  ren_ok (Γ ,,, fix_context mfix0) (Δ ,,, rename_context f (fix_context mfix0)) (shiftn #|mfix0| f) ->
  OnOne2 (fun d d' => red1a Σ (Δ ,,, rename_context f (fix_context mfix0)) d.(dbody) d'.(dbody) ×
      ((d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg))))
    (map (map_def (rename f) (rename (shiftn #|mfix0| f))) mfix)
    (map (map_def (rename f) (rename (shiftn #|mfix0| f))) mfix').
Proof.
  intros ha o hf. induction o as [d d' tl [[_ ih] e]|d tl tl' o IH].
  - inversion ha as [|? ? hd _]; subst. constructor. cbn.
    split; [exact (ih _ _ _ (unlift_TermTyp hd) hf)|].
    destruct d, d'; cbn in e |- *. injection e as -> -> -> ->. reflexivity.
  - inversion ha; subst. constructor. exact (IH X0).
Qed.

Lemma r_fix_ty Γ mfix mfix' idx :
  OnOne2 (fixdef_step RPr Γ) mfix mfix' -> Pren Γ (tFix mfix idx) (tFix mfix' idx).
Proof.
  intros o T Δ f ht hf.
  destruct (inversion_tFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  cbn [rename]. rewrite <- (OnOne2_length o).
  apply EngineSpec.ra_fix_ty. exact (OnOne2_ren_ty htys o hf _).
Qed.

Lemma r_cofix_ty Γ mfix mfix' idx :
  OnOne2 (fixdef_step RPr Γ) mfix mfix' -> Pren Γ (tCoFix mfix idx) (tCoFix mfix' idx).
Proof.
  intros o T Δ f ht hf.
  destruct (inversion_tCoFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  cbn [rename]. rewrite <- (OnOne2_length o).
  apply EngineSpec.ra_cofix_ty. exact (OnOne2_ren_ty htys o hf _).
Qed.

Lemma r_fix_body Γ mfix mfix' idx :
  OnOne2 (fixbody_step RPr Γ mfix) mfix mfix' -> Pren Γ (tFix mfix idx) (tFix mfix' idx).
Proof.
  intros o T Δ f ht hf.
  destruct (inversion_tFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  pose proof (ren_ctx (fix_context mfix) hf) as hf'. rewrite fix_context_length in hf'.
  cbn [rename]. rewrite <- (OnOne2_length o).
  apply EngineSpec.ra_fix_body. rewrite rename_fix_context.
  exact (OnOne2_ren_body hbods o hf').
Qed.

Lemma r_cofix_body Γ mfix mfix' idx :
  OnOne2 (fixbody_step RPr Γ mfix) mfix mfix' -> Pren Γ (tCoFix mfix idx) (tCoFix mfix' idx).
Proof.
  intros o T Δ f ht hf.
  destruct (inversion_tCoFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  pose proof (ren_ctx (fix_context mfix) hf) as hf'. rewrite fix_context_length in hf'.
  cbn [rename]. rewrite <- (OnOne2_length o).
  apply EngineSpec.ra_cofix_body. rewrite rename_fix_context.
  exact (OnOne2_ren_body hbods o hf').
Qed.

(** ** M-a *)

Theorem red1a_rename {Γ t u} : red1a Σ Γ t u -> Pren Γ t u.
Proof.
  intros r.
  refine (red1a_rect_nested Σ Pren r_beta r_zeta r_rel r_delta r_iota r_fix r_cofix_proj r_proj
    r_prod_l r_prod_r r_lam_l r_lam_r r_let_d r_let_ty r_let_b r_app_l r_app_r
    r_ind_arg r_construct_arg r_case_par r_case_ind r_case_ret r_case_scr r_case_br r_proj_c
    r_fix_ty r_fix_body r_cofix_ty r_cofix_body Γ t u r).
Qed.

(** Weakening, for an arbitrary inserted context. *)
Theorem red1a_weaken {Γ Γ' Δ t u T} :
  typing Σ (Γ ,,, Γ') t T -> red1a Σ (Γ ,,, Γ') t u ->
  red1a Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') (lift #|Δ| #|Γ'| t) (lift #|Δ| #|Γ'| u).
Proof.
  intros ht r. rewrite !lift_rename. exact (red1a_rename r _ _ _ ht (weakening_renaming Γ Γ' Δ)).
Qed.

Corollary red1a_lift0 {Γ Δ t u T} :
  typing Σ Γ t T -> red1a Σ Γ t u -> red1a Σ (Γ ,,, Δ) (lift0 #|Δ| t) (lift0 #|Δ| u).
Proof. intros ht r. exact (red1a_weaken (Γ' := []) ht r). Qed.

End Rename.
