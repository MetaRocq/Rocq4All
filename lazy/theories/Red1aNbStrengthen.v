(* Distributed under the terms of the MIT license. *)
(** * Red1aNbStrengthen.v — [red1a_nb] backwards along a renaming (W3-GF5 piece A)

    [red1a_nb_unrename]: the [red1a_nb] twin of [Red1aStrengthen.red1a_unrename].  A [red1a_nb]
    step of [rename f t], for [t] typed in [Γ] and [f] a [ren_b] renaming of [Γ] into [Δ], is the
    renaming of a [red1a_nb] step of [t].  Every rule of [red1a_nb] is a rule of [red1a], and the
    per-rule unrenaming of [Red1aStrengthen] produces the same rule on the unrenamed side, so the
    proof is that file's §Head rules … §Case nodes with [rn_*] for [EngineSpec.ra_*] and the four
    block congruences dropped.  The helpers ([ren_b], [ren_b_snoc], [ren_b_ctx],
    [rename_mkApps_inv], [unfold_fix_rename_inv], [nth_error_map_inv], [typing_rel_decl]) are
    imported.  No guard hypothesis is read.

    TWIN: [Punr_nb]/[un_*] duplicate [Red1aStrengthen.Punr]/[u_*] (copy-and-rename, W3-GF5-PLAN
    §2.6); a later dedup can make the motive parametric in the target relation. *)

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
From MetaRocq.Lazy Require Import OriginTyped Red1aRename Red1aStrengthen Red1aNb.
From Stdlib Require Import ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section UnrenameNb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The motive: a step of an image is the image of a step. *)
Definition Punr_nb (Δ : context) (tx u : term) : Type :=
  forall Γ T f t, typing Σ Γ t T -> ren_b Γ Δ f -> tx = rename f t ->
  ∑ u0, (u = rename f u0) × red1a_nb Σ Γ t u0.

Abbreviation RPn := (fun Γ x y => red1a_nb Σ Γ x y × Punr_nb Γ x y).

(** Peel one constructor off an equation [c = rename f t]. *)
Ltac inv_ren1 :=
  match goal with
  | H : ?c = rename ?f ?t |- _ =>
      is_var t; tryif is_var c then fail else
      (destruct t; cbn in H; try discriminate H; inversion H; subst; clear H)
  end.
Ltac inv_ren := repeat inv_ren1.

(** *** Head rules *)

Lemma un_beta Δ na sA sB A B na' sA' sB' A' B' t a :
  Punr_nb Δ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a}).
Proof.
  intros Γ T f t0 ht hf E. inv_ren.
  eexists; split; [|apply rn_beta]. rewrite rename_subst10. reflexivity.
Qed.

Lemma un_zeta Δ na sA a A t B : Punr_nb Δ (tLetIn na sA a A t B) (t {0 := a}).
Proof.
  intros Γ T f t0 ht hf E. inv_ren.
  eexists; split; [|apply rn_zeta]. rewrite rename_subst10. reflexivity.
Qed.

Lemma un_rel Δ i decl body :
  nth_error Δ i = Some decl -> decl.(decl_body) = Some body -> Punr_nb Δ (tRel i) (lift0 (S i) body).
Proof.
  intros hnth hbody Γ T f t0 ht hf E.
  destruct t0; cbn in E; try discriminate E. injection E as ->.
  match goal with ht : typing _ _ (tRel ?k) _ |- _ => rename k into j end.
  destruct (typing_rel_decl wfΣ ht) as [decl0 hj].
  destruct (hf j decl0 hj) as [decl' [e' hbo]].
  rewrite hnth in e'. injection e' as <-. rewrite hbody in hbo.
  destruct (decl_body decl0) as [b0|] eqn:hb0; cbn in hbo; [|discriminate].
  injection hbo as hb.
  exists (lift0 (S j) b0). split.
  - rewrite (lift0_rename (S (f j)) body), (lift0_rename (S j) b0), rename_compose. symmetry. exact hb.
  - eapply rn_rel; eassumption.
Qed.

Lemma un_delta Δ c decl body u :
  declared_constant Σ c decl -> decl.(cst_body) = Some body -> Punr_nb Δ (tConst c u) body@[u].
Proof.
  intros hd hb Γ T f t0 ht hf E. inv_ren.
  eexists; split; [|eapply rn_delta; eassumption].
  rewrite rename_subst_instance. f_equal. symmetry. apply rename_closed.
  eapply declared_constant_closed_body; eassumption.
Qed.

Lemma un_fix Δ mfix idx args narg fn arg :
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg -> isSortRel arg.(aa_sdom) Relevant ->
  Punr_nb Δ (mkApps (tFix mfix idx) args) (mkApps fn args).
Proof.
  intros hu hc hn hrel Γ T f t0 ht hf E. symmetry in E.
  destruct (rename_mkApps_inv f _ _ _ E) as (h0 & args0 & -> & Eh & <-).
  destruct h0; cbn in Eh; try discriminate Eh. injection Eh as <- <-.
  destruct (unfold_fix_rename_inv _ _ _ _ _ hu) as (fn0 & -> & hu0).
  destruct (nth_error_map_inv _ _ _ _ hn) as (arg0 & hn0 & ->).
  exists (mkApps fn0 args0). split; [now rewrite rename_mkApps|].
  eapply rn_fix; [exact hu0| |exact hn0|exact hrel].
  rewrite map_aa_arg_rename, <- is_constructor_rename in hc. exact hc.
Qed.

Lemma un_cofix_proj Δ p u pars s mfix idx args narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  Punr_nb Δ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) (tProj p u pars s (mkApps fn args)).
Proof.
  intros hu Γ T f t0 ht hf E.
  destruct t0; cbn in E; try discriminate E. injection E as -> -> -> -> E.
  symmetry in E. destruct (rename_mkApps_inv f _ _ _ E) as (h0 & args0 & -> & Eh & <-).
  destruct h0; cbn in Eh; try discriminate Eh. injection Eh as <- <-.
  destruct (unfold_cofix_rename_inv _ _ _ _ _ hu) as (fn0 & -> & hu0).
  eexists; split; [|eapply rn_cofix_proj; exact hu0]. cbn. now rewrite rename_mkApps.
Qed.

Lemma un_proj Δ p u pars s u' args arg :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  Punr_nb Δ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg.
Proof.
  intros hn Γ T f t0 ht hf E.
  destruct t0; cbn in E; try discriminate E. injection E as -> -> -> -> E.
  destruct t0; cbn in E; try discriminate E. injection E as e1 e2 -> ->. subst.
  destruct (nth_error_map_inv _ _ _ _ hn) as (arg0 & hn0 & ->).
  exists arg0. split; [reflexivity|]. apply rn_proj. exact hn0.
Qed.

Lemma un_iota Δ ci mdecl idecl c u args p brs br :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  Punr_nb Δ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs) (iota_red ci.(ci_npar) p args br).
Proof.
  intros hd0 hrel hbr hlen Γ T f t0 ht hf E.
  destruct t0; cbn in E; try discriminate E.
  match type of E with _ = tCase _ (map_predicate_shift _ _ _ _ ?p1) (rename _ ?c1) (map _ ?brs1) =>
    rename p1 into p0; rename c1 into c0; rename brs1 into brs0 end.
  injection E as <- -> E ->.
  destruct c0; cbn in E; try discriminate E.
  match type of E with _ = tConstruct _ _ _ (map _ ?l1) => rename l1 into l end.
  injection E as e1 <- <- ->.
  destruct (nth_error_map_inv _ _ _ _ hbr) as (br0 & hbr0 & ->).
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd hd0) as [-> ->].
  pose proof (type_is_open_term (wfΣ := wfΣ) hc) as hop. cbn in hop. rewrite forallb_app in hop.
  apply andb_prop in hop as [hpars _].
  destruct (case_open_facts_typing (wfΣ := wfΣ) (wf_local_closed_context (typing_wf_local hc)) hd0 hp hs hb hpars)
    as [_ _ hbrsf _ _].
  pose proof (nth_error_all hbr0 hbrsf) as hb1. apply andb_prop in hb1 as [hbctx _].
  assert (hclbctx : closedn_ctx #|p0.(pparams)| br0.(bcontext)).
  { rewrite closedn_ctx_on_free_vars. rewrite test_context_k_closed_on_free_vars_ctx in hbctx. exact hbctx. }
  rewrite length_map in hlen. cbn in hlen.
  assert (hskip : #|skipn ci.(ci_npar) l| = context_assumptions br0.(bcontext))
    by (rewrite length_skipn, hlen; lia).
  exists (iota_red ci.(ci_npar) p0 l br0). split.
  - symmetry. exact (rename_iota_red f p0 ci.(ci_npar) l br0 hskip hclbctx).
  - rewrite <- e1. eapply rn_iota; [exact hd0|exact hrel|exact hbr0|exact hlen].
Qed.

(** *** Congruences without binders *)

Ltac fin r rule := eexists; split; [|eapply rule; exact r]; cbn; reflexivity.

Lemma un_prod_l Δ na sA sB A A' B :
  red1a_nb Σ Δ A A' -> Punr_nb Δ A A' -> Punr_nb Δ (tProd na sA sB A B) (tProd na sA sB A' B).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (annotated_prod_decl ht)) hf eq_refl) as [? [-> r]].
  fin r rn_prod_l.
Qed.

Lemma un_prod_r Δ na sA sB A B B' :
  red1a_nb Σ (Δ ,, vass na sA A) B B' -> Punr_nb (Δ ,, vass na sA A) B B' ->
  Punr_nb Δ (tProd na sA sB A B) (tProd na sA sB A B').
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (inversion_Prod_codom ht)|apply (ren_b_snoc (f := f)); [exact hf|reflexivity]|reflexivity|].
  fin r rn_prod_r.
Qed.

Lemma un_lam_l Δ na sA sB A A' B t :
  red1a_nb Σ Δ A A' -> Punr_nb Δ A A' -> Punr_nb Δ (tLambda na sA sB A B t) (tLambda na sA sB A' B t).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (fst (ComputationalSoundness.annotated_lambda_parts ht))) hf eq_refl) as [? [-> r]].
  fin r rn_lam_l.
Qed.

Lemma un_lam_r Δ na sA sB A B t t' :
  red1a_nb Σ (Δ ,, vass na sA A) t t' -> Punr_nb (Δ ,, vass na sA A) t t' ->
  Punr_nb Δ (tLambda na sA sB A B t) (tLambda na sA sB A B t').
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (snd (snd (ComputationalSoundness.annotated_lambda_parts ht)))|apply (ren_b_snoc (f := f)); [exact hf|reflexivity]|reflexivity|].
  fin r rn_lam_r.
Qed.

Lemma un_let_d Δ na sA a a' A t B :
  red1a_nb Σ Δ a a' -> Punr_nb Δ a a' -> Punr_nb Δ (tLetIn na sA a A t B) (tLetIn na sA a' A t B).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TermTyp (fst (annotated_let_body ht))) hf eq_refl) as [? [-> r]].
  fin r rn_let_d.
Qed.

Lemma un_let_ty Δ na sA a A A' t B :
  red1a_nb Σ Δ A A' -> Punr_nb Δ A A' -> Punr_nb Δ (tLetIn na sA a A t B) (tLetIn na sA a A' t B).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (fst (annotated_let_body ht))) hf eq_refl) as [? [-> r]].
  fin r rn_let_ty.
Qed.

Lemma un_let_b Δ na sA a A t t' B :
  red1a_nb Σ (Δ ,, vdef na sA a A) t t' -> Punr_nb (Δ ,, vdef na sA a A) t t' ->
  Punr_nb Δ (tLetIn na sA a A t B) (tLetIn na sA a A t' B).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (snd (annotated_let_body ht))|apply (ren_b_snoc (f := f)); [exact hf|reflexivity]|reflexivity|].
  fin r rn_let_b.
Qed.

Lemma un_app_l Δ na sA sB A B f0 f0' a :
  red1a_nb Σ Δ f0 f0' -> Punr_nb Δ f0 f0' -> Punr_nb Δ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0' a).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (annotated_app_head ht) hf eq_refl) as [? [-> r]].
  fin r rn_app_l.
Qed.

Lemma un_app_r Δ na sA sB A B f0 a a' :
  red1a_nb Σ Δ a a' -> Punr_nb Δ a a' -> Punr_nb Δ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0 a').
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (annotated_app_argument ht) hf eq_refl) as [? [-> r]].
  fin r rn_app_r.
Qed.

Lemma un_proj_c Δ p u pars s c c' :
  red1a_nb Σ Δ c c' -> Punr_nb Δ c c' -> Punr_nb Δ (tProj p u pars s c) (tProj p u pars s c').
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  destruct (ih _ _ _ _ hc hf eq_refl) as [? [-> r]].
  fin r rn_proj_c.
Qed.

Lemma un_case_scr Δ ci p c c' brs :
  red1a_nb Σ Δ c c' -> Punr_nb Δ c c' -> Punr_nb Δ (tCase ci p c brs) (tCase ci p c' brs).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (ih _ _ _ _ hc hf eq_refl) as [? [-> r]].
  fin r rn_case_scr.
Qed.

(** *** Lists *)

Lemma OnOne2_unren_nb {Γ Δ f l0 l'} : All (fun x => ∑ T, typing Σ Γ x T) l0 ->
  OnOne2 (RPn Δ) (map (rename f) l0) l' -> ren_b Γ Δ f ->
  ∑ l0', (l' = map (rename f) l0') × OnOne2 (red1a_nb Σ Γ) l0 l0'.
Proof.
  intros ha o hf. remember (map (rename f) l0) as l eqn:E. induction o as [x x' tl [_ ih]|x tl tl' o IH] in l0, ha, E |- *.
  - destruct l0 as [|x0 l0]; cbn in E; [discriminate|]. injection E as -> ->.
    inversion ha as [|? ? [T hx] _]; subst.
    destruct (ih _ _ _ _ hx hf eq_refl) as [u0 [-> r]].
    exists (u0 :: l0). split; [reflexivity|constructor; exact r].
  - destruct l0 as [|x0 l0]; cbn in E; [discriminate|]. injection E as -> ->.
    inversion ha; subst. destruct (IH l0 X0 eq_refl) as [l0' [-> o']].
    exists (x0 :: l0'). split; [reflexivity|constructor; exact o'].
Qed.

Lemma un_ind_arg Δ ind u args args' :
  OnOne2 (RPn Δ) args args' -> Punr_nb Δ (tInd ind u args) (tInd ind u args').
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (inversion_tInd ht) as [md [id [_ [_ [_ hi]]]]].
  destruct (OnOne2_unren_nb (ctx_inst_typed hi) o hf) as [l0' [-> o']].
  fin o' rn_ind_arg.
Qed.

Lemma un_construct_arg Δ ind k u args args' :
  OnOne2 (RPn Δ) args args' -> Punr_nb Δ (tConstruct ind k u args) (tConstruct ind k u args').
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (inversion_tConstruct ht) as [md [id [cd [_ [_ [_ hi]]]]]].
  destruct (OnOne2_unren_nb (ctx_inst_typed hi) o hf) as [l0' [-> o']].
  fin o' rn_construct_arg.
Qed.

Lemma un_case_par Δ ci p params' c brs :
  OnOne2 (RPn Δ) p.(pparams) params' ->
  Punr_nb Δ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (template_case_parameters wfΣ hd hs) as pw.
  destruct (OnOne2_unren_nb (ctx_inst_typed pw) o hf) as [l0' [-> o']].
  fin o' rn_case_par.
Qed.

Lemma un_case_ind Δ ci p indices' c brs :
  OnOne2 (RPn Δ) p.(pindices) indices' ->
  Punr_nb Δ (tCase ci p c brs)
    (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                 puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs).
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct hs as [_ _ _ _ _ _ _ ind_inst _ _ _ _].
  pose proof (snd (All_app (ctx_inst_typed ind_inst))) as hi.
  destruct (OnOne2_unren_nb hi o hf) as [l0' [-> o']].
  fin o' rn_case_ind.
Qed.

(** *** Case nodes under binders *)

Lemma un_case_ret Δ ci mdecl idecl p ret' c brs :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  red1a_nb Σ (Δ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  Punr_nb (Δ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  Punr_nb Δ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs).
Proof.
  intros hd0 _ ih Γ T f t0 ht hf E.
  destruct t0; cbn in E; try discriminate E.
  match type of E with _ = tCase _ (map_predicate_shift _ _ _ _ ?p1) (rename _ ?c1) (map _ ?brs1) =>
    rename p1 into p0; rename c1 into c0; rename brs1 into brs0 end.
  injection E as <- -> -> ->.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd hd0) as [-> ->].
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  pose proof (ren_b_ctx (case_predicate_context ci.(ci_ind) mdecl idecl p0) hf) as hf'.
  rewrite (rename_case_predicate_context (Σ := Σ) (wfΣ := wfΣ) (f := f) hd0 wfp) in hf'.
  rewrite (case_predicate_context_length (ci := ci) wfp) in hf'.
  destruct (ih _ _ _ _ hp hf' eq_refl) as [ret0 [-> r]].
  exists (tCase ci (set_preturn p0 ret0) c0 brs0). split; [reflexivity|].
  exact (rn_case_ret Σ Γ ci mdecl idecl p0 ret0 c0 brs0 hd0 r).
Qed.

Lemma un_case_br Δ ci mdecl idecl p c brs i br cdecl b' :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  nth_error brs i = Some br ->
  nth_error idecl.(ind_ctors) i = Some cdecl ->
  red1a_nb Σ (Δ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody) b' ->
  Punr_nb (Δ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody) b' ->
  Punr_nb Δ (tCase ci p c brs)
    (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs)).
Proof.
  intros hd0 hbr hcd _ ih Γ T f t0 ht hf E.
  destruct t0; cbn in E; try discriminate E.
  match type of E with _ = tCase _ (map_predicate_shift _ _ _ _ ?p1) (rename _ ?c1) (map _ ?brs1) =>
    rename p1 into p0; rename c1 into c0; rename brs1 into brs0 end.
  injection E as <- -> -> ->.
  destruct (nth_error_map_inv _ _ _ _ hbr) as (br0 & hbr0 & ->).
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd hd0) as [-> ->].
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  destruct hb as [wfb hbt].
  destruct (All2i_nth_error hbt hcd hbr0) as [he [hw [hbody hty]]].
  rewrite case_branch_type_fst in hbody.
  pose proof (wf_branches_nth wfb hcd hbr0) as wfbr.
  assert (declc : declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl) by (split; assumption).
  set (X := case_branch_context ci.(ci_ind) mdecl p0 (forget_types br0.(bcontext)) cdecl) in hbody.
  pose proof (ren_b_ctx X hf) as hf'.
  assert (eX : rename_context f X =
    case_branch_context ci.(ci_ind) mdecl (rename_predicate f p0) (forget_types br0.(bcontext)) cdecl).
  { subst X. rewrite (rename_case_branch_context_gen _ _ _ _ _ _ (declared_inductive_closed_params hd0)).
    - now rewrite (rename_closed_constructor_body mdecl cdecl f (declared_constructor_closed declc)).
    - unfold forget_types. rewrite length_map. exact (wf_branch_length wfbr).
    - rewrite (wf_predicate_length_pars wfp). exact (declared_minductive_ind_npars (proj1 hd0)). }
  assert (lX : #|X| = #|br0.(bcontext)|) by (subst X; exact (case_branch_context_length wfbr)).
  rewrite eX, lX in hf'.
  destruct (ih _ _ _ _ hbody hf' eq_refl) as [b0' [-> r]].
  exists (tCase ci p0 c0 (firstn i brs0 ++ {| bcontext := br0.(bcontext); bbody := b0' |} :: skipn (S i) brs0)).
  split.
  - cbn [rename]. f_equal. rewrite List.map_app. cbn [List.map]. rewrite List.firstn_map, List.skipn_map. reflexivity.
  - exact (rn_case_br Σ Γ ci mdecl idecl p0 c0 brs0 i br0 cdecl b0' hd0 hbr0 hcd r).
Qed.


(** ** The theorem *)

Theorem red1a_nb_unrename_P {Δ tx u} : red1a_nb Σ Δ tx u -> Punr_nb Δ tx u.
Proof.
  intros r.
  refine (red1a_nb_rect_nested Σ Punr_nb un_beta un_zeta un_rel un_delta un_iota un_fix un_cofix_proj un_proj
    un_prod_l un_prod_r un_lam_l un_lam_r un_let_d un_let_ty un_let_b un_app_l un_app_r
    un_ind_arg un_construct_arg un_case_par un_case_ind un_case_ret un_case_scr un_case_br un_proj_c
    Δ tx u r).
Qed.

Theorem red1a_nb_unrename {Γ Δ f t u T} : ren_b Γ Δ f -> typing Σ Γ t T ->
  red1a_nb Σ Δ (rename f t) u -> ∑ u0, (u = rename f u0) × red1a_nb Σ Γ t u0.
Proof. intros hf ht r. exact (red1a_nb_unrename_P r Γ T f t ht hf eq_refl). Qed.

End UnrenameNb.
