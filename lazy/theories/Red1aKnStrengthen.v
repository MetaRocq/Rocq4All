(* Distributed under the terms of the MIT license. *)
(** * Red1aKnStrengthen.v — [red1a_kn] backwards along a renaming (W3-GF5 piece B)

    [red1a_kn_unrename]: the [red1a_kn] twin of [Red1aKStrengthen.red1a_k_unrename].  [rkn_red1a] is
    [Red1aNbStrengthen.red1a_nb_unrename]; [rkn_sing], [rkn_quot_*] and the congruences are
    [Red1aKStrengthen]'s [uk_*] with [rkn_*] for [rk_*] (the helpers [icd_unren],
    [quot_function_domain_unren], [rename_const_spine_inv], [guard_unren_snoc], [guard_unren_app]
    imported); [red1a_kn] has no block congruences, so there are four cases fewer.  [guard_unren]
    is the property of the renaming of [Red1aKStrengthen] (no [lazy_guard_stable]).

    TWIN: [Punr_kn]/[ukn_*] duplicate [Red1aKStrengthen.Punr_k]/[uk_*] (W3-GF5-PLAN §2.6); a later
    dedup can make the motive parametric in the target relation. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICSigmaCalculus PCUICGlobalEnv PCUICWfUniverses PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICWeakeningConv PCUICNormalForms PCUICNormalRenaming
  PCUICNormalCertificate PCUICNormalCertificateRename PCUICNormalComparisonInduction
  PCUICNormalComparisonEquivalence PCUICNormalInjectivity.
Import TypingCertificates.
From MetaRocq.PCUIC Require Import PCUICCases PCUICOnOne PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
Import TemplateConversionFoundations.TemplateConversionCase.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICComputationalNormalSound
  PCUICComputationalNormalCertification.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningTyp PCUICRenameTyp.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import OriginTyped Red1aRename Red1aStrengthen Red1aK Red1aNb Red1aKStrengthen Red1aNbStrengthen.
Import PCUICDeepNormal.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section UnrenameKn.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ).

Definition Punr_kn (Δ : context) (tx u : term) : Type :=
  forall Γ T f t, typing Σ Γ t T -> ren_b Γ Δ f -> guard_unren (Σ := Σ) Γ Δ f -> tx = rename f t ->
  ∑ u0, (u = rename f u0) × red1a_kn Σ Γ t u0.

Abbreviation RPkn := (fun Γ x y => red1a_kn Σ Γ x y × Punr_kn Γ x y).

Lemma ukn_red1a Δ t u : red1a_nb Σ Δ t u -> Punr_kn Δ t u.
Proof.
  intros r Γ T f t0 ht hf hg E. subst t.
  destruct (red1a_nb_unrename wfΣ hf ht r) as [u0 [-> r0]].
  exists u0. split; [reflexivity|apply rkn_red1a; exact r0].
Qed.

Lemma ukn_sing Δ ci p c brs (d : irrelevant_case_data Σ Δ ci p c brs) :
  rk_guard Σ d -> Punr_kn Δ (tCase ci p c brs) (ic_reduct d).
Proof.
  intros hk Γ T f t0 ht hf hg E.
  destruct t0; cbn in E; try discriminate E.
  match type of E with _ = tCase ?ci1 (map_predicate_shift _ _ _ _ ?p1) (rename _ ?c1) (map _ ?brs1) =>
    rename ci1 into ci0; rename p1 into p0; rename c1 into c0; rename brs1 into brs0 end.
  injection E as <- -> -> ->.
  destruct (icd_unren wfΣ d ht) as [d0 [ecd ebr]].
  pose proof (fst hk) as hnil.
  assert (hnil0 : d0.(ic_cdecl).(cstr_args) = []) by (rewrite <- ecd; exact hnil).
  assert (E : tCase ci (rename_predicate f p0) (rename f c0) (map (rename_branch f) brs0)
    = rename (shiftn #|@nil context_decl| f) (tCase ci p0 c0 brs0)).
  { rewrite (rename_ext (shiftn 0 f) f); [reflexivity|exact (shiftn0 f)]. }
  pose proof (hg [] ci p0 c0 brs0 _ _ _ d0 d T ht E hk) as hk0.
  exists (ic_reduct d0). split.
  - rewrite (ic_reduct_nil _ d hnil), (ic_reduct_nil _ d0 hnil0). etransitivity; [exact (f_equal bbody ebr)|]. cbn.
    apply rename_ext. intros i. rewrite (ic_bcontext_nil _ d0 hnil0). exact (shiftn0 f i).
  - apply rkn_sing. exact hk0.
Qed.

Lemma ukn_quot_lift Δ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  isSortRel n6.(aa_sdom) Relevant -> Sort.is_propositional mk3.(aa_scod) = false ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  Punr_kn Δ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)).
Proof.
  intros hd hk dmk hmk hspine hrel hm3 hdom Γ T f t0 ht hf hg E.
  destruct (rename_const_spine_inv f t0 lift u _ E) as (nodes0 & -> & En).
  destruct nodes0 as [|n1' [|n2' [|n3' [|n4' [|n5' [|n6' [|]]]]]]]; cbn in En; try discriminate En.
  injection En as -> -> -> -> -> ->.
  cbn [map_annot_shift aa_arg aa_sdom] in hspine, hrel.
  destruct (rename_const_spine_inv f _ mk u' _ (eq_sym hspine)) as (mks0 & hspine0 & Em).
  destruct mks0 as [|mk1' [|mk2' [|mk3' [|]]]]; cbn in Em; try discriminate Em.
  injection Em as -> -> ->. cbn [map_annot_shift aa_scod aa_arg] in hm3 |- *.
  destruct (quot_function_domain_unren wfΣ f u n1' n2' n3' _ hd hdom) as (D0 & hdom0 & ED).
  destruct D0; cbn in ED; try discriminate ED. injection ED as -> -> -> -> ->.
  eexists (tApp _ _ _ D0_1 D0_2 n4'.(aa_arg) mk3'.(aa_arg)). split; [reflexivity|].
  exact (rkn_quot_lift Σ Γ lift u decl mk u' decl' n1' n2' n3' n4' n5' n6' mk1' mk2' mk3' _ _ _ D0_1 D0_2
    hd hk dmk hmk hspine0 hrel hm3 hdom0).
Qed.

Lemma ukn_quot_ind Δ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  isSortRel n5.(aa_sdom) Relevant ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  Punr_kn Δ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)).
Proof.
  intros hd hk dmk hmk hspine hrel hdom Γ T f t0 ht hf hg E.
  destruct (rename_const_spine_inv f t0 ind u _ E) as (nodes0 & -> & En).
  destruct nodes0 as [|n1' [|n2' [|n3' [|n4' [|n5' [|]]]]]]; cbn in En; try discriminate En.
  injection En as -> -> -> -> ->.
  cbn [map_annot_shift aa_arg aa_sdom] in hspine, hrel.
  destruct (rename_const_spine_inv f _ mk u' _ (eq_sym hspine)) as (mks0 & hspine0 & Em).
  destruct mks0 as [|mk1' [|mk2' [|mk3' [|]]]]; cbn in Em; try discriminate Em.
  injection Em as -> -> ->. cbn [map_annot_shift aa_arg].
  destruct (quot_function_domain_unren wfΣ f u n1' n2' n3' _ hd hdom) as (D0 & hdom0 & ED).
  destruct D0; cbn in ED; try discriminate ED. injection ED as -> -> -> -> ->.
  eexists (tApp _ _ _ D0_1 D0_2 n4'.(aa_arg) mk3'.(aa_arg)). split; [reflexivity|].
  exact (rkn_quot_ind Σ Γ ind u decl mk u' decl' n1' n2' n3' n4' n5' mk1' mk2' mk3' _ _ _ D0_1 D0_2
    hd hk dmk hmk hspine0 hrel hdom0).
Qed.

(** Peel one constructor off an equation [c = rename f t] (as [Red1aStrengthen]). *)
Local Ltac inv_ren1 :=
  match goal with
  | H : ?c = rename ?f ?t |- _ =>
      is_var t; tryif is_var c then fail else
      (destruct t; cbn in H; try discriminate H; inversion H; subst; clear H)
  end.
Local Ltac inv_ren := repeat inv_ren1.

Local Ltac fink r rule := eexists; split; [|eapply rule; exact r]; cbn; reflexivity.

Lemma ukn_prod_l Δ na sA sB A A' B :
  Punr_kn Δ A A' -> Punr_kn Δ (tProd na sA sB A B) (tProd na sA sB A' B).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (annotated_prod_decl ht)) hf hg eq_refl) as [? [-> r]].
  fink r rkn_prod_l.
Qed.

Lemma ukn_prod_r Δ na sA sB A B B' :
  Punr_kn (Δ ,, vass na sA A) B B' -> Punr_kn Δ (tProd na sA sB A B) (tProd na sA sB A B').
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (inversion_Prod_codom ht)|apply (ren_b_snoc (f := f)); [exact hf|reflexivity]
    |exact (guard_unren_snoc _ hg)|reflexivity|].
  fink r rkn_prod_r.
Qed.

Lemma ukn_lam_l Δ na sA sB A A' B t :
  Punr_kn Δ A A' -> Punr_kn Δ (tLambda na sA sB A B t) (tLambda na sA sB A' B t).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (fst (ComputationalSoundness.annotated_lambda_parts ht))) hf hg eq_refl) as [? [-> r]].
  fink r rkn_lam_l.
Qed.

Lemma ukn_lam_r Δ na sA sB A B t t' :
  Punr_kn (Δ ,, vass na sA A) t t' -> Punr_kn Δ (tLambda na sA sB A B t) (tLambda na sA sB A B t').
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (snd (snd (ComputationalSoundness.annotated_lambda_parts ht)))
    |apply (ren_b_snoc (f := f)); [exact hf|reflexivity]|exact (guard_unren_snoc _ hg)|reflexivity|].
  fink r rkn_lam_r.
Qed.

Lemma ukn_let_d Δ na sA a a' A t B :
  Punr_kn Δ a a' -> Punr_kn Δ (tLetIn na sA a A t B) (tLetIn na sA a' A t B).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TermTyp (fst (annotated_let_body ht))) hf hg eq_refl) as [? [-> r]].
  fink r rkn_let_d.
Qed.

Lemma ukn_let_ty Δ na sA a A A' t B :
  Punr_kn Δ A A' -> Punr_kn Δ (tLetIn na sA a A t B) (tLetIn na sA a A' t B).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (fst (annotated_let_body ht))) hf hg eq_refl) as [? [-> r]].
  fink r rkn_let_ty.
Qed.

Lemma ukn_let_b Δ na sA a A t t' B :
  Punr_kn (Δ ,, vdef na sA a A) t t' -> Punr_kn Δ (tLetIn na sA a A t B) (tLetIn na sA a A t' B).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (snd (annotated_let_body ht))|apply (ren_b_snoc (f := f)); [exact hf|reflexivity]
    |exact (guard_unren_snoc _ hg)|reflexivity|].
  fink r rkn_let_b.
Qed.

Lemma ukn_app_l Δ na sA sB A B f0 f0' a :
  Punr_kn Δ f0 f0' -> Punr_kn Δ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0' a).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (annotated_app_head ht) hf hg eq_refl) as [? [-> r]].
  fink r rkn_app_l.
Qed.

Lemma ukn_app_r Δ na sA sB A B f0 a a' :
  Punr_kn Δ a a' -> Punr_kn Δ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0 a').
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (annotated_app_argument ht) hf hg eq_refl) as [? [-> r]].
  fink r rkn_app_r.
Qed.

Lemma ukn_proj_c Δ p u pars s c c' :
  Punr_kn Δ c c' -> Punr_kn Δ (tProj p u pars s c) (tProj p u pars s c').
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  destruct (ih _ _ _ _ hc hf hg eq_refl) as [? [-> r]].
  fink r rkn_proj_c.
Qed.

Lemma ukn_case_scr Δ ci p c c' brs :
  Punr_kn Δ c c' -> Punr_kn Δ (tCase ci p c brs) (tCase ci p c' brs).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (ih _ _ _ _ hc hf hg eq_refl) as [? [-> r]].
  fink r rkn_case_scr.
Qed.

Lemma OnOne2_unren_kn {Γ Δ f l0 l'} : All (fun x => ∑ T, typing Σ Γ x T) l0 ->
  OnOne2 (RPkn Δ) (map (rename f) l0) l' -> ren_b Γ Δ f -> guard_unren (Σ := Σ) Γ Δ f ->
  ∑ l0', (l' = map (rename f) l0') × OnOne2 (red1a_kn Σ Γ) l0 l0'.
Proof.
  intros ha o hf hg. remember (map (rename f) l0) as l eqn:E.
  induction o as [x x' tl [_ ih]|x tl tl' o IH] in l0, ha, E |- *.
  - destruct l0 as [|x0 l0]; cbn in E; [discriminate|]. injection E as -> ->.
    inversion ha as [|? ? [T hx] _]; subst.
    destruct (ih _ _ _ _ hx hf hg eq_refl) as [u0 [-> r]].
    exists (u0 :: l0). split; [reflexivity|constructor; exact r].
  - destruct l0 as [|x0 l0]; cbn in E; [discriminate|]. injection E as -> ->.
    inversion ha; subst. destruct (IH l0 X0 eq_refl) as [l0' [-> o']].
    exists (x0 :: l0'). split; [reflexivity|constructor; exact o'].
Qed.

Lemma ukn_ind_arg Δ ind u args args' :
  OnOne2 (RPkn Δ) args args' -> Punr_kn Δ (tInd ind u args) (tInd ind u args').
Proof.
  intros o Γ T f t0 ht hf hg E. inv_ren.
  destruct (inversion_tInd ht) as [md [id [_ [_ [_ hi]]]]].
  destruct (OnOne2_unren_kn (ctx_inst_typed hi) o hf hg) as [l0' [-> o']].
  fink o' rkn_ind_arg.
Qed.

Lemma ukn_construct_arg Δ ind k u args args' :
  OnOne2 (RPkn Δ) args args' -> Punr_kn Δ (tConstruct ind k u args) (tConstruct ind k u args').
Proof.
  intros o Γ T f t0 ht hf hg E. inv_ren.
  destruct (inversion_tConstruct ht) as [md [id [cd [_ [_ [_ hi]]]]]].
  destruct (OnOne2_unren_kn (ctx_inst_typed hi) o hf hg) as [l0' [-> o']].
  fink o' rkn_construct_arg.
Qed.

Lemma ukn_case_par Δ ci p params' c brs :
  OnOne2 (RPkn Δ) p.(pparams) params' ->
  Punr_kn Δ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).
Proof.
  intros o Γ T f t0 ht hf hg E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (template_case_parameters wfΣ hd hs) as pw.
  destruct (OnOne2_unren_kn (ctx_inst_typed pw) o hf hg) as [l0' [-> o']].
  fink o' rkn_case_par.
Qed.

Lemma ukn_case_ind Δ ci p indices' c brs :
  OnOne2 (RPkn Δ) p.(pindices) indices' ->
  Punr_kn Δ (tCase ci p c brs)
    (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                 puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs).
Proof.
  intros o Γ T f t0 ht hf hg E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct hs as [_ _ _ _ _ _ _ ind_inst _ _ _ _].
  pose proof (snd (All_app (ctx_inst_typed ind_inst))) as hi.
  destruct (OnOne2_unren_kn hi o hf hg) as [l0' [-> o']].
  fink o' rkn_case_ind.
Qed.

Lemma ukn_case_ret Δ ci mdecl idecl p ret' c brs :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Punr_kn (Δ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  Punr_kn Δ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs).
Proof.
  intros hd0 ih Γ T f t0 ht hf hg E.
  destruct t0; cbn in E; try discriminate E.
  match type of E with _ = tCase _ (map_predicate_shift _ _ _ _ ?p1) (rename _ ?c1) (map _ ?brs1) =>
    rename p1 into p0; rename c1 into c0; rename brs1 into brs0 end.
  injection E as <- -> -> ->.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd hd0) as [-> ->].
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  pose proof (ren_b_ctx (case_predicate_context ci.(ci_ind) mdecl idecl p0) hf) as hf'.
  pose proof (guard_unren_app (case_predicate_context ci.(ci_ind) mdecl idecl p0) hg) as hg'.
  rewrite (rename_case_predicate_context (Σ := Σ) (wfΣ := wfΣ) (f := f) hd0 wfp) in hf', hg'.
  rewrite (case_predicate_context_length (ci := ci) wfp) in hf', hg'.
  destruct (ih _ _ _ _ hp hf' hg' eq_refl) as [ret0 [-> r]].
  exists (tCase ci (set_preturn p0 ret0) c0 brs0). split; [reflexivity|].
  exact (rkn_case_ret Σ Γ ci mdecl idecl p0 ret0 c0 brs0 hd0 r).
Qed.

Lemma ukn_case_br Δ ci mdecl idecl p c brs i br cdecl b' :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  nth_error brs i = Some br ->
  nth_error idecl.(ind_ctors) i = Some cdecl ->
  Punr_kn (Δ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody) b' ->
  Punr_kn Δ (tCase ci p c brs)
    (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs)).
Proof.
  intros hd0 hbr hcd ih Γ T f t0 ht hf hg E.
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
  pose proof (guard_unren_app X hg) as hg'.
  assert (eX : rename_context f X =
    case_branch_context ci.(ci_ind) mdecl (rename_predicate f p0) (forget_types br0.(bcontext)) cdecl).
  { subst X. rewrite (rename_case_branch_context_gen _ _ _ _ _ _ (declared_inductive_closed_params hd0)).
    - now rewrite (rename_closed_constructor_body mdecl cdecl f (declared_constructor_closed declc)).
    - unfold forget_types. rewrite length_map. exact (wf_branch_length wfbr).
    - rewrite (wf_predicate_length_pars wfp). exact (declared_minductive_ind_npars (proj1 hd0)). }
  assert (lX : #|X| = #|br0.(bcontext)|) by (subst X; exact (case_branch_context_length wfbr)).
  rewrite eX, lX in hf', hg'.
  destruct (ih _ _ _ _ hbody hf' hg' eq_refl) as [b0' [-> r]].
  exists (tCase ci p0 c0 (firstn i brs0 ++ {| bcontext := br0.(bcontext); bbody := b0' |} :: skipn (S i) brs0)).
  split.
  - cbn [rename]. f_equal. rewrite List.map_app. cbn [List.map]. rewrite List.firstn_map, List.skipn_map. reflexivity.
  - exact (rkn_case_br Σ Γ ci mdecl idecl p0 c0 brs0 i br0 cdecl b0' hd0 hbr0 hcd r).
Qed.

Fixpoint red1a_kn_unren_all Δ t u (r : red1a_kn Σ Δ t u) {struct r} : Punr_kn Δ t u.
Proof.
  pose (onone := fix aux Ξ l l' (o : OnOne2 (red1a_kn Σ Ξ) l l') {struct o}
      : OnOne2 (RPkn Ξ) l l' :=
    match o in OnOne2 _ l l' return OnOne2 (RPkn Ξ) l l' with
    | OnOne2_hd hd hd' tl s => @OnOne2_hd _ _ hd hd' tl (s, red1a_kn_unren_all _ _ _ s)
    | OnOne2_tl hd tl tl' o' => @OnOne2_tl _ _ hd tl tl' (aux Ξ tl tl' o')
    end).
  destruct r.
  - exact (ukn_red1a _ _ _ r).
  - exact (ukn_sing _ _ _ _ _ d r).
  - eapply ukn_quot_lift; eassumption.
  - eapply ukn_quot_ind; eassumption.
  - exact (ukn_prod_l _ _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
  - exact (ukn_prod_r _ _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
  - exact (ukn_lam_l _ _ _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
  - exact (ukn_lam_r _ _ _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
  - exact (ukn_let_d _ _ _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
  - exact (ukn_let_ty _ _ _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
  - exact (ukn_let_b _ _ _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
  - exact (ukn_app_l _ _ _ _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
  - exact (ukn_app_r _ _ _ _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
  - exact (ukn_ind_arg _ _ _ _ _ (onone _ _ _ o)).
  - exact (ukn_construct_arg _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (ukn_case_par _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (ukn_case_ind _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (ukn_case_ret _ _ _ _ _ _ _ _ d (red1a_kn_unren_all _ _ _ r)).
  - exact (ukn_case_scr _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
  - eapply ukn_case_br; [eassumption|eassumption|eassumption|exact (red1a_kn_unren_all _ _ _ r)].
  - exact (ukn_proj_c _ _ _ _ _ _ _ (red1a_kn_unren_all _ _ _ r)).
Qed.


Theorem red1a_kn_unrename {Γ Δ f t u T} : ren_b Γ Δ f -> guard_unren (Σ := Σ) Γ Δ f -> typing Σ Γ t T ->
  red1a_kn Σ Δ (rename f t) u -> ∑ u0, (u = rename f u0) × red1a_kn Σ Γ t u0.
Proof. intros hf hg ht r. exact (red1a_kn_unren_all _ _ _ r Γ T f t ht hf hg eq_refl). Qed.

End UnrenameKn.
