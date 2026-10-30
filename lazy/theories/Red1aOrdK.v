(* Distributed under the terms of the MIT license. *)
(** * Red1aOrdK.v — the element order on sides with their η-set (plan §2.13, K4')

    An element is a SIDE [(Γ, E, s) : ecterm]: the term [s] in its context
    [Γ] with the run's η-variables [E] (plan §2.13 F5/F6).  Its strict steps
    ([ostep_E]) are a [red1a_k] step of the side, or an [olt_k]-descendant
    of its CORE ([isub_core], [ValueTreeMeasure.core]: the trailing η-frames
    stripped).  Its weak steps are the six [image]s: weakening, retyping
    along a context conversion, growing [E], the η-image [lift0 1 s · x],
    the [peta] projection image, and composition.

    The order of the measure: [W y x] ([y] an image of [x], or [olt_E]-below
    one), [Sx y x] ([olt_E]-below an image), [ele := W*], [elt := W*;Sx;W*].
    [Acc_elt]: [elt] is well founded below every typed element, from [SN_k]
    ([Red1aK.Acc_sub_red_k]) — every [ostep_E] step of an image is the
    image of an [ostep_E] step ([chase_step]): the weakening and retype
    images by [Red1aKStrengthen.red1a_k_unrename] and the unrenaming of
    [isub]; the η-image by [frames_step_k] (a step of the lifted side, or the
    β consuming the η-variable, which lands in the retype image of the λ's
    body: [eta_beta_retype]); the projection image by [frames_step_k].

    (K5' deleted [Red1aOrdRen.v], the order on bare cores up to renaming,
    which this file replaces; the core itself is [ValueTreeCore.v].) *)

From Stdlib Require Import List Arith Lia Relations Wellfounded.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec
  PCUICLiftSubst PCUICSigmaCalculus PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICTelescopeWf PCUICOnFreeVars PCUICOnOne PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Syntax Require Import PCUICRenameDef.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICWeakeningConv PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICClosedTyp.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete PCUICNormalSound.
From MetaRocq.PCUIC Require PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICAnnotatedCumulTyping.
From MetaRocq.SafeChecker Require TemplateElaborationCompleteness.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalComparisonInduction.
Import TypingCertificates.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
From MetaRocq.LazyLegacy Require TemplateConversionFoundationsFuel.
Import TemplateConversionFoundations.TemplateConversionCase.
From MetaRocq.Lazy Require EngineSpec Normalization.
From MetaRocq.Lazy Require Import OriginTyped Red1aRename Red1aStrengthen Red1aOrd Red1aK Red1aKTyping Red1aKStrengthen
  ValueTreeCore.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".

(** ** 1. Syntactic preliminaries *)

Definition Eshift (n : nat) (E : nat -> bool) : nat -> bool := fun i => if i <? n then false else E (i - n).

(** [Eins k n E]: [n] fresh non-η variables inserted at depth [k]. *)
Definition Eins (k n : nat) (E : nat -> bool) : nat -> bool :=
  fun i => if i <? k then E i else if i <? k + n then false else E (i - n).

Ltac ltb_cases :=
  repeat match goal with |- context [?a <? ?b] => destruct (Nat.ltb_spec a b) end;
  try lia; try reflexivity; try (f_equal; lia).

Lemma Eins_Eshift k n m E i : Eins (m + k) n (Eshift m E) i = Eshift m (Eins k n E) i.
Proof. unfold Eins, Eshift. ltb_cases. Qed.

Lemma Eshift_add n m E i : Eshift n (Eshift m E) i = Eshift (n + m) E i.
Proof. unfold Eshift. ltb_cases. Qed.

Lemma Eshift_0 E i : Eshift 0 E i = E i.
Proof. unfold Eshift. cbn. now rewrite Nat.sub_0_r. Qed.

Lemma rename_shift0 f t : rename f t = rename (shiftn 0 f) t.
Proof. apply rename_ext. intros i. symmetry. apply shiftn0. Qed.

Lemma rename_context_one f d : rename_context f [d] = [map_decl (rename f) d].
Proof.
  rewrite (rename_context_snoc0 f [] d). cbn. unfold rename_decl, snoc. f_equal.
  apply map_decl_ext. intros t. apply rename_ext. intros i. exact (shiftn0 f i).
Qed.

(** η-reduction of the η-image's β: [(lift 1 1 e){0 := tRel 0} = e]. *)
Lemma subst_rel0_lift_id e : (lift 1 1 e) {0 := tRel 0} = e.
Proof.
  rewrite lift_rename, rename_inst. unfold subst1. rewrite subst_inst_aux, inst_assoc.
  transitivity e.[ids]; [|apply subst_ids]. apply inst_ext. intros [|i].
  - reflexivity.
  - unfold lift_renaming, ren, Upn, subst_compose, up. cbn.
    destruct (Nat.leb_spec 1 (S i)); [|lia]. cbn. now rewrite Nat.sub_0_r.
Qed.

(** [core] commutes with a renaming that carries [E] to [E']. *)
Lemma core_rename {Σ : global_env} {f E E'} : (forall i, E' (f i) = E i) ->
  forall t, core Σ E' (rename f t) = option_map (rename f) (core Σ E t).
Proof.
  intros hE. induction t; cbn; try reflexivity.
  - rewrite hE. destruct (E n); reflexivity.
  - destruct t4; cbn; try reflexivity. rewrite hE. destruct (E n); [exact IHt3|reflexivity].
  - destruct (peta Σ p); [exact IHt|reflexivity].
Qed.

Lemma core_Eext {Σ : global_env} {E E'} : (forall i, E i = E' i) -> forall t, core Σ E t = core Σ E' t.
Proof.
  intros hE. induction t; cbn; try reflexivity.
  - now rewrite hE.
  - destruct t4; cbn; try reflexivity. rewrite hE. destruct (E' n); [exact IHt3|reflexivity].
  - destruct (peta Σ p); [exact IHt|reflexivity].
Qed.

(** ** 2. Unrenaming the [olt_k] order *)

Section Unren.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}.

Definition ctyped (x : cterm) : Prop := ∥ ∑ T, typing Σ (fst x) (snd x) T ∥.

Ltac fin_ctx Ξ t1 hsub hty :=
  exists Ξ, t1; split; [first [reflexivity|rewrite rename_context_one; reflexivity]|];
  split; [first [reflexivity|apply rename_shift0]|]; split; [exact hsub|sq; eexists; exact hty].

(** A subterm of a renamed term is the renaming of a subterm, in the
    renamed context extension. *)
Lemma isub_unren_ctx {Γ t T Δ f Δy ty} : typing Σ Γ t T -> isub Σ (Δy, ty) (Δ, rename f t) ->
  exists Ξ t1, Δy = Δ ,,, rename_context f Ξ /\ ty = rename (shiftn #|Ξ| f) t1 /\
    isub Σ (Γ ,,, Ξ, t1) (Γ, t) /\ ctyped (Γ ,,, Ξ, t1).
Proof.
  intros ht H. remember (Δy, ty) as y eqn:Ey. remember (Δ, rename f t) as x eqn:Ex.
  destruct H; injection Ex as -> E; injection Ey as <- <-;
    destruct t as [ n0 | id0 | ev0 l0 | u0 | xna xsA xsB xA xB | xna xsA xsB xA xB xt | xna xsB xb xB xt xT
                  | xna xsA xsB xA xB xu xv | xk xui | xind xui xargs | xind xn xui xargs | xci xp xc xbrs
                  | xpr xui xpars xs xc | xmfix xidx | xmfix xidx | xprim ];
    cbn in E; try discriminate E; injection E; intros; subst;
    try (match goal with c0 : case_info |- _ => rename c0 into cci end).
  - fin_ctx (@nil context_decl) xA (is_prod_l Σ Γ xna xsA xsB xA xB) (unlift_TypUniv (annotated_prod_decl ht)).
  - fin_ctx [vass xna xsA xA] xB (is_prod_r Σ Γ xna xsA xsB xA xB) (inversion_Prod_codom ht).
  - fin_ctx (@nil context_decl) xA (is_lam_l Σ Γ xna xsA xsB xA xB xt)
      (unlift_TypUniv (fst (ComputationalSoundness.annotated_lambda_parts ht))).
  - fin_ctx [vass xna xsA xA] xt (is_lam_r Σ Γ xna xsA xsB xA xB xt)
      (snd (snd (ComputationalSoundness.annotated_lambda_parts ht))).
  - fin_ctx (@nil context_decl) xb (is_let_d Σ Γ xna xsB xb xB xt xT) (unlift_TermTyp (fst (annotated_let_body ht))).
  - fin_ctx (@nil context_decl) xB (is_let_ty Σ Γ xna xsB xb xB xt xT) (unlift_TypUniv (fst (annotated_let_body ht))).
  - fin_ctx [vdef xna xsB xb xB] xt (is_let_b Σ Γ xna xsB xb xB xt xT) (snd (annotated_let_body ht)).
  - fin_ctx (@nil context_decl) xu (is_app_l Σ Γ xna xsA xsB xA xB xu xv) (annotated_app_head ht).
  - fin_ctx (@nil context_decl) xv (is_app_r Σ Γ xna xsA xsB xA xB xu xv) (annotated_app_argument ht).
  - destruct (nth_error_map_inv _ _ _ _ H) as (a0 & h0 & ->).
    destruct (inversion_tInd ht) as [md [id [_ [_ [_ hi]]]]].
    destruct (nth_error_all h0 (ctx_inst_typed hi)) as [T0 h0t].
    fin_ctx (@nil context_decl) a0 (is_ind_arg Σ Γ xind xui xargs i a0 h0) h0t.
  - destruct (nth_error_map_inv _ _ _ _ H) as (a0 & h0 & ->).
    destruct (inversion_tConstruct ht) as [md [id [cd [_ [_ [_ hi]]]]]].
    destruct (nth_error_all h0 (ctx_inst_typed hi)) as [T0 h0t].
    fin_ctx (@nil context_decl) a0 (is_construct_arg Σ Γ xind xn xui xargs i a0 h0) h0t.
  - cbn in H. destruct (nth_error_map_inv _ _ _ _ H) as (a0 & h0 & ->).
    destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    pose proof (template_case_parameters wfΣ hd hs) as pw.
    destruct (nth_error_all h0 (ctx_inst_typed pw)) as [T0 h0t].
    fin_ctx (@nil context_decl) a0 (is_case_par Σ Γ cci xp xc xbrs i a0 h0) h0t.
  - cbn in H. destruct (nth_error_map_inv _ _ _ _ H) as (a0 & h0 & ->).
    destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    destruct hs as [_ _ _ _ _ _ _ ind_inst _ _ _ _].
    destruct (nth_error_all h0 (snd (All_app (ctx_inst_typed ind_inst)))) as [T0 h0t].
    fin_ctx (@nil context_decl) a0 (is_case_ind Σ Γ cci xp xc xbrs i a0 h0) h0t.
  - destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    destruct (declared_inductive_unique wfΣ hd H) as [-> ->].
    destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
    exists (case_predicate_context cci.(ci_ind) mdecl idecl xp), (preturn xp). split.
    + rewrite (rename_case_predicate_context (Σ := Σ) (wfΣ := wfΣ) (f := f) H wfp). reflexivity.
    + split; [rewrite (case_predicate_context_length (ci := cci) wfp); reflexivity|].
      split; [exact (is_case_ret Σ Γ cci mdecl idecl xp xc xbrs H)|sq; eexists; exact hp].
  - destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    fin_ctx (@nil context_decl) xc (is_case_scr Σ Γ cci xp xc xbrs) hc.
  - destruct (nth_error_map_inv _ _ _ _ H0) as (br0 & hbr0 & ->).
    destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    destruct (declared_inductive_unique wfΣ hd H) as [-> ->].
    destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
    destruct hb as [wfb hbt].
    destruct (All2i_nth_error hbt H1 hbr0) as [he [hw [hbody hty]]].
    rewrite case_branch_type_fst in hbody.
    pose proof (wf_branches_nth wfb H1 hbr0) as wfbr.
    assert (declc : declared_constructor Σ (cci.(ci_ind), i) mdecl idecl cdecl) by (split; assumption).
    set (X := case_branch_context cci.(ci_ind) mdecl xp (forget_types br0.(bcontext)) cdecl) in hbody.
    assert (eX : rename_context f X =
      case_branch_context cci.(ci_ind) mdecl (rename_predicate f xp) (forget_types br0.(bcontext)) cdecl).
    { subst X. rewrite (rename_case_branch_context_gen _ _ _ _ _ _ (declared_inductive_closed_params H)).
      - now rewrite (rename_closed_constructor_body mdecl cdecl f (declared_constructor_closed declc)).
      - unfold forget_types. rewrite length_map. exact (wf_branch_length wfbr).
      - rewrite (wf_predicate_length_pars wfp). exact (declared_minductive_ind_npars (proj1 H)). }
    assert (lX : #|X| = #|br0.(bcontext)|) by (subst X; exact (case_branch_context_length wfbr)).
    exists X, (bbody br0). split; [rewrite eX; reflexivity|]. split; [rewrite lX; reflexivity|].
    split; [exact (is_case_br Σ Γ cci mdecl idecl xp xc xbrs i br0 cdecl H hbr0 H1)|sq; eexists; exact hbody].
  - destruct (inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    fin_ctx (@nil context_decl) xc (is_proj_c Σ Γ xpr xui xpars xs xc) hc.
  - destruct (nth_error_map_inv _ _ _ _ H) as (d0 & h0 & ->).
    destruct (inversion_tFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
    pose proof (nth_error_all h0 htys) as hd0.
    fin_ctx (@nil context_decl) (dtype d0) (is_fix_ty Σ Γ xmfix xidx i d0 h0) (unlift_TypUniv hd0).
  - destruct (nth_error_map_inv _ _ _ _ H) as (d0 & h0 & ->).
    destruct (inversion_tFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
    pose proof (nth_error_all h0 hbods) as hd0.
    exists (fix_context xmfix), (dbody d0). split; [rewrite <- rename_fix_context; reflexivity|].
    split; [rewrite fix_context_length; reflexivity|].
    split; [exact (is_fix_body Σ Γ xmfix xidx i d0 h0)|sq; eexists; exact (unlift_TermTyp hd0)].
  - destruct (nth_error_map_inv _ _ _ _ H) as (d0 & h0 & ->).
    destruct (inversion_tCoFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
    pose proof (nth_error_all h0 htys) as hd0.
    fin_ctx (@nil context_decl) (dtype d0) (is_cofix_ty Σ Γ xmfix xidx i d0 h0) (unlift_TypUniv hd0).
  - destruct (nth_error_map_inv _ _ _ _ H) as (d0 & h0 & ->).
    destruct (inversion_tCoFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
    pose proof (nth_error_all h0 hbods) as hd0.
    exists (fix_context xmfix), (dbody d0). split; [rewrite <- rename_fix_context; reflexivity|].
    split; [rewrite fix_context_length; reflexivity|].
    split; [exact (is_cofix_body Σ Γ xmfix xidx i d0 h0)|sq; eexists; exact (unlift_TermTyp hd0)].
Qed.

Lemma rename_id_fun t : rename (fun i => i) t = t.
Proof. exact (rename_ren_id t). Qed.

(** One [ostep_k] step of a renamed term is the renaming of one, in a
    renamed context extension. *)
Lemma ostep_k_unren {Γ c T Δ f y} : typing Σ Γ c T -> ren_b Γ Δ f -> guard_unren (Σ := Σ) Γ Δ f ->
  ostep_k Σ y (Δ, rename f c) ->
  exists Ξ t1, fst y = Δ ,,, rename_context f Ξ /\ snd y = rename (shiftn #|Ξ| f) t1 /\
    ostep_k Σ (Γ ,,, Ξ, t1) (Γ, c) /\ ctyped (Γ ,,, Ξ, t1).
Proof.
  destruct y as [Δy ty]. intros ht hf hg [[e [r]]|hs]; cbn in *.
  - subst Δy. destruct (red1a_k_unrename wfΣ hf hg ht r) as [u0 [-> r0]].
    exists [], u0. split; [reflexivity|]. split; [apply rename_shift0|]. split.
    + left. split; [reflexivity|sq; exact r0].
    + sq. exists T. exact (red1a_k_typing wfΣ hInj _ _ _ _ ht r0).
  - destruct (isub_unren_ctx ht hs) as (Ξ & t1 & -> & -> & hs1 & hty).
    exists Ξ, t1. split; [reflexivity|]. split; [reflexivity|]. split; [right; exact hs1|exact hty].
Qed.

Lemma olt_k_unren {y x} : olt_k Σ y x -> forall Γ c T Δ f, x = (Δ, rename f c) -> typing Σ Γ c T ->
  ren_b Γ Δ f -> guard_unren (Σ := Σ) Γ Δ f ->
  exists Ξ t1, fst y = Δ ,,, rename_context f Ξ /\ snd y = rename (shiftn #|Ξ| f) t1 /\
    olt_k Σ (Γ ,,, Ξ, t1) (Γ, c) /\ ctyped (Γ ,,, Ξ, t1).
Proof.
  induction 1 as [y x H|y z x _ IH1 _ IH2]; intros Γ c T Δ f -> ht hf hg.
  - destruct (ostep_k_unren ht hf hg H) as (Ξ & t1 & e1 & e2 & hs & hty).
    exists Ξ, t1. split; [exact e1|]. split; [exact e2|]. split; [apply t_step; exact hs|exact hty].
  - destruct (IH2 Γ c T Δ f eq_refl ht hf hg) as (Ξ1 & t1 & e1 & e2 & hs1 & [[T1 ht1]]).
    destruct z as [Δz tz]; cbn in e1, e2; subst Δz tz.
    destruct (IH1 (Γ ,,, Ξ1) t1 T1 (Δ ,,, rename_context f Ξ1) (shiftn #|Ξ1| f) eq_refl ht1
      (ren_b_ctx Ξ1 hf) (guard_unren_app Ξ1 hg)) as (Ξ2 & t2 & e3 & e4 & hs2 & hty2).
    exists (Ξ1 ,,, Ξ2), t2. split; [|split; [|split]].
    + rewrite e3, rename_context_app, app_context_assoc. reflexivity.
    + rewrite e4. apply rename_ext. intros i. rewrite shiftn_add, app_context_length. reflexivity.
    + rewrite app_context_assoc. eapply t_trans; eassumption.
    + rewrite app_context_assoc. exact hty2.
Qed.

(** Typing along the order (subject reduction for [red1a_k], typed subterms). *)
Lemma isub_ctyped y x : ctyped x -> isub Σ y x -> ctyped y.
Proof.
  destruct x as [Γ t], y as [Δy ty]. intros [[T ht]] H. cbn in ht.
  rewrite <- (rename_id_fun t) in H.
  destruct (isub_unren_ctx ht H) as (Ξ & t1 & -> & -> & _ & hty).
  rewrite rename_context_id_fun, rename_shiftn_id. exact hty.
Qed.

Lemma ostep_k_ctyped y x : ctyped x -> ostep_k Σ y x -> ctyped y.
Proof.
  intros h [[e [r]]|hs]; [|exact (isub_ctyped _ _ h hs)].
  destruct h as [[T ht]]. destruct x as [Γ t], y as [Δ u]; cbn in *. subst Δ.
  sq. exists T. exact (red1a_k_typing wfΣ hInj _ _ _ _ ht r).
Qed.

Lemma olt_k_ctyped y x : ctyped x -> olt_k Σ y x -> ctyped y.
Proof.
  intros h H. induction H as [y x H|y z x _ IH1 _ IH2]; [exact (ostep_k_ctyped _ _ h H)|].
  exact (IH1 (IH2 h)).
Qed.

Lemma ole_k_ctyped y x : ctyped x -> ole_k Σ y x -> ctyped y.
Proof.
  intros h H. induction H as [y x H|x|y z x _ IH1 _ IH2]; [exact (ostep_k_ctyped _ _ h H)|exact h|].
  exact (IH1 (IH2 h)).
Qed.

(** Contexts only grow along the order. *)
Lemma isub_ctx y x : isub Σ y x -> exists Ξ, fst y = fst x ,,, Ξ.
Proof.
  destruct 1; cbn;
    first [exists []; reflexivity | eexists [_]; reflexivity | eexists; reflexivity].
Qed.

Lemma olt_k_ctx y x : olt_k Σ y x -> exists Ξ, fst y = fst x ,,, Ξ.
Proof.
  induction 1 as [y x [[e _]|H]|y z x _ [Ξ1 e1] _ [Ξ2 e2]].
  - exists []. exact e.
  - exact (isub_ctx _ _ H).
  - exists (Ξ2 ,,, Ξ1). rewrite e1, e2, app_context_assoc. reflexivity.
Qed.

End Unren.

(** ** 3. Steps under passive frames, and the β of the η-image *)

Section Frames.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).

(** An assumption has no [red1a_k] step. *)
Lemma red1a_k_assum {Γ i d u} : nth_error Γ i = Some d -> d.(decl_body) = None -> red1a_k Σ Γ (tRel i) u -> False.
Proof.
  intros e hb r. remember (tRel i) as X eqn:EX. destruct r; try discriminate EX. subst t.
  destruct (red1a_rel_body Γ i u r) as (d' & b & e' & eb). rewrite e in e'. injection e' as <-. congruence.
Qed.

Lemma pfs_ok_one E f : pf_ok Σ E f = true -> pfs_ok Σ E [f].
Proof. unfold pfs_ok. cbn. intros ->. reflexivity. Qed.

(** [ValueTreeMeasure.frames_step] for [red1a_k]: [rk_sing] is never the
    step of an application or projection node, [rk_app_r] would step
    an η-variable, an assumption, and [rk_quot_lift]/[rk_quot_ind] at an
    η-frame would match on the η-variable, which is not a [Quot.mk] spine
    (a quotient step inside [h] is the first disjunct, by [rk_app_l]). *)
Lemma frames_step_k {Γ E} (hE : eassum E Γ) : forall zs h u T, pfs_ok Σ E zs -> typing Σ Γ (plug zs h) T ->
  red1a_k Σ Γ (plug zs h) u ->
  (∑ h', red1a_k Σ Γ h h' × (u = plug zs h')) +
  (∑ na sA sB A B e z zs', (h = tLambda na sA sB A B e) × (zs = PApp z :: zs') × (u = plug zs' (e {0 := z.(aa_arg)}))) +
  (∑ p u0 pars s u' args arg zs', (h = tConstruct p.(proj_ind) 0 u' args) × (zs = PProj p u0 pars s :: zs') ×
     (nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg) × (u = plug zs' arg)).
Proof.
  induction zs as [|f zs IH]; intros h u T hz ht r.
  - left. left. exists u. split; [exact r|reflexivity].
  - apply pfs_ok_cons in hz as [hf hz']. cbn in ht, r.
    destruct (IH _ _ _ hz' ht r) as [[[h2 [r2 ->]]|(? & ? & ? & ? & ? & ? & ? & ? & e1 & _)]|(? & ? & ? & ? & ? & ? & ? & ? & e1 & _)];
      [|destruct f; discriminate e1|destruct f; discriminate e1].
    destruct (plug_typed wfΣ zs _ _ ht) as [T1 ht1].
    remember (plug1 f h) as X eqn:EX. destruct r2.
    + (* a [red1a] step: [frames_step] on the one frame *)
      subst. destruct (frames_step wfΣ hInj hE [f] h _ T1 (pfs_ok_one E f hf) ht1 r0)
        as [[[h' [r' ->]]|(na & sA & sB & A & B & e & z & zs' & -> & ez & ->)]|(p & u0 & pars & s & u' & args & arg & zs' & -> & ez & ea & ->)].
      * left. left. exists h'. split; [exact (rk_red1a Σ Γ h h' r')|reflexivity].
      * injection ez as -> <-. left. right. exists na, sA, sB, A, B, e, z, zs. repeat split.
      * injection ez as -> <-. right. exists p, u0, pars, s, u', args, arg, zs. repeat split. exact ea.
    + destruct f; discriminate EX.
    + (* quot_lift / quot_ind at the root: the matched node would be the
         η-variable, not a [Quot.mk] spine *)
      destruct f as [z|]; cbn in EX; [|discriminate EX]. unfold mkApp in EX.
      injection EX as _ _ _ _ _ _ e7. exfalso. unfold pf_ok, evar_arg in hf.
      rewrite <- e7 in hf. match goal with H : aa_arg _ = mkApps _ _ |- _ => rewrite H in hf end.
      discriminate hf.
    + destruct f as [z|]; cbn in EX; [|discriminate EX]. unfold mkApp in EX.
      injection EX as _ _ _ _ _ _ e7. exfalso. unfold pf_ok, evar_arg in hf.
      rewrite <- e7 in hf. match goal with H : aa_arg _ = mkApps _ _ |- _ => rewrite H in hf end.
      discriminate hf.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + (* app_l *) destruct f as [z|]; [|discriminate EX]. cbn in EX. unfold mkApp in EX. injection EX as -> -> -> -> -> -> ->.
      left. left. exists f'. split; [exact r2|]. destruct z; reflexivity.
    + (* app_r: the argument is an η-variable *)
      destruct f as [z|]; [|discriminate EX]. cbn in EX. unfold mkApp in EX. injection EX as -> -> -> -> -> -> ->.
      exfalso. unfold pf_ok, evar_arg in hf. destruct (aa_arg z) eqn:ei; try discriminate hf.
      destruct (hE _ hf) as (d & e & eb). exact (red1a_k_assum e eb r2).
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + (* proj_c *) destruct f as [|p0 u0 pars0 s0]; [discriminate EX|]. cbn in EX. injection EX as -> -> -> -> ->.
      left. left. exists c'. split; [exact r2|reflexivity].
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
Qed.

End Frames.

Section EtaBeta.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** The β of the η-image [lift0 1 (λy:A₀. e₀) · x] lands on [e₀] in
    [Γ ,, x:dom], which converts to the λ's own [Γ ,, y:A₀]: [dom ≡ A₀] in
    [Γ] by product injectivity, the type of [x], and strengthening. *)
Lemma eta_beta_retype {Γ na s dom na' sA sB A B na0 sA0 sB0 A0 B0 e0 T U} :
  typing Σ (Γ ,, vass na s dom)
    (tApp na' sA sB A B (tLambda na0 sA0 sB0 (lift0 1 A0) (lift 1 1 B0) (lift 1 1 e0)) (tRel 0)) T ->
  typing Σ Γ (tLambda na0 sA0 sB0 A0 B0 e0) U ->
  PCUICContextConversionTyp.cumul_ctx_pb Conv Σ (Γ ,, vass na s dom) (Γ ,, vass na0 sA0 A0) ×
  wf_local Σ (Γ ,, vass na0 sA0 A0).
Proof.
  intros ht hl.
  pose proof (typing_wf_local ht) as wx.
  apply All_local_env_tip in wx as [wΓ hdom].
  destruct hdom as [_ [s1 [hdom1 [es1 hr1]]]]. cbn in es1, hr1, hdom1. subst s1.
  destruct (ComputationalSoundness.annotated_lambda_parts hl) as [hjl [_ he0]].
  destruct hjl as [_ [s2 [hA0 [es2 hr2]]]]. cbn in es2, hr2, hA0. subst s2.
  destruct (PCUICNormalSound.inversion_App_parts ht) as [hj [hB [hf ha]]].
  destruct (ComputationalSoundness.annotated_lambda_parts hf) as [hj' [hB' _]].
  destruct (property1_product_injective hInj _ na' na0 sA sA0 sB sB0 A (lift0 1 A0) B (lift 1 1 B0)
    _ _ _ (type_Prod Σ _ na' A B sA sB hj hB) (type_Prod Σ _ na0 (lift0 1 A0) (lift 1 1 B0) sA0 sB0 hj' hB')
    (ComputationalSoundness.beta_annotations_product_comparison wfΣ ht)) as [_ [_ [_ [_ [_ [cA _]]]]]].
  (* the type of [x] *)
  assert (hdomx : typing Σ (Γ ,, vass na s dom) (lift0 1 dom) (tSort s)).
  { exact (@PCUICWeakeningTyp.weakening_typing _ _ _ _ _ wfΣ Γ [] [vass na s dom] dom (tSort s) (typing_wf_local ht) hdom1). }
  assert (hrel : typing Σ (Γ ,, vass na s dom) (tRel 0) (lift0 1 dom)).
  { exact (type_Rel Σ _ 0 (vass na s dom) (typing_wf_local ht) eq_refl). }
  pose proof (ComputationalSoundness.typing_types_comparison wfΣ hrel ha hdomx) as c1.
  pose proof (PCUICNormalSound.conversion_retype wfΣ cA (cumul_typing wfΣ _ _ _ _ _ c1).2) as c2.
  pose proof (cumul_Trans typing Σ _ Conv _ _ _ _ (wf_local_closed_context (typing_wf_local ht)) c1 c2) as c3.
  (* the sorts agree *)
  assert (hA0x : typing Σ (Γ ,, vass na s dom) (lift0 1 A0) (tSort sA0)).
  { exact (@PCUICWeakeningTyp.weakening_typing _ _ _ _ _ wfΣ Γ [] [vass na s dom] A0 (tSort sA0) (typing_wf_local ht) hA0). }
  pose proof (PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj (cumul_typing wfΣ _ _ _ _ _ c3).2 hA0x) as cs.
  assert (hA0s : typing Σ Γ A0 (tSort s)).
  { apply (PCUICContextConversionTyp.typing_sort_move (PCUICWfUniverses.typing_wf_sort wfΣ hA0)
      (PCUICWfUniverses.typing_wf_sort wfΣ hdom1)); [|exact wΓ|exact hA0].
    symmetry. exact cs. }
  pose proof (cumulSpec0_strengthen_sort wfΣ hNorm hInj hComparison (Γ := Γ) (Δ := [vass na s dom]) (Γ' := [])
    hdom1 hA0s (typing_wf_local ht) c3) as cdom.
  split; [|exact (typing_wf_local he0)].
  apply (TemplateElaborationCompleteness.reconstruction_context_assumption wfΣ
    (PCUICContextConversionTyp.cumul_ctx_pb_refl wΓ)); [|exact cs|exact cdom].
  unfold eq_binder_annot. rewrite <- hr1, <- hr2. exact (PCUICNormalComplete.compare_sort_relevance _ _ _ cs).
Qed.

End EtaBeta.

(** ** 4. Elements and their strict steps *)

Definition ecterm : Type := context * (nat -> bool) * term.        (* (Γ, E, s) *)
Definition eΓ (x : ecterm) : context := fst (fst x).
Definition eE (x : ecterm) : nat -> bool := snd (fst x).
Definition et (x : ecterm) : term := snd x.
Definition eπ (x : ecterm) : cterm := (eΓ x, et x).

Lemma Eshift_ext n m E : n = m -> forall i, Eshift n E i = Eshift m E i.
Proof. now intros ->. Qed.

Lemma Eshift_mono n E E' : (forall i, E i = true -> E' i = true) -> forall i, Eshift n E i = true -> Eshift n E' i = true.
Proof. intros h i. unfold Eshift. destruct (i <? n); [discriminate|apply h]. Qed.

Lemma olt_k_ole_k {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} x y z :
  olt_k Σ x y -> ole_k Σ y z -> olt_k Σ x z.
Proof.
  intros h1 h2. induction h2 as [y z h|y|y w z _ IH1 _ IH2] in x, h1 |- *.
  - eapply t_trans; [exact h1|apply t_step; exact h].
  - exact h1.
  - exact (IH2 _ (IH1 _ h1)).
Qed.

(** The core only shrinks when [E] grows. *)
Lemma core_mono {Σ : global_env_ext} {E E'} Γ : (forall i, E i = true -> E' i = true) ->
  forall t c', core Σ E' t = Some c' -> exists c, core Σ E t = Some c /\ ole Σ (Γ, c') (Γ, c).
Proof.
  intros hE. induction t; intros c' e; cbn in e |- *;
    try (injection e as <-; eexists; split; [reflexivity|apply rt_refl]).
  - destruct (E' n) eqn:e1; [discriminate|]. injection e as <-.
    destruct (E n) eqn:e2; [rewrite (hE _ e2) in e1; discriminate|]. eexists; split; [reflexivity|apply rt_refl].
  - destruct t4; try (injection e as <-; eexists; split; [reflexivity|apply rt_refl]).
    destruct (E' n) eqn:e1.
    + destruct (E n) eqn:e2.
      * exact (IHt3 _ e).
      * eexists; split; [reflexivity|]. eapply rt_trans; [exact (core_ole E' Γ _ _ e)|].
        apply rt_step. right. apply is_app_l.
    + injection e as <-. destruct (E n) eqn:e2; [rewrite (hE _ e2) in e1; discriminate|].
      eexists; split; [reflexivity|apply rt_refl].
  - destruct (peta Σ p); [exact (IHt _ e)|injection e as <-; eexists; split; [reflexivity|apply rt_refl]].
Qed.

Section Elements.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** The neutral injectivity [red1a_k]'s subject reduction reads (the
    quotient reducts' retyping, [Red1aKQuot]) is a component of
    [hComparison]: no new hypothesis. *)
#[local] Instance elements_heads : LazyHeads Σ := Build_LazyHeads _ _ _ (comparison_neutral_injectivity hComparison).

Definition typed (x : ecterm) : Prop := ∥ ∑ T, typing Σ (eΓ x) (et x) T ∥.

(** [y] is an [olt_k]-descendant of the core of [x]; under [k] binders its
    η-set is [x]'s shifted by [k]. *)
Definition isub_core (y x : ecterm) : Prop :=
  exists c, core Σ (eE x) (et x) = Some c /\ olt_k Σ (eΓ y, et y) (eΓ x, c) /\
    forall i, eE y i = Eshift (#|eΓ y| - #|eΓ x|) (eE x) i.

Definition ostep_E (y x : ecterm) : Prop :=
  (eΓ y = eΓ x /\ (forall i, eE y i = eE x i) /\ ∥ red1a_k Σ (eΓ x) (et x) (et y) ∥) \/ isub_core y x.
Definition olt_E : ecterm -> ecterm -> Prop := clos_trans ecterm ostep_E.
Definition ole_E : ecterm -> ecterm -> Prop := clos_refl_trans ecterm ostep_E.

Lemma ostep_E_olt_k y x : ostep_E y x -> olt_k Σ (eπ y) (eπ x).
Proof.
  intros [(e & _ & r)|(c & ec & h & _)]; unfold eπ.
  - rewrite e. exact (olt_k_red Σ _ _ _ r).
  - eapply olt_k_ole_k; [exact h|]. apply ole_ole_k. exact (core_ole _ _ _ _ ec).
Qed.

Lemma olt_E_olt_k y x : olt_E y x -> olt_k Σ (eπ y) (eπ x).
Proof.
  induction 1 as [y x h|y z x _ IH1 _ IH2]; [exact (ostep_E_olt_k _ _ h)|]. eapply t_trans; eassumption.
Qed.

Lemma Acc_olt_E_from a : Acc (olt_k Σ) a -> forall x, eπ x = a -> Acc olt_E x.
Proof.
  induction 1 as [a _ IH]. intros x <-. constructor. intros y hy.
  exact (IH (eπ y) (olt_E_olt_k _ _ hy) y eq_refl).
Qed.

Theorem Acc_olt_E (sn : SN_k Σ) x : typed x -> Acc olt_E x.
Proof.
  intros [[T ht]]. exact (Acc_olt_E_from _ (Acc_sub_red_k Σ sn _ _ _ ht) x eq_refl).
Qed.

(** Typing along the order. *)
Lemma core_ctyped {Γ E t c} : ctyped (Σ := Σ) (Γ, t) -> core Σ E t = Some c -> ctyped (Σ := Σ) (Γ, c).
Proof.
  intros [[T ht]] ec. destruct (core_decomp E t c ec) as [zs [e _]]. cbn in ht. subst t.
  destruct (plug_typed wfΣ zs _ _ ht) as [T' h']. sq. exists T'. exact h'.
Qed.

Lemma ostep_E_typed y x : typed x -> ostep_E y x -> typed y.
Proof.
  intros h [(e & _ & [r])|(c & ec & hlt & _)].
  - destruct h as [[T ht]]. sq. exists T. rewrite e. exact (red1a_k_typing wfΣ hInj _ _ _ _ ht r).
  - exact (olt_k_ctyped wfΣ hInj _ _ (core_ctyped (Γ := eΓ x) h ec) hlt).
Qed.

Lemma olt_E_typed y x : typed x -> olt_E y x -> typed y.
Proof. intros h H. induction H as [y x H|y z x _ IH1 _ IH2]; [exact (ostep_E_typed _ _ h H)|exact (IH1 (IH2 h))]. Qed.

Lemma ole_E_typed y x : typed x -> ole_E y x -> typed y.
Proof.
  intros h H. induction H as [y x H|x|y z x _ IH1 _ IH2]; [exact (ostep_E_typed _ _ h H)|exact h|exact (IH1 (IH2 h))].
Qed.

(** ** 5. Images *)

Inductive image : ecterm -> ecterm -> Prop :=
| img_weaken Γ Γ' Δ E t : assumption_context Δ -> wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') ->
    image (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ', Eins #|Γ'| #|Δ| E, lift #|Δ| #|Γ'| t) (Γ ,,, Γ', E, t)
| img_retype Γ Γ' E t : PCUICContextConversionTyp.cumul_ctx_pb Conv Σ Γ' Γ -> wf_local Σ Γ' ->
    (forall i d d', nth_error Γ i = Some d -> nth_error Γ' i = Some d' -> d.(decl_body) = d'.(decl_body)) ->
    image (Γ', E, t) (Γ, E, t)
| img_E Γ E E' t : (forall i, E i = true -> E' i = true) -> image (Γ, E', t) (Γ, E, t)
| img_eta Γ E na s dom na' sA sB A B t T : wf_local Σ (Γ ,, vass na s dom) ->
    typing Σ (Γ ,, vass na s dom) (tApp na' sA sB A B (lift0 1 t) (tRel 0)) T ->
    image (Γ ,, vass na s dom, Eη E, tApp na' sA sB A B (lift0 1 t) (tRel 0)) (Γ, E, t)
| img_proj Γ E p u pars s n T : peta Σ p = true -> typing Σ Γ (tProj p u pars s n) T ->
    image (Γ, E, tProj p u pars s n) (Γ, E, n)
| img_trans x y z : image x y -> image y z -> image x z.

Lemma image_refl x : image x x.
Proof. destruct x as [[Γ E] t]. apply img_E. tauto. Qed.

Lemma image_Eext Γ E E' t : (forall i, E i = E' i) -> image (Γ, E', t) (Γ, E, t).
Proof. intros h. apply img_E. intros i. now rewrite h. Qed.

Lemma image_typed y x : typed x -> image y x -> typed y.
Proof.
  intros h H. induction H as [Γ Γ' Δ E t hΔ w|Γ Γ' E t hc w hb|Γ E E' t hE|Γ E na s dom na' sA sB A B t T w ht
    |Γ E p u pars s n T hp ht|x y z _ IH1 _ IH2] in h |- *.
  - destruct h as [[T ht]]. cbn in ht. sq. eexists. cbn.
    exact (PCUICWeakeningTyp.weakening_typing (wfΣ := wfΣ) (Γ' := Γ') (Γ'' := Δ) (fst (All_local_env_app_inv w)) ht).
  - destruct h as [[T ht]]. sq. eexists. exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) hc w ht).
  - exact h.
  - sq. eexists. exact ht.
  - sq. eexists. exact ht.
  - exact (IH1 (IH2 h)).
Qed.

(** A context conversion extends by a common well-formed tail. *)
Lemma conv_ctx_extend {Γ Γ' Ξ} : PCUICContextConversionTyp.cumul_ctx_pb Conv Σ Γ' Γ -> wf_local Σ Γ' ->
  wf_local Σ (Γ ,,, Ξ) ->
  wf_local Σ (Γ' ,,, Ξ) × PCUICContextConversionTyp.cumul_ctx_pb Conv Σ (Γ' ,,, Ξ) (Γ ,,, Ξ).
Proof.
  intros h w wΞ.
  eapply All_local_env_app_inv in wΞ as [_ wΞ].
  induction Ξ as [|d Ξ ih] in wΞ |- *.
  - split; [exact w|exact h].
  - apply All_local_rel_tip in wΞ as [wΞ hj].
    destruct (ih wΞ) as [w' h'].
    assert (hj' : lift_typing0 (typing Σ (Γ' ,,, Ξ)) (j_decl_s d (Some d.(decl_sort)))).
    { eapply lift_typing_impl; [exact hj|].
      intros t T ht. exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) h' w' ht). }
    split; [exact (All_local_env_snoc w' hj')|].
    constructor; [exact h'|exact (PCUICContextConversionTyp.cumul_pb_decls_refl hj')].
Qed.

(** The weakening chase of an [olt_k] chain below a lifted core. *)
Lemma weaken_sub_chase {Γ Γ' Δ E Ey c T z} : assumption_context Δ ->
  wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') -> typing Σ (Γ ,,, Γ') c T ->
  (forall i, Eins #|Γ'| #|Δ| E i = true -> Ey i = true) -> typed z ->
  olt_k Σ (eΓ z, et z) (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ', lift #|Δ| #|Γ'| c) ->
  (forall i, eE z i = Eshift (#|eΓ z| - #|Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ'|) Ey i) ->
  exists Ξ t1, image z (Γ ,,, (Γ' ,,, Ξ), Eshift #|Ξ| E, t1) /\ olt_k Σ (Γ ,,, (Γ' ,,, Ξ), t1) (Γ ,,, Γ', c).
Proof.
  intros hΔ wbig hc hE [[Tz hz]] hlt hEz.
  destruct z as [[Γz Ez] sz]. cbn [eΓ eE et fst snd] in *.
  rewrite lift_rename in hlt.
  destruct (olt_k_unren wfΣ hInj hlt (Γ ,,, Γ') c T _ _ eq_refl hc (ren_b_weaken Γ Γ' Δ)
    (guard_unren_weaken wfΣ hNorm hInj hComparison Γ Γ' Δ wbig)) as (Ξ & t1 & e1 & e2 & hs & _).
  cbn in e1, e2. subst Γz sz.
  assert (ectx : Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ' ,,, rename_context (lift_renaming #|Δ| #|Γ'|) Ξ =
    Γ ,,, Δ ,,, lift_context #|Δ| 0 (Γ' ,,, Ξ)).
  { rewrite rename_context_lift_context, lift_context_app, Nat.add_0_r, app_context_assoc. reflexivity. }
  assert (eterm : rename (shiftn #|Ξ| (lift_renaming #|Δ| #|Γ'|)) t1 = lift #|Δ| #|Γ' ,,, Ξ| t1).
  { rewrite lift_rename, app_context_length. apply rename_ext. intros i. rewrite shiftn_lift_renaming. reflexivity. }
  exists Ξ, t1. split; [|rewrite app_context_assoc; exact hs].
  rewrite ectx in hz, hEz |- *. rewrite eterm in hz |- *.
  eapply img_trans; [|apply img_weaken; [exact hΔ|exact (typing_wf_local hz)]].
  apply img_E. intros i hi. rewrite hEz.
  rewrite app_context_length, Eins_Eshift in hi. apply (Eshift_mono _ _ _ hE) in hi.
  rewrite (Eshift_ext _ #|Ξ|); [exact hi|]. repeat rewrite ?app_context_length, ?lift_context_length. lia.
Qed.

(** ** 6. The chase: a step of an image is the image of a step *)

Lemma Eins_lift k n E i : Eins k n E (lift_renaming n k i) = E i.
Proof. unfold Eins, lift_renaming. destruct (Nat.leb_spec k i); ltb_cases. Qed.

Lemma Eshift1_eta E i : Eshift 1 E i = true -> Eη E i = true.
Proof.
  unfold Eshift. destruct (Nat.ltb_spec i 1); [discriminate|]. destruct i as [|j]; [lia|].
  cbn [Eη]. replace (S j - 1) with j by lia. tauto.
Qed.

Lemma Eins01_eta E i : Eins 0 1 E i = true -> Eη E i = true.
Proof.
  unfold Eins. destruct (Nat.ltb_spec i 0); [lia|]. destruct (Nat.ltb_spec i (0 + 1)); [discriminate|].
  destruct i as [|j]; [lia|]. cbn [Eη]. replace (S j - 1) with j by lia. tauto.
Qed.

Lemma Eext_sub {E E' : nat -> bool} : (forall i, E' i = E i) -> forall i, E i = true -> E' i = true.
Proof. intros h i. now rewrite h. Qed.

Lemma bodies_app {Γ Γ' Ξ : context} :
  (forall i d d', nth_error Γ i = Some d -> nth_error Γ' i = Some d' -> d.(decl_body) = d'.(decl_body)) ->
  forall i d d', nth_error (Γ ,,, Ξ) i = Some d -> nth_error (Γ' ,,, Ξ) i = Some d' -> d.(decl_body) = d'.(decl_body).
Proof.
  intros h i d d' e e'. unfold app_context in e, e'.
  destruct (Compare_dec.lt_dec i #|Ξ|) as [lt|ge]; [|apply Nat.nlt_ge in ge].
  - rewrite nth_error_app_lt in e, e' by exact lt. rewrite e in e'. now injection e' as <-.
  - rewrite nth_error_app_ge in e, e' by exact ge. exact (h _ _ _ e e').
Qed.

Lemma bodies_snoc {Γ : context} {na s A na' s' A'} :
  forall i d d', nth_error (Γ ,, vass na s A) i = Some d -> nth_error (Γ ,, vass na' s' A') i = Some d' ->
  d.(decl_body) = d'.(decl_body).
Proof.
  intros [|i] d d' e e'; cbn in e, e'; [injection e as <-; injection e' as <-; reflexivity|congruence].
Qed.

Lemma chase_step0 y x : image y x -> typed x -> forall z, ostep_E z y -> typed z ->
  exists z0, image z z0 /\ ostep_E z0 x.
Proof.
  intros H. induction H as [Γ Γ' Δ E t hΔ wbig|Γ Γ' E t hc w hb|Γ E E' t hE|Γ E na s dom na' sA sB A B t T w ht
    |Γ E p u pars s n T hp ht|a b c h1 IH1 h2 IH2]; intros hx z hz htz.
  - (* weakening *)
    destruct z as [[Γz Ez] sz]. destruct hz as [(e1 & e2 & [r])|(c' & ec & hlt & hEz)]; cbn [eΓ eE et fst snd] in *.
    + subst Γz. destruct hx as [[T ht]]. cbn in ht. rewrite lift_rename in r.
      destruct (red1a_k_unrename wfΣ (ren_b_weaken Γ Γ' Δ) (guard_unren_weaken wfΣ hNorm hInj hComparison Γ Γ' Δ wbig)
        ht r) as [u0 [-> r0]].
      exists (Γ ,,, Γ', E, u0). split.
      * rewrite <- lift_rename. eapply img_trans; [|exact (img_weaken Γ Γ' Δ E u0 hΔ wbig)].
        apply img_E. exact (Eext_sub e2).
      * left. cbn. split; [reflexivity|]. split; [reflexivity|]. sq. exact r0.
    + rewrite lift_rename, (core_rename (E := E) (Eins_lift #|Γ'| #|Δ| E)) in ec.
      destruct (core Σ E t) as [c|] eqn:ecore; cbn in ec; [|discriminate]. injection ec as <-.
      rewrite <- lift_rename in hlt.
      destruct (core_ctyped (Γ := Γ ,,, Γ') hx ecore) as [[Tc hcty]].
      destruct (weaken_sub_chase (Ey := Eins #|Γ'| #|Δ| E) (z := (Γz, Ez, sz)) hΔ wbig hcty (fun i h => h) htz hlt hEz)
        as (Ξ & t1 & himg & hlt1).
      exists (Γ ,,, (Γ' ,,, Ξ), Eshift #|Ξ| E, t1). split; [exact himg|].
      right. exists c. cbn. split; [exact ecore|]. split; [exact hlt1|].
      intros i. apply Eshift_ext. rewrite !app_context_length. lia.
  - (* retype *)
    pose proof (All2_fold_length hc) as hl.
    pose proof (ren_b_retype (eq_sym hl) hb) as hf.
    pose proof (guard_unren_retype wfΣ Γ Γ' hc w) as hg.
    destruct hx as [[T ht]]. cbn in ht.
    destruct z as [[Γz Ez] sz]. destruct hz as [(e1 & e2 & [r])|(c' & ec & hlt & hEz)]; cbn [eΓ eE et fst snd] in *.
    + subst Γz. rewrite <- (rename_id_fun t) in r.
      destruct (red1a_k_unrename wfΣ hf hg ht r) as [u0 [-> r0]]. rewrite rename_id_fun.
      exists (Γ, E, u0). split.
      * eapply img_trans; [|exact (img_retype Γ Γ' E u0 hc w hb)]. apply img_E. exact (Eext_sub e2).
      * left. cbn. split; [reflexivity|]. split; [reflexivity|]. sq. exact r0.
    + destruct (core_ctyped (Γ := Γ) (sq (T; ht)) ec) as [[Tc hcty]].
      rewrite <- (rename_id_fun c') in hlt.
      destruct (olt_k_unren wfΣ hInj hlt Γ c' Tc Γ' (fun i => i) eq_refl hcty hf hg) as (Ξ & t1 & e1 & e2 & hs & [[T1 ht1]]).
      cbn in e1, e2. rewrite rename_context_id_fun in e1. rewrite rename_shiftn_id in e2. subst Γz sz.
      destruct (conv_ctx_extend (Ξ := Ξ) hc w (typing_wf_local ht1)) as [w' hc'].
      exists (Γ ,,, Ξ, Eshift #|Ξ| E, t1). split.
      * eapply img_trans; [|exact (img_retype _ _ _ t1 hc' w' (bodies_app hb))].
        apply img_E. intros i hi. rewrite hEz. rewrite (Eshift_ext _ #|Ξ|); [exact hi|]. rewrite !app_context_length. lia.
      * right. exists c'. cbn. split; [exact ec|]. split; [exact hs|].
        intros i. apply Eshift_ext. rewrite !app_context_length. lia.
  - (* E grows *)
    destruct z as [[Γz Ez] sz]. destruct hz as [(e1 & e2 & r)|(c' & ec & hlt & hEz)]; cbn [eΓ eE et fst snd] in *.
    + subst Γz. exists (Γ, E, sz). split.
      * apply img_E. intros i hi. rewrite e2. exact (hE i hi).
      * left. cbn. split; [reflexivity|]. split; [reflexivity|exact r].
    + destruct (core_mono Γ hE t c' ec) as (c & ecore & hole).
      exists (Γz, Eshift (#|Γz| - #|Γ|) E, sz). split.
      * apply img_E. intros i hi. rewrite hEz. exact (Eshift_mono _ _ _ hE i hi).
      * right. exists c. cbn. split; [exact ecore|]. split; [exact (olt_k_ole_k _ _ _ hlt (ole_ole_k Σ _ _ hole))|].
        reflexivity.
  - (* the η-image *)
    destruct hx as [[T0 ht0]]. cbn in ht0.
    destruct z as [[Γz Ez] sz]. destruct hz as [(e1 & e2 & [r])|(c' & ec & hlt & hEz)]; cbn [eΓ eE et fst snd] in *.
    + subst Γz.
      assert (hE0 : eassum (fun i => Nat.eqb i 0) (Γ ,, vass na s dom)).
      { intros [|i] h; [|discriminate]. eexists; split; reflexivity. }
      destruct (frames_step_k wfΣ hInj hE0 [PApp (mk_app_annot na' sA sB A B (tRel 0))] (lift0 1 t) sz T
        eq_refl ht r)
        as [[[h' [r' esz]]|(fna & fsA & fsB & A0' & B0' & e' & z' & zs' & eh & ezs & esz)]|(? & ? & ? & ? & ? & ? & ? & ? & _ & ezs & _)];
        [| |discriminate ezs].
      * (* a step of the lifted side: the weakening unrename *)
        rewrite lift_rename in r'.
        destruct (red1a_k_unrename wfΣ (ren_b_weaken Γ [] [vass na s dom])
          (guard_unren_weaken wfΣ hNorm hInj hComparison Γ [] [vass na s dom] w) ht0 r') as [t' [-> r0]].
        rewrite <- lift_rename in esz. subst sz. destruct htz as [[Tz htz]]. cbn in htz.
        exists (Γ, E, t'). split.
        -- eapply img_trans; [|exact (img_eta Γ E na s dom na' sA sB A B t' Tz w htz)].
           apply img_E. exact (Eext_sub e2).
        -- left. cbn. split; [reflexivity|]. split; [reflexivity|]. sq. exact r0.
      * (* the β consuming the η-variable: the retype image of the λ's body *)
        destruct t as [| | | | |na0 sA0 sB0 A0 B0 e0| | | | | | | | | | ]; cbn in eh; try discriminate eh.
        injection eh as <- <- <- <- <- <-. injection ezs as <- <-. cbn in esz. rewrite subst_rel0_lift_id in esz. subst sz.
        destruct (eta_beta_retype wfΣ hNorm hInj hComparison ht ht0) as [cc wl].
        exists (Γ ,, vass na0 sA0 A0, Eshift 1 E, e0). split.
        -- eapply img_trans; [|exact (img_retype _ _ _ e0 cc w bodies_snoc)].
           apply img_E. intros i hi. rewrite e2. exact (Eshift1_eta E i hi).
        -- right. eexists. cbn. split; [reflexivity|]. split; [exact (olt_k_sub Σ _ _ (is_lam_r Σ Γ na0 sA0 sB0 A0 B0 e0))|].
           intros i. apply Eshift_ext. cbn. lia.
    + rewrite core_eta in ec. destruct (core Σ E t) as [c|] eqn:ecore; cbn in ec; [|discriminate]. injection ec as <-.
      destruct (core_ctyped (Γ := Γ) (sq (T0; ht0)) ecore) as [[Tc hcty]].
      assert (hΔ : assumption_context [vass na s dom]) by (repeat constructor).
      destruct (weaken_sub_chase (Γ' := []) (Δ := [vass na s dom]) (E := E) (Ey := Eη E) (z := (Γz, Ez, sz))
        hΔ w hcty (Eins01_eta E) htz hlt hEz) as (Ξ & t1 & himg & hlt1).
      exists (Γ ,,, ([] ,,, Ξ), Eshift #|Ξ| E, t1). split; [exact himg|].
      right. exists c. cbn. split; [exact ecore|]. split; [exact hlt1|].
      intros i. apply Eshift_ext. rewrite !app_context_length. cbn. lia.
  - (* the projection image *)
    destruct z as [[Γz Ez] sz]. destruct hz as [(e1 & e2 & [r])|(c' & ec & hlt & hEz)]; cbn [eΓ eE et fst snd] in *.
    + subst Γz.
      assert (hE0 : eassum (fun _ => false) Γ) by (intros i h; discriminate).
      assert (hz0 : pfs_ok Σ (fun _ => false) [PProj p u pars s]) by (unfold pfs_ok; cbn; now rewrite hp).
      destruct (frames_step_k wfΣ hInj hE0 [PProj p u pars s] n sz T hz0 ht r)
        as [[[h' [r' esz]]|(? & ? & ? & ? & ? & ? & ? & ? & _ & ezs & _)]|(p' & u0 & pars' & s' & u' & args & arg & zs' & en & ezs & ea & esz)];
        [|discriminate ezs|].
      * subst sz. destruct htz as [[Tz htz]]. cbn in htz.
        exists (Γ, E, h'). split.
        -- eapply img_trans; [|exact (img_proj Γ E p u pars s h' Tz hp htz)]. apply img_E. exact (Eext_sub e2).
        -- left. cbn. split; [reflexivity|]. split; [reflexivity|]. sq. exact r'.
      * injection ezs as -> -> -> -> <-. cbn in esz. subst sz n.
        exists (Γ, E, arg). split.
        -- apply img_E. exact (Eext_sub e2).
        -- right. eexists. cbn. split; [reflexivity|].
           split; [exact (olt_k_sub Σ _ _ (is_construct_arg Σ Γ _ _ _ args _ arg ea))|].
           intros i. rewrite Nat.sub_diag. symmetry. apply Eshift_0.
    + cbn in ec. rewrite hp in ec.
      exists (Γz, Ez, sz). split; [apply image_refl|].
      right. exists c'. cbn. split; [exact ec|]. split; [exact hlt|exact hEz].
  - (* composition *)
    pose proof (image_typed _ _ hx h2) as hb.
    destruct (IH1 hb z hz htz) as (z1 & hi1 & hs1).
    destruct (IH2 hx z1 hs1 (ostep_E_typed _ _ hb hs1)) as (z0 & hi0 & hs0).
    exists z0. split; [exact (img_trans _ _ _ hi1 hi0)|exact hs0].
Qed.

Lemma chase_step {x y z} : typed x -> image y x -> typed y -> ostep_E z y -> typed z ->
  exists z0, image z z0 /\ olt_E z0 x /\ typed z0.
Proof.
  intros hx hi _ hz htz. destruct (chase_step0 _ _ hi hx z hz htz) as (z0 & h0 & hs).
  exists z0. split; [exact h0|]. split; [apply t_step; exact hs|exact (ostep_E_typed _ _ hx hs)].
Qed.

Lemma chase_olt {x y z} : typed x -> image y x -> olt_E z y -> exists z0, image z z0 /\ olt_E z0 x /\ typed z0.
Proof.
  intros hx hi H. pose proof (image_typed _ _ hx hi) as hy.
  induction H as [z y H|z w y _ IH1 _ IH2] in x, hx, hi, hy |- *.
  - exact (chase_step hx hi hy H (ostep_E_typed _ _ hy H)).
  - destruct (IH2 x hx hi hy) as (w0 & hw & hw0 & hwt).
    destruct (IH1 w0 hwt hw (image_typed _ _ hwt hw)) as (z0 & hz & hz0 & hzt).
    exists z0. split; [exact hz|]. split; [eapply t_trans; eassumption|exact hzt].
Qed.

(** ** 7. The element order of the measure *)

(** Weak step: an image, or [olt_E]-below an image; strict step:
    [olt_E]-below an image.  Both carry the typing of the lower element. *)
Definition W (y x : ecterm) : Prop := typed y /\ exists z, image z x /\ (y = z \/ olt_E y z).
Definition Sx (y x : ecterm) : Prop := typed y /\ exists z, image z x /\ olt_E y z.

Definition ele : ecterm -> ecterm -> Prop := clos_refl_trans ecterm W.
Definition elt (y x : ecterm) : Prop := exists a b, ele y a /\ Sx a b /\ ele b x.

Lemma ele_refl x : ele x x.
Proof. apply rt_refl. Qed.

Lemma ele_trans x y z : ele x y -> ele y z -> ele x z.
Proof. intros; eapply rt_trans; eassumption. Qed.

Lemma elt_ele x y : elt x y -> ele x y.
Proof.
  intros (a & b & h1 & [ht [z [hz hs]]] & h2). eapply ele_trans; [exact h1|]. eapply ele_trans; [|exact h2].
  apply rt_step. split; [exact ht|]. exists z. split; [exact hz|right; exact hs].
Qed.

Lemma elt_ele_elt x y z : elt x y -> ele y z -> elt x z.
Proof. intros (a & b & h1 & hs & h2) h3. exists a, b. split; [exact h1|]. split; [exact hs|]. eapply ele_trans; eassumption. Qed.

Lemma ele_elt_elt x y z : ele x y -> elt y z -> elt x z.
Proof. intros h1 (a & b & h2 & hs & h3). exists a, b. split; [eapply ele_trans; eassumption|]. split; [exact hs|exact h3]. Qed.

Lemma elt_trans x y z : elt x y -> elt y z -> elt x z.
Proof. intros h1 h2. exact (elt_ele_elt _ _ _ h1 (elt_ele _ _ h2)). Qed.

(** Introduction forms. *)
Lemma ele_image y x : image y x -> typed y -> ele y x.
Proof. intros h ht. apply rt_step. split; [exact ht|]. exists y. split; [exact h|left; reflexivity]. Qed.

Lemma elt_olt_image y z x : olt_E y z -> image z x -> typed y -> elt y x.
Proof.
  intros h hi ht. exists y, x. split; [apply ele_refl|]. split; [|apply ele_refl].
  split; [exact ht|]. exists z. split; [exact hi|exact h].
Qed.

Lemma elt_olt_E y x : olt_E y x -> typed y -> elt y x.
Proof. intros h ht. exact (elt_olt_image y x x h (image_refl x) ht). Qed.

Lemma ole_E_cases y x : ole_E y x -> y = x \/ olt_E y x.
Proof.
  induction 1 as [y x h|x|y w x _ IH1 _ IH2]; [right; apply t_step; exact h|left; reflexivity|].
  destruct IH1 as [->|h1], IH2 as [->|h2]; [left; reflexivity|right; exact h2|right; exact h1|].
  right; eapply t_trans; eassumption.
Qed.

Lemma ele_ole_E y x : ole_E y x -> typed y -> ele y x.
Proof.
  intros h ht. destruct (ole_E_cases y x h) as [->|h']; [apply ele_refl|]. exact (elt_ele _ _ (elt_olt_E y x h' ht)).
Qed.

Lemma elt_red Γ E t u : typed (Γ, E, u) -> ∥ red1a_k Σ Γ t u ∥ -> elt (Γ, E, u) (Γ, E, t).
Proof.
  intros ht r. apply elt_olt_E; [|exact ht]. apply t_step. left. cbn. split; [reflexivity|]. split; [reflexivity|exact r].
Qed.

Lemma elt_sub_core y x : isub_core y x -> typed y -> elt y x.
Proof. intros h ht. apply elt_olt_E; [|exact ht]. apply t_step. right. exact h. Qed.

(** ** 8. Well-foundedness *)

Lemma chase_ele {x0 x y} : typed x0 -> image x x0 -> ele y x ->
  exists y0, image y y0 /\ ole_E y0 x0 /\ typed y0.
Proof.
  intros h0 hi H. apply clos_rt_rt1n in H. induction H as [|y z x hW _ IH].
  - exists x0. split; [exact hi|]. split; [apply rt_refl|exact h0].
  - destruct (IH hi) as (z0 & hz & hzs & hzt). destruct hW as [_ [w [hw [->|hlt]]]].
    + exists z0. split; [exact (img_trans _ _ _ hw hz)|]. split; [exact hzs|exact hzt].
    + destruct (chase_olt hzt (img_trans _ _ _ hw hz) hlt) as (y0 & hy & hys & hyt).
      exists y0. split; [exact hy|]. split; [eapply rt_trans; [apply clos_t_clos_rt; exact hys|exact hzs]|exact hyt].
Qed.

Lemma olt_E_ole_E x y z : olt_E x y -> ole_E y z -> olt_E x z.
Proof.
  intros h1 h2. induction h2 as [y z h|y|y w z _ IH1 _ IH2] in x, h1 |- *.
  - eapply t_trans; [exact h1|apply t_step; exact h].
  - exact h1.
  - exact (IH2 _ (IH1 _ h1)).
Qed.

Lemma ole_E_olt_E x y z : ole_E x y -> olt_E y z -> olt_E x z.
Proof.
  intros h1 h2. induction h1 as [x y h|y|x w y _ IH1 _ IH2] in z, h2 |- *.
  - eapply t_trans; [apply t_step; exact h|exact h2].
  - exact h2.
  - exact (IH1 _ (IH2 _ h2)).
Qed.

Lemma chase_elt {x0 x y} : typed x0 -> image x x0 -> elt y x ->
  exists y0, image y y0 /\ olt_E y0 x0 /\ typed y0.
Proof.
  intros h0 hi (a & b & h1 & [_ [z [hz hs]]] & h2).
  destruct (chase_ele h0 hi h2) as (b0 & hb & hbs & hbt).
  destruct (chase_olt hbt (img_trans _ _ _ hz hb) hs) as (a0 & ha & has & hat).
  destruct (chase_ele hat ha h1) as (y0 & hy & hys & hyt).
  exists y0. split; [exact hy|]. split; [|exact hyt].
  eapply ole_E_olt_E; [exact hys|]. eapply olt_E_ole_E; [exact has|exact hbs].
Qed.

Lemma Acc_elt_image x0 : Acc olt_E x0 -> typed x0 -> forall x, image x x0 -> Acc elt x.
Proof.
  induction 1 as [x0 _ IH]. intros h0 x hi. constructor. intros y hy.
  destruct (chase_elt h0 hi hy) as (y0 & hyi & hys & hyt). exact (IH y0 hys hyt y hyi).
Qed.

(** [elt] is well founded below every typed element, from [SN_k]. *)
Theorem Acc_elt (sn : SN_k Σ) x : typed x -> Acc elt x.
Proof. intros h. exact (Acc_elt_image x (Acc_olt_E sn x h) h x (image_refl x)). Qed.

Corollary Acc_elt_ele (sn : SN_k Σ) x y : typed x -> ele y x -> Acc elt y.
Proof.
  intros h hy. destruct (chase_ele h (image_refl x) hy) as (y0 & hyi & _ & hyt).
  exact (Acc_elt_image y0 (Acc_olt_E sn y0 hyt) hyt y hyi).
Qed.

End Elements.
