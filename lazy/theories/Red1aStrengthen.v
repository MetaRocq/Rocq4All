(* Distributed under the terms of the MIT license. *)
(** * Red1aStrengthen.v — [red1a] backwards along a renaming, hence strengthening

    [red1a_unrename]: a [red1a] step of [rename f t], for [t] typed in [Γ]
    and [f] a renaming of [Γ] into [Δ] that relates the let bodies in both
    directions ([ren_b]: a let-bound variable goes to a let-bound one with
    the renamed body, an assumption to an assumption; declared types are
    not looked at, [red1a] never reads them), is the renaming of a step of
    [t]: [Red1aRename.red1a_rename]'s induction run backwards.  Variables
    are inert except for [ra_rel], so every step of the image has a
    preimage, whatever [f] identifies.  The commutation lemmas are the
    forward proof's ([rename_iota_red], [rename_unfold_fix],
    [rename_case_predicate_context], [rename_case_branch_context_gen], …),
    used at the preimage's typing.

    [red1a_strengthen] is the instance at the weakening renaming: every
    step of [lift #|Δ| #|Γ'| t] is the lift of a step of [t] (plan §2.6,
    addendum 2, Finding 3: the element order [≺ := olt after lift] of the
    driver's measure is well founded through it, [Red1aOrd]). *)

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
From MetaRocq.Lazy Require Import OriginTyped Red1aRename.
From Stdlib Require Import ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Unrename.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Abbreviation red1a := EngineSpec.red1a.

(** A renaming that maps assumptions to assumptions: [ren_ok] already maps
    a let-bound variable to a let-bound one with the renamed body; the
    converse is what a backward step needs ([ra_rel] of the image).
    Weakening is such a renaming ([ren_refl_weaken]). *)
Definition ren_refl (Γ Δ : context) (f : nat -> nat) : Prop :=
  forall i decl decl', nth_error Γ i = Some decl -> nth_error Δ (f i) = Some decl' ->
  decl.(decl_body) = None -> decl'.(decl_body) = None.

(** A renaming that respects the let bodies in BOTH directions: [ren_ok]
    ([urenaming]) maps a let-bound variable to a let-bound one with the
    renamed body; a backward step also needs the converse ([ra_rel] of the
    image), and nothing about the declared types ([red1a] never reads
    them).  [ren_b] is exactly that: weakening is one ([ren_b_weaken]), and
    so is the identity between two contexts that differ in the types of
    their assumptions only. *)
Definition ren_b (Γ Δ : context) (f : nat -> nat) : Type :=
  forall i decl, nth_error Γ i = Some decl ->
  ∑ decl', (nth_error Δ (f i) = Some decl') ×
    (option_map (rename (f ∘ rshiftk (S i))) decl.(decl_body) = option_map (rename (rshiftk (S (f i)))) decl'.(decl_body)).

Lemma ren_b_app {Γ Δ f} Ξ Ξ' : ren_b Γ Δ f -> #|Ξ| = #|Ξ'| ->
  (forall i d, nth_error Ξ i = Some d -> ∑ d', (nth_error Ξ' i = Some d') ×
     (option_map (rename (shiftn (#|Ξ| - S i) f)) d.(decl_body) = d'.(decl_body))) ->
  ren_b (Γ ,,, Ξ) (Δ ,,, Ξ') (shiftn #|Ξ| f).
Proof.
  intros h hl hx i decl e. unfold app_context in e |- *.
  destruct (Compare_dec.lt_dec i #|Ξ|) as [lt|ge]; [|apply Nat.nlt_ge in ge].
  - rewrite nth_error_app_lt in e by exact lt.
    destruct (hx i decl e) as [d' [e' hb]]. exists d'.
    assert (es : shiftn #|Ξ| f i = i) by (unfold shiftn; destruct (Nat.ltb_spec i #|Ξ|); lia).
    rewrite es, nth_error_app_lt by lia. split; [exact e'|].
    rewrite <- hb. destruct (decl_body decl) as [b|]; cbn; [|reflexivity]. f_equal.
    rewrite rename_compose. apply rename_ext. intros x. unfold shiftn, rshiftk; cbn.
    destruct (Nat.ltb_spec (S (i + x)) #|Ξ|), (Nat.ltb_spec x (#|Ξ| - S i)); try lia.
    replace (S (i + x) - #|Ξ|) with (x - (#|Ξ| - S i)) by lia. lia.
  - rewrite nth_error_app_ge in e by exact ge.
    destruct (h _ _ e) as [d' [e' hb]]. exists d'.
    assert (es : shiftn #|Ξ| f i = (#|Ξ| + f (i - #|Ξ|))%nat) by (unfold shiftn; destruct (Nat.ltb_spec i #|Ξ|); [lia|reflexivity]).
    rewrite es, nth_error_app_ge by lia. replace ((#|Ξ| + f (i - #|Ξ|)) - #|Ξ'|)%nat with (f (i - #|Ξ|)) by lia.
    split; [exact e'|].
    transitivity (option_map (rename (rshiftk #|Ξ|)) (option_map (rename (f ∘ rshiftk (S (i - #|Ξ|)))) decl.(decl_body))).
    + destruct (decl_body decl) as [b|]; cbn; [|reflexivity]. f_equal.
      rewrite rename_compose. apply rename_ext. intros x. unfold shiftn, rshiftk; cbn.
      destruct (Nat.ltb_spec (S (i + x)) #|Ξ|); [lia|]. f_equal. f_equal. lia.
    + rewrite hb. destruct (decl_body d') as [b|]; cbn; [|reflexivity]. f_equal.
      rewrite rename_compose. apply rename_ext. intros x. unfold rshiftk; cbn. lia.
Qed.

Lemma ren_b_ctx {Γ Δ f} Ξ : ren_b Γ Δ f -> ren_b (Γ ,,, Ξ) (Δ ,,, rename_context f Ξ) (shiftn #|Ξ| f).
Proof.
  intros h. apply ren_b_app; [exact h|now rewrite rename_context_length|].
  intros i d e. rewrite nth_error_rename_context, e. eexists; split; [reflexivity|]. reflexivity.
Qed.

Lemma ren_b_snoc {Γ Δ f} d d' : ren_b Γ Δ f ->
  option_map (rename f) d.(decl_body) = d'.(decl_body) -> ren_b (Γ ,, d) (Δ ,, d') (shiftn 1 f).
Proof.
  intros h hd. apply (ren_b_app (Γ := Γ) [d] [d'] h eq_refl).
  intros [|[|i]] e1 E1; cbn in *; try discriminate. injection E1 as <-.
  eexists; split; [reflexivity|]. rewrite <- hd. destruct (decl_body d); cbn; [|reflexivity].
  f_equal. apply rename_ext. intros x. unfold shiftn. destruct (Nat.ltb_spec x 0); [lia|]. cbn. now rewrite Nat.sub_0_r.
Qed.

(** A [ren_ok] renaming that maps assumptions to assumptions. *)
Lemma ren_b_of_ok {Γ Δ f} : ren_ok Γ Δ f -> ren_refl Γ Δ f -> ren_b Γ Δ f.
Proof.
  intros h hr i decl e. destruct (h i decl eq_refl e) as [decl' [e' [_ [_ hbo]]]].
  exists decl'. split; [exact e'|].
  destruct (decl_body decl) as [b|] eqn:hb; cbn in hbo |- *.
  - exact hbo.
  - now rewrite (hr _ _ _ e e' hb).
Qed.

(** The motive: a step of an image is the image of a step. *)
Definition Punr (Δ : context) (tx u : term) : Type :=
  forall Γ T f t, typing Σ Γ t T -> ren_b Γ Δ f -> tx = rename f t ->
  ∑ u0, (u = rename f u0) × red1a Σ Γ t u0.

Abbreviation RPu := (fun Γ x y => red1a Σ Γ x y × Punr Γ x y).

(** Peel one constructor off an equation [c = rename f t]. *)
Ltac inv_ren1 :=
  match goal with
  | H : ?c = rename ?f ?t |- _ =>
      is_var t; tryif is_var c then fail else
      (destruct t; cbn in H; try discriminate H; inversion H; subst; clear H)
  end.
Ltac inv_ren := repeat inv_ren1.

Lemma typing_rel_decl {Γ j T} : typing Σ Γ (tRel j) T -> ∑ decl, nth_error Γ j = Some decl.
Proof. intro h. depind h; eauto. Qed.

(** *** Head rules *)

Lemma u_beta Δ na sA sB A B na' sA' sB' A' B' t a :
  Punr Δ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a}).
Proof.
  intros Γ T f t0 ht hf E. inv_ren.
  eexists; split; [|apply EngineSpec.ra_beta]. rewrite rename_subst10. reflexivity.
Qed.

Lemma u_zeta Δ na sA a A t B : Punr Δ (tLetIn na sA a A t B) (t {0 := a}).
Proof.
  intros Γ T f t0 ht hf E. inv_ren.
  eexists; split; [|apply EngineSpec.ra_zeta]. rewrite rename_subst10. reflexivity.
Qed.

Lemma u_rel Δ i decl body :
  nth_error Δ i = Some decl -> decl.(decl_body) = Some body -> Punr Δ (tRel i) (lift0 (S i) body).
Proof.
  intros hnth hbody Γ T f t0 ht hf E.
  destruct t0; cbn in E; try discriminate E. injection E as ->.
  match goal with ht : typing _ _ (tRel ?k) _ |- _ => rename k into j end.
  destruct (typing_rel_decl ht) as [decl0 hj].
  destruct (hf j decl0 hj) as [decl' [e' hbo]].
  rewrite hnth in e'. injection e' as <-. rewrite hbody in hbo.
  destruct (decl_body decl0) as [b0|] eqn:hb0; cbn in hbo; [|discriminate].
  injection hbo as hb.
  exists (lift0 (S j) b0). split.
  - rewrite (lift0_rename (S (f j)) body), (lift0_rename (S j) b0), rename_compose. symmetry. exact hb.
  - eapply EngineSpec.ra_rel; eassumption.
Qed.

Lemma u_delta Δ c decl body u :
  declared_constant Σ c decl -> decl.(cst_body) = Some body -> Punr Δ (tConst c u) body@[u].
Proof.
  intros hd hb Γ T f t0 ht hf E. inv_ren.
  eexists; split; [|eapply EngineSpec.ra_delta; eassumption].
  rewrite rename_subst_instance. f_equal. symmetry. apply rename_closed.
  eapply declared_constant_closed_body; eassumption.
Qed.

(** A spine through a renaming. *)
Lemma rename_mkApps_inv f : forall args t h, rename f t = mkApps h args ->
  ∑ t0 args0, (t = mkApps t0 args0) × (rename f t0 = h) × (map (map_annot_shift rename shiftn f) args0 = args).
Proof.
  induction args as [|a args IH]; intros t h E.
  - exists t, []. repeat split. exact E.
  - cbn in E. destruct (IH t _ E) as (t1 & args1 & -> & E1 & <-).
    destruct t1; cbn in E1; try discriminate E1. unfold mkApp in E1.
    match type of E1 with tApp ?na ?sA ?sB (rename _ ?A) (rename _ ?B) (rename _ ?u) (rename _ ?v) = _ =>
      injection E1 as e1 e2 e3 e4 e5 e6 e7;
      exists u, (mk_app_annot na sA sB A B v :: args1) end.
    repeat split.
    + exact e6.
    + cbn. f_equal. destruct a; cbn in *; subst; reflexivity.
Qed.

Lemma unfold_fix_rename_inv f mfix idx narg fn :
  unfold_fix (map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix) idx = Some (narg, fn) ->
  ∑ fn0, (fn = rename f fn0) × (unfold_fix mfix idx = Some (narg, fn0)).
Proof.
  intros h. destruct (unfold_fix mfix idx) as [[n0 fn0]|] eqn:e.
  - rewrite (rename_unfold_fix _ _ _ _ f e) in h. injection h as <- <-. exists fn0. split; reflexivity.
  - exfalso. unfold unfold_fix in e, h. rewrite nth_error_map in h.
    destruct (nth_error mfix idx); cbn in *; discriminate.
Qed.

Lemma unfold_cofix_rename_inv f mfix idx narg fn :
  unfold_cofix (map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix) idx = Some (narg, fn) ->
  ∑ fn0, (fn = rename f fn0) × (unfold_cofix mfix idx = Some (narg, fn0)).
Proof.
  intros h. destruct (unfold_cofix mfix idx) as [[n0 fn0]|] eqn:e.
  - rewrite (rename_unfold_cofix _ _ _ _ f e) in h. injection h as <- <-. exists fn0. split; reflexivity.
  - exfalso. unfold unfold_cofix in e, h. rewrite nth_error_map in h.
    destruct (nth_error mfix idx); cbn in *; discriminate.
Qed.

Lemma nth_error_map_inv {A B} (g : A -> B) l n y : nth_error (map g l) n = Some y ->
  ∑ x, (nth_error l n = Some x) × (y = g x).
Proof.
  rewrite nth_error_map. destruct (nth_error l n) as [x|]; cbn; [|discriminate].
  intros e. injection e as <-. exists x. split; reflexivity.
Qed.

Lemma u_fix Δ mfix idx args narg fn arg :
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg -> isSortRel arg.(aa_sdom) Relevant ->
  Punr Δ (mkApps (tFix mfix idx) args) (mkApps fn args).
Proof.
  intros hu hc hn hrel Γ T f t0 ht hf E. symmetry in E.
  destruct (rename_mkApps_inv f _ _ _ E) as (h0 & args0 & -> & Eh & <-).
  destruct h0; cbn in Eh; try discriminate Eh. injection Eh as <- <-.
  destruct (unfold_fix_rename_inv _ _ _ _ _ hu) as (fn0 & -> & hu0).
  destruct (nth_error_map_inv _ _ _ _ hn) as (arg0 & hn0 & ->).
  exists (mkApps fn0 args0). split; [now rewrite rename_mkApps|].
  eapply EngineSpec.ra_fix; [exact hu0| |exact hn0|exact hrel].
  rewrite map_aa_arg_rename, <- is_constructor_rename in hc. exact hc.
Qed.

Lemma u_cofix_proj Δ p u pars s mfix idx args narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  Punr Δ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) (tProj p u pars s (mkApps fn args)).
Proof.
  intros hu Γ T f t0 ht hf E.
  destruct t0; cbn in E; try discriminate E. injection E as -> -> -> -> E.
  symmetry in E. destruct (rename_mkApps_inv f _ _ _ E) as (h0 & args0 & -> & Eh & <-).
  destruct h0; cbn in Eh; try discriminate Eh. injection Eh as <- <-.
  destruct (unfold_cofix_rename_inv _ _ _ _ _ hu) as (fn0 & -> & hu0).
  eexists; split; [|eapply EngineSpec.ra_cofix_proj; exact hu0]. cbn. now rewrite rename_mkApps.
Qed.

Lemma u_proj Δ p u pars s u' args arg :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  Punr Δ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg.
Proof.
  intros hn Γ T f t0 ht hf E.
  destruct t0; cbn in E; try discriminate E. injection E as -> -> -> -> E.
  destruct t0; cbn in E; try discriminate E. injection E as e1 e2 -> ->. subst.
  destruct (nth_error_map_inv _ _ _ _ hn) as (arg0 & hn0 & ->).
  exists arg0. split; [reflexivity|]. apply EngineSpec.ra_proj. exact hn0.
Qed.

Lemma u_iota Δ ci mdecl idecl c u args p brs br :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  Punr Δ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs) (iota_red ci.(ci_npar) p args br).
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
  - rewrite <- e1. eapply EngineSpec.ra_iota; [exact hd0|exact hrel|exact hbr0|exact hlen].
Qed.

(** *** Congruences without binders *)

Ltac fin r rule := eexists; split; [|eapply rule; exact r]; cbn; reflexivity.

Lemma u_prod_l Δ na sA sB A A' B :
  red1a Σ Δ A A' -> Punr Δ A A' -> Punr Δ (tProd na sA sB A B) (tProd na sA sB A' B).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (annotated_prod_decl ht)) hf eq_refl) as [? [-> r]].
  fin r EngineSpec.ra_prod_l.
Qed.

Lemma u_prod_r Δ na sA sB A B B' :
  red1a Σ (Δ ,, vass na sA A) B B' -> Punr (Δ ,, vass na sA A) B B' ->
  Punr Δ (tProd na sA sB A B) (tProd na sA sB A B').
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (inversion_Prod_codom ht)|apply (ren_b_snoc (f := f)); [exact hf|reflexivity]|reflexivity|].
  fin r EngineSpec.ra_prod_r.
Qed.

Lemma u_lam_l Δ na sA sB A A' B t :
  red1a Σ Δ A A' -> Punr Δ A A' -> Punr Δ (tLambda na sA sB A B t) (tLambda na sA sB A' B t).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (fst (ComputationalSoundness.annotated_lambda_parts ht))) hf eq_refl) as [? [-> r]].
  fin r EngineSpec.ra_lam_l.
Qed.

Lemma u_lam_r Δ na sA sB A B t t' :
  red1a Σ (Δ ,, vass na sA A) t t' -> Punr (Δ ,, vass na sA A) t t' ->
  Punr Δ (tLambda na sA sB A B t) (tLambda na sA sB A B t').
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (snd (snd (ComputationalSoundness.annotated_lambda_parts ht)))|apply (ren_b_snoc (f := f)); [exact hf|reflexivity]|reflexivity|].
  fin r EngineSpec.ra_lam_r.
Qed.

Lemma u_let_d Δ na sA a a' A t B :
  red1a Σ Δ a a' -> Punr Δ a a' -> Punr Δ (tLetIn na sA a A t B) (tLetIn na sA a' A t B).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TermTyp (fst (annotated_let_body ht))) hf eq_refl) as [? [-> r]].
  fin r EngineSpec.ra_let_d.
Qed.

Lemma u_let_ty Δ na sA a A A' t B :
  red1a Σ Δ A A' -> Punr Δ A A' -> Punr Δ (tLetIn na sA a A t B) (tLetIn na sA a A' t B).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (fst (annotated_let_body ht))) hf eq_refl) as [? [-> r]].
  fin r EngineSpec.ra_let_ty.
Qed.

Lemma u_let_b Δ na sA a A t t' B :
  red1a Σ (Δ ,, vdef na sA a A) t t' -> Punr (Δ ,, vdef na sA a A) t t' ->
  Punr Δ (tLetIn na sA a A t B) (tLetIn na sA a A t' B).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (snd (annotated_let_body ht))|apply (ren_b_snoc (f := f)); [exact hf|reflexivity]|reflexivity|].
  fin r EngineSpec.ra_let_b.
Qed.

Lemma u_app_l Δ na sA sB A B f0 f0' a :
  red1a Σ Δ f0 f0' -> Punr Δ f0 f0' -> Punr Δ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0' a).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (annotated_app_head ht) hf eq_refl) as [? [-> r]].
  fin r EngineSpec.ra_app_l.
Qed.

Lemma u_app_r Δ na sA sB A B f0 a a' :
  red1a Σ Δ a a' -> Punr Δ a a' -> Punr Δ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0 a').
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ih _ _ _ _ (annotated_app_argument ht) hf eq_refl) as [? [-> r]].
  fin r EngineSpec.ra_app_r.
Qed.

Lemma u_proj_c Δ p u pars s c c' :
  red1a Σ Δ c c' -> Punr Δ c c' -> Punr Δ (tProj p u pars s c) (tProj p u pars s c').
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  destruct (ih _ _ _ _ hc hf eq_refl) as [? [-> r]].
  fin r EngineSpec.ra_proj_c.
Qed.

Lemma u_case_scr Δ ci p c c' brs :
  red1a Σ Δ c c' -> Punr Δ c c' -> Punr Δ (tCase ci p c brs) (tCase ci p c' brs).
Proof.
  intros _ ih Γ T f t0 ht hf E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (ih _ _ _ _ hc hf eq_refl) as [? [-> r]].
  fin r EngineSpec.ra_case_scr.
Qed.

(** *** Lists *)

Lemma OnOne2_unren {Γ Δ f l0 l'} : All (fun x => ∑ T, typing Σ Γ x T) l0 ->
  OnOne2 (RPu Δ) (map (rename f) l0) l' -> ren_b Γ Δ f ->
  ∑ l0', (l' = map (rename f) l0') × OnOne2 (red1a Σ Γ) l0 l0'.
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

Lemma u_ind_arg Δ ind u args args' :
  OnOne2 (RPu Δ) args args' -> Punr Δ (tInd ind u args) (tInd ind u args').
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (inversion_tInd ht) as [md [id [_ [_ [_ hi]]]]].
  destruct (OnOne2_unren (ctx_inst_typed hi) o hf) as [l0' [-> o']].
  fin o' EngineSpec.ra_ind_arg.
Qed.

Lemma u_construct_arg Δ ind k u args args' :
  OnOne2 (RPu Δ) args args' -> Punr Δ (tConstruct ind k u args) (tConstruct ind k u args').
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (inversion_tConstruct ht) as [md [id [cd [_ [_ [_ hi]]]]]].
  destruct (OnOne2_unren (ctx_inst_typed hi) o hf) as [l0' [-> o']].
  fin o' EngineSpec.ra_construct_arg.
Qed.

Lemma u_case_par Δ ci p params' c brs :
  OnOne2 (RPu Δ) p.(pparams) params' ->
  Punr Δ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (template_case_parameters wfΣ hd hs) as pw.
  destruct (OnOne2_unren (ctx_inst_typed pw) o hf) as [l0' [-> o']].
  fin o' EngineSpec.ra_case_par.
Qed.

Lemma u_case_ind Δ ci p indices' c brs :
  OnOne2 (RPu Δ) p.(pindices) indices' ->
  Punr Δ (tCase ci p c brs)
    (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                 puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs).
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct hs as [_ _ _ _ _ _ _ ind_inst _ _ _ _].
  pose proof (snd (All_app (ctx_inst_typed ind_inst))) as hi.
  destruct (OnOne2_unren hi o hf) as [l0' [-> o']].
  fin o' EngineSpec.ra_case_ind.
Qed.

(** *** Case nodes under binders *)

Lemma u_case_ret Δ ci mdecl idecl p ret' c brs :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  red1a Σ (Δ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  Punr (Δ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  Punr Δ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs).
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
  exact (EngineSpec.ra_case_ret Σ Γ ci mdecl idecl p0 ret0 c0 brs0 hd0 r).
Qed.

Lemma u_case_br Δ ci mdecl idecl p c brs i br cdecl b' :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  nth_error brs i = Some br ->
  nth_error idecl.(ind_ctors) i = Some cdecl ->
  red1a Σ (Δ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody) b' ->
  Punr (Δ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody) b' ->
  Punr Δ (tCase ci p c brs)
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
  - exact (EngineSpec.ra_case_br Σ Γ ci mdecl idecl p0 c0 brs0 i br0 cdecl b0' hd0 hbr0 hcd r).
Qed.

(** *** (Co)fixpoint blocks *)

Lemma OnOne2_unren_ty {Γ Δ f n mfix0 mfix'} :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix0 ->
  OnOne2 (fixdef_step RPu Δ) (map (map_def (rename f) (rename (shiftn n f))) mfix0) mfix' ->
  ren_b Γ Δ f ->
  ∑ mfix0', (mfix' = map (map_def (rename f) (rename (shiftn n f))) mfix0') ×
    OnOne2 (fun d d' => red1a Σ Γ d.(dtype) d'.(dtype) ×
      ((d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))) mfix0 mfix0'.
Proof.
  intros ha o hf. remember (map (map_def (rename f) (rename (shiftn n f))) mfix0) as l eqn:E.
  induction o as [x x' tl [[_ ih] e]|x tl tl' o IH] in mfix0, ha, E |- *.
  - destruct mfix0 as [|d0 l0]; cbn in E; [discriminate|]. injection E as -> ->.
    inversion ha as [|? ? hd _]; subst.
    destruct (ih _ _ _ _ (unlift_TypUniv hd) hf eq_refl) as [ty0' [ety r]].
    exists ({| dname := d0.(dname); dtype := ty0'; dbody := d0.(dbody); rarg := d0.(rarg); dsort := d0.(dsort) |} :: l0).
    split.
    + cbn. f_equal. destruct x'; cbn in *. injection e as <- <- <- <-. subst. reflexivity.
    + constructor. split; [exact r|reflexivity].
  - destruct mfix0 as [|d0 l0]; cbn in E; [discriminate|]. injection E as -> ->.
    inversion ha; subst. destruct (IH l0 X0 eq_refl) as [l0' [-> o']].
    exists (d0 :: l0'). split; [reflexivity|constructor; exact o'].
Qed.

Lemma OnOne2_unren_body {Γ Δ f mfix1 mfix0 mfix'} :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix1) Γ) mfix0 ->
  OnOne2 (fixbody_step RPu Δ (map (map_def (rename f) (rename (shiftn #|mfix1| f))) mfix1))
    (map (map_def (rename f) (rename (shiftn #|mfix1| f))) mfix0) mfix' ->
  ren_b Γ Δ f ->
  ∑ mfix0', (mfix' = map (map_def (rename f) (rename (shiftn #|mfix1| f))) mfix0') ×
    OnOne2 (fun d d' => red1a Σ (Γ ,,, fix_context mfix1) d.(dbody) d'.(dbody) ×
      ((d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))) mfix0 mfix0'.
Proof.
  intros ha o hf.
  pose proof (ren_b_ctx (fix_context mfix1) hf) as hf'.
  rewrite fix_context_length in hf'. rewrite <- rename_fix_context in hf'.
  remember (map (map_def (rename f) (rename (shiftn #|mfix1| f))) mfix0) as l eqn:E.
  induction o as [x x' tl [[_ ih] e]|x tl tl' o IH] in mfix0, ha, E |- *.
  - destruct mfix0 as [|d0 l0]; cbn in E; [discriminate|]. injection E as -> ->.
    inversion ha as [|? ? hd _]; subst.
    destruct (ih _ _ _ _ (unlift_TermTyp hd) hf' eq_refl) as [b0' [eb r]].
    exists ({| dname := d0.(dname); dtype := d0.(dtype); dbody := b0'; rarg := d0.(rarg); dsort := d0.(dsort) |} :: l0).
    split.
    + cbn. f_equal. destruct x'; cbn in *. injection e as <- <- <- <-. subst. reflexivity.
    + constructor. split; [exact r|reflexivity].
  - destruct mfix0 as [|d0 l0]; cbn in E; [discriminate|]. injection E as -> ->.
    inversion ha; subst. destruct (IH l0 X0 eq_refl) as [l0' [-> o']].
    exists (d0 :: l0'). split; [reflexivity|constructor; exact o'].
Qed.

Lemma u_fix_ty Δ mfix mfix' idx :
  OnOne2 (fixdef_step RPu Δ) mfix mfix' -> Punr Δ (tFix mfix idx) (tFix mfix' idx).
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (inversion_tFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  destruct (OnOne2_unren_ty htys o hf) as [m0' [-> o']].
  eexists; split; [|apply EngineSpec.ra_fix_ty; exact o']. cbn. now rewrite <- (OnOne2_length o').
Qed.

Lemma u_cofix_ty Δ mfix mfix' idx :
  OnOne2 (fixdef_step RPu Δ) mfix mfix' -> Punr Δ (tCoFix mfix idx) (tCoFix mfix' idx).
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (inversion_tCoFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  destruct (OnOne2_unren_ty htys o hf) as [m0' [-> o']].
  eexists; split; [|apply EngineSpec.ra_cofix_ty; exact o']. cbn. now rewrite <- (OnOne2_length o').
Qed.

Lemma u_fix_body Δ mfix mfix' idx :
  OnOne2 (fixbody_step RPu Δ mfix) mfix mfix' -> Punr Δ (tFix mfix idx) (tFix mfix' idx).
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (inversion_tFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  destruct (OnOne2_unren_body hbods o hf) as [m0' [-> o']].
  eexists; split; [|apply EngineSpec.ra_fix_body; exact o']. cbn. now rewrite <- (OnOne2_length o').
Qed.

Lemma u_cofix_body Δ mfix mfix' idx :
  OnOne2 (fixbody_step RPu Δ mfix) mfix mfix' -> Punr Δ (tCoFix mfix idx) (tCoFix mfix' idx).
Proof.
  intros o Γ T f t0 ht hf E. inv_ren.
  destruct (inversion_tCoFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  destruct (OnOne2_unren_body hbods o hf) as [m0' [-> o']].
  eexists; split; [|apply EngineSpec.ra_cofix_body; exact o']. cbn. now rewrite <- (OnOne2_length o').
Qed.

(** ** The theorem *)

Theorem red1a_unrename {Δ tx u} : red1a Σ Δ tx u -> Punr Δ tx u.
Proof.
  intros r.
  refine (red1a_rect_nested Σ Punr u_beta u_zeta u_rel u_delta u_iota u_fix u_cofix_proj u_proj
    u_prod_l u_prod_r u_lam_l u_lam_r u_let_d u_let_ty u_let_b u_app_l u_app_r
    u_ind_arg u_construct_arg u_case_par u_case_ind u_case_ret u_case_scr u_case_br u_proj_c
    u_fix_ty u_fix_body u_cofix_ty u_cofix_body Δ tx u r).
Qed.

(** ** Strengthening: the weakening renaming *)

Lemma ren_refl_weaken Γ Γ' Δ :
  ren_refl (Γ ,,, Γ') (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') (lift_renaming #|Δ| #|Γ'|).
Proof.
  intros i decl decl' e e' hb. unfold lift_renaming in e'. unfold app_context in e, e'.
  destruct (Nat.leb_spec #|Γ'| i) as [ge|lt].
  - rewrite nth_error_app_ge in e by exact ge.
    rewrite nth_error_app_ge in e' by (rewrite lift_context_length; lia).
    rewrite lift_context_length in e'. rewrite nth_error_app_ge in e' by lia.
    replace (#|Δ| + i - #|Γ'| - #|Δ|) with (i - #|Γ'|) in e' by lia.
    rewrite e in e'. injection e' as <-. exact hb.
  - rewrite nth_error_app_lt in e by exact lt.
    rewrite nth_error_app_lt in e' by (rewrite lift_context_length; exact lt).
    rewrite nth_error_lift_context_eq, e in e'. injection e' as <-. cbn. now rewrite hb.
Qed.

(** Every step of a lifted typed term is the lift of a step. *)
Theorem red1a_strengthen {Γ Δ Γ' t T u} : typing Σ (Γ ,,, Γ') t T ->
  red1a Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') (lift #|Δ| #|Γ'| t) u ->
  ∑ u0, (u = lift #|Δ| #|Γ'| u0) × red1a Σ (Γ ,,, Γ') t u0.
Proof.
  intros ht r.
  destruct (red1a_unrename r _ _ _ _ ht (ren_b_of_ok (weakening_renaming Γ Γ' Δ) (ren_refl_weaken Γ Γ' Δ)) (lift_rename _ _ _))
    as [u0 [-> r0]].
  exists u0. split; [symmetry; apply lift_rename|exact r0].
Qed.

Corollary red1a_strengthen0 {Γ Δ t T u} : typing Σ Γ t T ->
  red1a Σ (Γ ,,, Δ) (lift0 #|Δ| t) u -> ∑ u0, (u = lift0 #|Δ| u0) × red1a Σ Γ t u0.
Proof. intros ht r. exact (red1a_strengthen (Γ' := []) ht r). Qed.

(** ** [ren_b] renamings: identity, composition, weakening, retyping *)

Lemma ren_b_id Γ : ren_b Γ Γ (fun i => i).
Proof.
  intros i decl e. exists decl. split; [exact e|]. destruct (decl_body decl); cbn; try reflexivity.
  all: f_equal; apply rename_ext; intros x; reflexivity.
Qed.

Lemma ren_b_compose {Γ Δ Ξ f g} : ren_b Γ Δ f -> ren_b Δ Ξ g -> ren_b Γ Ξ (fun i => g (f i)).
Proof.
  intros hf hg i decl e. destruct (hf i decl e) as [d1 [e1 h1]]. destruct (hg _ d1 e1) as [d2 [e2 h2]].
  exists d2. split; [exact e2|]. rewrite <- h2.
  transitivity (option_map (rename g) (option_map (rename (f ∘ rshiftk (S i))) decl.(decl_body))).
  - destruct (decl_body decl); cbn; [|reflexivity]. f_equal. rewrite rename_compose. reflexivity.
  - rewrite h1. destruct (decl_body d1); cbn; [|reflexivity]. f_equal. rewrite rename_compose. apply rename_ext.
    intros x. reflexivity.
Qed.

Lemma ren_b_weaken Γ Γ' Δ :
  ren_b (Γ ,,, Γ') (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') (lift_renaming #|Δ| #|Γ'|).
Proof. exact (ren_b_of_ok (weakening_renaming Γ Γ' Δ) (ren_refl_weaken Γ Γ' Δ)). Qed.

(** Two contexts with the same let bodies: the identity, whatever the
    declared types (the η child's [Γ ,, vass x dom] against the λ's own
    [Γ ,, vass y B]). *)
Lemma ren_b_retype {Γ Δ} : #|Γ| = #|Δ| ->
  (forall i d d', nth_error Γ i = Some d -> nth_error Δ i = Some d' -> d.(decl_body) = d'.(decl_body)) ->
  ren_b Γ Δ (fun i => i).
Proof.
  intros hl h i decl e. destruct (nth_error Δ i) as [d'|] eqn:e'.
  - exists d'. split; [reflexivity|]. rewrite <- (h _ _ _ e e'). destruct (decl_body decl); cbn; try reflexivity.
    all: f_equal; apply rename_ext; intros x; reflexivity.
  - exfalso. apply nth_error_None in e'. assert (i < #|Γ|) by (apply nth_error_Some; congruence). lia.
Qed.

End Unrename.
