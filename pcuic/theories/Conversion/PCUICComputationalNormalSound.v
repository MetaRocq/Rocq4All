(* Distributed under the terms of the MIT license. *)
(** Comparison soundness for computational normalizations.
    Typing is a hypothesis of the semantic results, never a premise of
    [PCUICDeepNormal.normal_derivation]. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEquality PCUICAstUtils PCUICCases PCUICFixTyping
  PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICAnnotatedValidity PCUICConversionChain
  PCUICAnnotatedProjection PCUICCtxInst PCUICAnnotatedBeta PCUICRenameTyp
  PCUICEndpointTyping PCUICBranchInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv
  PCUICDeepNormal PCUICNormalFormEquality PCUICNormalSound
  PCUICNormalInjectivity.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ComputationalSoundness.

(** Inverting typing of an annotated node should retain a typing at its
    principal type, not merely the conversion chain to the assigned type. *)
Lemma typing_principal {cf : checker_flags} {Σ : global_env_ext}
    {Γ t T} (ht : typing Σ Γ t T) :
  ∑ A, head_type Σ Γ t A × typing Σ Γ t A × Chain Σ Γ A T.
Proof.
  pose proof ht as ht0. induction ht.
  all: try solve [eexists; split; [econstructor; try eassumption|];
    split; [exact ht0|constructor]].
  - destruct c0.
    eexists. split; [econstructor; eassumption|].
    split; [exact ht0|constructor].
  - destruct (IHht1 ht1) as [A0 [hhead [hprincipal ch]]].
    exists A0. split; [exact hhead|]. split; [exact hprincipal|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
Qed.

(** Heterogeneous conversion chains can be read at the source's sort.
    Endpoint typing and type uniqueness provide each retyping step. *)
Lemma chain_comparison_at_sort {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ A B s} :
  Chain Σ Γ A B -> typing Σ Γ A (tSort s) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros ch. induction ch as [A|A B C [r hc] ch ih]; intros hA.
  - now apply cumul_Refl.
  - pose proof (conversion_retype wfΣ hc hA) as hc'.
    eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local hA))|exact hc'|].
    apply ih. exact (cumul_typing wfΣ _ _ _ _ _ hc').2.
Qed.

Lemma typing_types_comparison {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ t A B s} :
  typing Σ Γ t A -> typing Σ Γ t B -> typing Σ Γ A (tSort s) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros ht ht' hA. apply (chain_comparison_at_sort wfΣ); [|exact hA].
  exact (typing_unique wfΣ Γ t A B ht ht').
Qed.

Definition atomic_whnf_origin (j : normalization_judgment) : Type :=
  match j with
  | nj_type_whnf _ t n _ | nj_normal_whnf _ t n _ _ _
  | nj_neutral _ t n _ _ => forall a, normal_atom n = Some a -> a = t
  | _ => unit
  end.

Lemma normal_derivation_atomic_whnf_origin {cf : checker_flags}
    {Σ : global_env_ext} j (h : normal_derivation Σ j) : atomic_whnf_origin j.
Proof.
  induction h; cbn [atomic_whnf_origin normal_atom] in *;
    try exact tt; try (intros atom ea; discriminate ea);
    try (intros atom ea; inversion ea; reflexivity); try assumption.
  all: try (rw read_normal_instance_encode; intros a ea; now inversion ea).
Qed.

Theorem deep_normal_whnf_atomic_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ t u A B n m nA nB s s' T a b} :
  deep_normal_whnf Σ Γ t n A nA s ->
  deep_normal_whnf Σ Γ u m B nB s' ->
  typing Σ Γ t T -> typing Σ Γ u T ->
  normal_atom n = Some a -> normal_atom m = Some b ->
  normal_form_eqb Σ n m = true -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros hn hm ht hu ea eb e.
  pose proof (normal_derivation_atomic_whnf_origin _ hn a ea) as ->.
  pose proof (normal_derivation_atomic_whnf_origin _ hm b eb) as ->.
  eapply normal_atoms_eqb_sound; eassumption.
Qed.

(** Proof erasure is semantically justified by the input typings and the
    proposition's sorting. It needs no typing information from normalization. *)
Theorem deep_normal_proof_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} {Γ t u A n m nA nB} :
  typing Σ Γ t A -> typing Σ Γ u A -> typing Σ Γ A (tSort sProp) ->
  deep_normal Σ Γ t n A nA sProp ->
  deep_normal Σ Γ u m A nB sProp ->
  normal_form_eqb Σ n m = true -> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu hA hn hm e. eapply cumul_PI; [exact ht|exact hu|].
  exists sProp. split; [exact hA|reflexivity].
Qed.

Lemma let_step_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na sA a A t B T} :
  typing Σ Γ (tLetIn na sA a A t B) T ->
  cumulSpec0 typing Σ Γ Conv (tLetIn na sA a A t B) (subst1 a 0 t) T.
Proof.
  intro ht. destruct (annotated_let_body ht) as [hj hb].
  pose proof (annotated_validity hb) as [sB hB].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_zeta; eassumption.
Qed.

Lemma rel_step_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ i body T} :
  option_map decl_body (nth_error Γ i) = Some (Some body) ->
  typing Σ Γ (tRel i) T ->
  cumulSpec0 typing Σ Γ Conv (tRel i) (lift0 (S i) body) T.
Proof.
  intros e ht. destruct (nth_error Γ i) as [decl|] eqn:ed;
    cbn in e; try discriminate.
  assert (eb : decl_body decl = Some body) by now inversion e.
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_rel; [exact (typing_wf_local ht)|exact ed|exact eb].
Qed.

Lemma constant_step_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ c decl body u T} :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  typing Σ Γ (tConst c u) T ->
  cumulSpec0 typing Σ Γ Conv (tConst c u) body@[u] T.
Proof.
  intros hd eb ht.
  destruct (inversion_Const_parts ht) as [decl' [hd' hu]].
  assert (decl' = decl) as ->.
  { pose proof hd as hg. pose proof hd' as hg'.
    unshelve eapply declared_constant_to_gen in hg; tea.
    unshelve eapply declared_constant_to_gen in hg'; tea.
    exact (declared_constant_inj _ _ hg' hg). }
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_delta; [exact hd|apply type_Const; eassumption || exact (typing_wf_local ht)|exact eb].
Qed.

Lemma annotated_lambda_body {cf : checker_flags} {Σ : global_env_ext}
    {Γ na sA sB A B t T} :
  typing Σ Γ (tLambda na sA sB A B t) T ->
  typing Σ (Γ ,, vass na sA A) t B.
Proof. intro ht. depind ht; eauto. Qed.

Lemma annotated_lambda_principal_typing {cf : checker_flags} {Σ : global_env_ext}
    {Γ na sA sB A B t T} :
  typing Σ Γ (tLambda na sA sB A B t) T ->
  typing Σ Γ (tLambda na sA sB A B t) (tProd na sA sB A B).
Proof. intro ht. depind ht; [eapply type_Lambda; eassumption|eauto]. Qed.

(** The source typing supplies the product comparison required for general
    beta. Extracting its component comparisons is the injectivity obligation. *)
Lemma beta_annotations_product_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ na sA sB A B na' sA' sB' A' B' b a T} :
  typing Σ Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) T ->
  cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B) (tProd na' sA' sB' A' B')
    (tSort (Sort.sort_of_product sA sB)).
Proof.
  intro ht. destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
  eapply typing_types_comparison;
    [exact wfΣ|exact hf|exact (annotated_lambda_principal_typing hf)|].
  eapply type_Prod; eassumption.
Qed.

Lemma annotated_lambda_parts {cf : checker_flags} {Σ : global_env_ext}
    {Γ na sA sB A B t T} :
  typing Σ Γ (tLambda na sA sB A B t) T ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ×
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ×
  typing Σ (Γ ,, vass na sA A) t B.
Proof.
  intro ht. depind ht; [exact (l, (ht1, ht2))|eauto].
Qed.

Lemma matching_beta_step_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na sA sB A B b a T} :
  typing Σ Γ (tApp na sA sB A B (tLambda na sA sB A B b) a) T ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sA sB A B (tLambda na sA sB A B b) a) (subst1 a 0 b) T.
Proof.
  intro ht. destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_beta; [exact hj|exact hB| |exact ha].
  exact (annotated_lambda_body hf).
Qed.

(** This isolates the missing agreement argument for unrestricted beta:
    once the two nodes' annotations have been compared, beta follows from
    application congruence and the matching-annotation beta rule. *)
Lemma beta_step_comparison_from_annotations {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ na sA sB A B na' sA' sB' A' B' b a T} :
  typing Σ Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) T ->
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (subst1 a 0 b) T.
Proof.
  intros ht ena esa wsa esb wsb hA hB.
  destruct (inversion_App_parts ht) as [hj [hBs [hf ha]]].
  assert (hc : cumulSpec0 typing Σ Γ Conv
    (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a)
    (tApp na' sA' sB' A' B' (tLambda na' sA' sB' A' B' b) a) T).
  { eapply conversion_retype; [exact wfΣ| |exact ht].
    eapply cumul_App; try eassumption; now apply cumul_Refl. }
  eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local ht))|exact hc|].
  apply (matching_beta_step_comparison_sound wfΣ).
  exact (cumul_typing wfΣ _ _ _ _ _ hc).2.
Qed.

(** Beta with COMPARED annotations, which is what a well typed redex has: the
    application and the lambda each store their own, and typing makes the two
    products convertible rather than identical.  The component comparisons are
    the injectivity obligation, and [Property1] discharges it. *)
Lemma beta_step_comparison_injective {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
    {Γ na sA sB A B na' sA' sB' A' B' b a T} :
  typing Σ Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) T ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (subst1 a 0 b) T.
Proof.
  intro ht.
  destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
  destruct (annotated_lambda_parts hf) as [hj' [hB' _]].
  destruct (property1_product_injective hInj Γ na na' sA sA' sB sB' A A' B B'
    (Sort.sort_of_product sA sB) (Sort.sort_of_product sA' sB')
    (Sort.sort_of_product sA sB)
    (type_Prod Σ Γ na A B sA sB hj hB)
    (type_Prod Σ Γ na' A' B' sA' sB' hj' hB')
    (beta_annotations_product_comparison wfΣ ht))
    as [en [ca [wa [cb [wb [cA cB]]]]]].
  exact (beta_step_comparison_from_annotations wfΣ ht en ca wa cb wb cA cB).
Qed.

Lemma beta_step_comparison_equal_types {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ na sA sB A B na' sA' sB' b a T} :
  typing Σ Γ (tApp na sA sB A B (tLambda na' sA' sB' A B b) a) T ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sA sA' = true -> normal_sort_eqb Σ sB sB' = true ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sA sB A B (tLambda na' sA' sB' A B b) a) (subst1 a 0 b) T.
Proof.
  intros ht ena esa esb.
  destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
  destruct (annotated_lambda_parts hf) as [hj' [hB' hb]].
  eapply beta_step_comparison_from_annotations;
    [exact wfΣ|exact ht|exact ena| | | | | |].
  - now apply normal_sort_eqb_spec.
  - exact (typing_wf_sort wfΣ (unlift_TypUniv hj')).
  - now apply normal_sort_eqb_spec.
  - exact (typing_wf_sort wfΣ hB').
  - apply cumul_Refl. exact (unlift_TypUniv hj).
  - now apply cumul_Refl.
Qed.

Lemma app_head_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na sA sB A B f f' a T} :
  typing Σ Γ (tApp na sA sB A B f a) T ->
  cumulSpec0 typing Σ Γ Conv f f' (tProd na sA sB A B) ->
  cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a)
    (tApp na sA sB A B f' a) T.
Proof.
  intros ht hc. destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_App;
    [reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact hj| | |exact hc|].
  - exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
  - exact (typing_wf_sort wfΣ hB).
  - apply cumul_Refl. exact (unlift_TypUniv hj).
  - now apply cumul_Refl.
  - now apply cumul_Refl.
Qed.

(** A typed spine exposes the type and sort stored at each argument. *)
Lemma annotated_mkApps_argument {cf : checker_flags} {Σ : global_env_ext}
    {Γ f args T n a} :
  typing Σ Γ (mkApps f args) T -> nth_error args n = Some a ->
  typing Σ Γ a.(aa_arg) a.(aa_dom) ×
  typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)).
Proof.
  induction args as [|arg args ih] in f, T, n |- *;
    intros ht hn; cbn in ht; destruct n; cbn in hn; try discriminate.
  - inversion hn; subst arg.
    destruct (annotated_mkApps_head ht) as [U hu].
    destruct (inversion_App_parts hu) as [hj [hB [hf ha]]].
    split; [exact ha|exact (unlift_TypUniv hj)].
  - eapply ih; eassumption.
Qed.

Lemma fix_step_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ mfix idx args narg fn a T} :
  typing Σ Γ (mkApps (tFix mfix idx) args) T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some a -> isSortRel a.(aa_sdom) Relevant ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tFix mfix idx) args) (mkApps fn args) T.
Proof.
  intros ht eu ec ea er.
  destruct (annotated_mkApps_argument ht ea) as [ha hA].
  eapply cumul_fix; [exact ht|exact eu|exact ec|exact ea|exact ha|].
  exists a.(aa_sdom). exact (hA, er).
Qed.

Lemma app_argument_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na sA sB A B f a a' T} :
  typing Σ Γ (tApp na sA sB A B f a) T ->
  cumulSpec0 typing Σ Γ Conv a a' A ->
  cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a)
    (tApp na sA sB A B f a') T.
Proof.
  intros ht hc. destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_App;
    [reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact hj| | | |exact hc].
  - exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
  - exact (typing_wf_sort wfΣ hB).
  - apply cumul_Refl. exact (unlift_TypUniv hj).
  - now apply cumul_Refl.
  - now apply cumul_Refl.
Qed.

Lemma mkApps_head_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ f g args :
  (forall A, typing Σ Γ f A -> cumulSpec0 typing Σ Γ Conv f g A) ->
  forall T, typing Σ Γ (mkApps f args) T ->
    cumulSpec0 typing Σ Γ Conv (mkApps f args) (mkApps g args) T.
Proof.
  intros hf. induction args using rev_ind; intros T ht.
  - exact (hf T ht).
  - rw !mkApps_app /= in ht |- *.
    apply (app_head_comparison_sound wfΣ ht).
    apply IHargs. exact (annotated_app_head ht).
Qed.

Lemma mkApps_argument_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ f pre a suffix a' T} :
  typing Σ Γ (mkApps f (pre ++ a :: suffix)) T ->
  (forall A, typing Σ Γ a.(aa_arg) A ->
    cumulSpec0 typing Σ Γ Conv a.(aa_arg) a' A) ->
  cumulSpec0 typing Σ Γ Conv (mkApps f (pre ++ a :: suffix))
    (mkApps f (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
      a.(aa_dom) a.(aa_cod) a' :: suffix)) T.
Proof.
  intros ht ha. rw !mkApps_app /= in ht |- *.
  eapply mkApps_head_comparison_sound; [exact wfΣ| |exact ht].
  intros U hu. apply (app_argument_comparison_sound wfΣ hu).
  apply ha. exact (annotated_app_argument hu).
Qed.

Lemma projection_scrutinee_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ p u pars s c c' T} :
  typing Σ Γ (tProj p u pars s c) T ->
  (forall A, typing Σ Γ c A -> cumulSpec0 typing Σ Γ Conv c c' A) ->
  cumulSpec0 typing Σ Γ Conv (tProj p u pars s c) (tProj p u pars s c') T.
Proof.
  intros ht hc.
  destruct (annotated_projection_inversion ht)
    as [md [id [cd [pd [hd [cu [hct [hlen [hi [hs [hcompat hr]]]]]]]]]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Proj;
    [exact hd|apply compare_sort_refl| |apply cmp_universe_instance_refl; intro z; reflexivity
    |exact cu|exact cu|exact hlen|exact hs| |exact (hc _ hct)|exact hcompat].
  - exact (typing_wf_sort wfΣ hs).
  - exact (cumul_ctx_inst_refl hi).
Qed.

Lemma case_predicate_comparison_refl {cf : checker_flags} {Σ : global_env_ext}
    {Γ ci p ps md id indices} :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p) ->
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps) ->
  cumul_predicate (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    (compare_universe Σ Conv) Γ p p (List.rev (ind_telescope md id p.(puinst))) ps.
Proof.
  intros hs hp. destruct hs.
  unfold cumul_predicate. repeat split.
  - rw indices_eq. exact (cumul_ctx_inst_refl ind_inst).
  - apply cmp_universe_instance_refl. intro z. reflexivity.
  - reflexivity.
  - apply cumul_Refl. rw -(case_predicate_context_eq conv_pctx). exact hp.
Qed.

Lemma case_branches_comparison_refl {cf : checker_flags} {Σ : global_env_ext}
    {Γ ci p ps md id ptm brs} :
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id ptm brs ->
  ∑ typs, cumul_branches (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    Γ p brs brs typs.
Proof.
  intros hb. destruct hb as [hw hb]. clear hw.
  induction hb as [|i cd br cds brs hb hbs ih].
  - exists []. constructor.
  - destruct ih as [typs ih]. destruct hb as [he [hctx [hbody hsort]]].
    exists ((case_branch_type ci.(ci_ind) md id p br ptm i cd).2 :: typs).
    constructor; [|exact ih]. split; [reflexivity|].
    apply cumul_Refl. rw case_branch_type_fst (case_branch_context_eq he) in hbody.
    exact hbody.
Qed.

Lemma annotated_case_parts {cf : checker_flags} {Σ : global_env_ext}
    {Γ ci p c brs T} : typing Σ Γ (tCase ci p c brs) T ->
  ∑ ps md id,
    declared_inductive Σ ci.(ci_ind) md id ×
    typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps) ×
    typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p) ×
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs.
Proof.
  intros ht. depind ht.
  - assert (eidx : p.(pindices) = indices) by (destruct c0; assumption).
    subst indices. exists ps, mdecl, idecl. exact (d, (ht1, (ht2, (c0, c1)))).
  - eauto.
Qed.

Lemma case_scrutinee_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ci p c c' brs T} :
  typing Σ Γ (tCase ci p c brs) T ->
  (forall A, typing Σ Γ c A -> cumulSpec0 typing Σ Γ Conv c c' A) ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p c' brs) T.
Proof.
  intros ht he. destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (he _ hc) as cc.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cc).2 as hc'.
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  pose proof (case_type_sorting hd hp hs hc') as hsort'.
  pose proof (case_type_scrutinee_conv hd hp hs hc hc' cc) as cty.
  assert (hendpoint : typing Σ Γ (tCase ci p c' brs)
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
  { eapply type_Cumul; [eapply type_Case; eassumption|exact hsort|].
    now apply cumul_Sym. }
  destruct (case_branches_comparison_refl hb) as [typs hbr].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Case;
    [exact hd|apply compare_sort_refl|exact hp|exact hs|exact hb|exact hsort
    |exact hp|exact hs|exact hb|exact (case_predicate_comparison_refl hs hp)
    |exact cc|exact hbr|exact hendpoint].
Qed.

(** The walk over a constructor's arguments, read off its typing.  The iota
    and projection comparisons need that walk at the instance the ELIMINATOR
    records, while the reduction rules only compare the two instances. *)
Lemma constructor_telescope_typing {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ind k u args T md id cd} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)).
Proof.
  intros hd ht. depind ht.
  - assert (mdecl = md /\ idecl = id /\ cdecl = cd) as [-> [-> ->]].
    { pose proof hd as hg. pose proof d as hg'.
      unshelve eapply declared_constructor_to_gen in hg; tea.
      unshelve eapply declared_constructor_to_gen in hg'; tea.
      pose proof (declared_constructor_inj hg' hg). intuition congruence. }
    assumption.
  - eauto.
Qed.

(** Transport the recovered constructor telescope across compared instances. *)
Lemma constructor_telescope_at_compared_instance {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ind k u v args T md id cd} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd v)).
Proof.
  intros hd ht hv he.
  pose proof (constructor_telescope_typing wfΣ hd ht) as ha.
  unfold cstr_telescope in ha |- *.
  rw -subst_instance_app_ctx in ha.
  rw -subst_instance_app_ctx.
  exact (ctx_inst_instances (ept_ind_lookup (proj1 hd))
    (constructor_instance_consistent hd ht) hv he (typing_wf_local ht)
    (ept_cstr_telescope_decl hd) ha).
Qed.

(** Iota at a relevant inductive.  A branch is read at the PREDICATE's
    instance, so the walk over the constructor's arguments is transported there
    from the instance the scrutinee records, which the reduction rule only
    compares with it.  Two premises of [cumul_iota_rel] are supplied neither by
    the reduction nor by the redex's typing: the relevance of the scrutinee's
    type AS A TYPE, which needs the inductive's arity spine to be read off the
    declaration, and the equation saying that the constructor node's declared
    type IS the type the scrutinee is used at, which is what splits the
    arguments into the predicate's parameters and pins the motive's indices. *)
Lemma iota_step_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ ci k u args p brs br mdecl idecl cdecl T} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  is_relevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
    = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros hd hrel hbr hlen eu hcd hirl enode ht.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eu) as hu.
  destruct (annotated_case_parts ht) as [ps [md [id [hdi [hp [hc [hs hb]]]]]]].
  assert (md = mdecl /\ id = idecl) as [-> ->].
  { pose proof hdi as hg'. pose proof hd as hg.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  assert (hv : consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst))
    by (destruct hs; assumption).
  pose proof (constructor_telescope_at_compared_instance wfΣ
    (conj hd hcd) hc hv hu) as hargs.
  pose proof (case_type_sorting hdi hp hs hc) as hsort.
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_iota_rel; [exact hd|exact hu|exact hrel|exact hc|exact hirl
    |exact hcd|exact hargs|exact enode|exact hp|exact hs|exact hb|exact hsort
    |exact hbr|exact hlen].
Qed.

(** Iota at an irrelevant inductive.  The reduction rule checks that the
    node's result type and the branch's type have the SAME normal form; the
    specification rule asks for the conversion between them, and for the
    scrutinee's type to be irrelevant as a TYPE, which again needs the arity
    spine.  Everything else is read off the redex's typing and off the
    declaration data the reduction rule already carries. *)
Lemma irrelevant_iota_step_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ci p c brs T}
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  is_irrelevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  cumulSpec0 typing Σ (ic_context d) Conv (ic_left d) (ic_right d)
    (tSort d.(ic_sort)) ->
  typing Σ Γ (tCase ci p c brs) T ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (ic_reduct d) T.
Proof.
  intros hirl hguard ht.
  destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  assert (md = d.(ic_mdecl) /\ id = d.(ic_idecl)) as [-> ->].
  { pose proof hd as hg. pose proof (ic_declared d) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  assert (hcd : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl))
    by (rw (ic_one_constructor d); reflexivity).
  assert (hbr : nth_error brs 0 = Some d.(ic_branch))
    by exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)).
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_iota_irrel; [exact (ic_declared d)|exact (ic_relevance d)
    |exact (ic_elimination d)|exact hc|exact hirl|exact hp|exact hs|exact hb
    |exact hsort|exact hcd|exact hbr|exact hguard].
Qed.

(** Projection of a constructor.  As at iota, the field's type is read off the
    PROJECTION node's instance while the scrutinee's typing walks the
    constructor's arguments at its own, so the walk is transported.  The
    equation pinning the constructor node's declared type, and the typing of
    the projected argument at the node's type, are the two premises of
    [cumul_proj] that remain. *)
Lemma proj_step_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ p u pars s args u' arg mdecl idecl cdecl pdecl T} :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  cstr_node_type p.(proj_ind) mdecl cdecl u args = tInd p.(proj_ind) u pars ->
  typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  typing Σ Γ arg T ->
  cumulSpec0 typing Σ Γ Conv
    (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg T.
Proof.
  intros e eu hd enode ht harg.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _)
    (normal_form_eqb_sym Σ _ _ eu)) as hu.
  destruct (annotated_projection_inversion ht)
    as [md [id [cd [pd [hd' [cu [hc _]]]]]]].
  assert (md = mdecl /\ id = idecl /\ cd = cdecl /\ pd = pdecl)
    as [-> [-> [-> ->]]].
  { pose proof hd as hg. pose proof hd' as hg'.
    unshelve eapply declared_projection_to_gen in hg; tea.
    unshelve eapply declared_projection_to_gen in hg'; tea.
    pose proof (declared_projection_inj hg' hg). intuition congruence. }
  pose proof (constructor_telescope_at_compared_instance wfΣ
    (declared_projection_constructor' hd) hc cu hu) as hargs.
  eapply cumul_proj;
    [exact ht|exact harg|exact e|exact hd|exact hargs|exact enode].
Qed.

(** The check carried by the reduction cases established below.  It is empty
    on every rule whose specification counterpart the reduction itself
    determines, beta and the delta family among them: an application and the
    lambda under it each store their own annotation and typing makes the two
    products convertible, so nothing has to be checked there.  On the four
    eliminators it carries exactly the premises of the specification rule that
    neither the reduction nor the redex's typing supplies, which are listed at
    each case below.  The unrestricted computational relation is unchanged. *)
Fixpoint elementary_reduction {cf : checker_flags} {Σ : global_env_ext}
    {j} (h : normal_derivation Σ j) : Type :=
  match h with
  (* Beta needs no side condition.  The application and the lambda each store
     their own annotation and typing makes the two products convertible, so the
     binder, the two sorts and the two TYPES are all compared rather than
     forced; [beta_step_comparison_injective] reads the comparisons off the
     redex's typing through [Property1]. *)
  | dn_beta _ _ _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_zeta _ _ _ _ _ _ _ | dn_rel _ _ _ _ | dn_delta _ _ _ _ _ _ _
  | dn_fix _ _ _ _ _ _ _ _ _ _ _ => unit
  (* Iota at a relevant inductive: the constructor declaration the reduction
     leaves implicit, the relevance of the scrutinee's TYPE, and the equation
     pinning the constructor node's declared type.  See
     [iota_step_comparison_sound]. *)
  | dn_iota Γ ci k u args p brs br mdecl idecl _ _ _ _ _ =>
      ∑ cdecl, nth_error idecl.(ind_ctors) k = Some cdecl
        × is_relevant typing Σ Γ
            (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
        × cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
            = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))
  (* Iota at an irrelevant inductive: the irrelevance of the scrutinee's TYPE,
     and the conversion between the node's result type and the branch's type,
     of which the rule's equality of normal forms is the algorithmic form. *)
  | dn_iota_irrel Γ ci p c brs d nl nr _ _ _ =>
      is_irrelevant typing Σ Γ
        (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
      × cumulSpec0 typing Σ (ic_context d) Conv (ic_left d) (ic_right d)
          (tSort d.(ic_sort))
  (* Cofix under a case or a projection: the reduct's typing, which
     [cumul_cofix_case] and [cumul_cofix_proj] carry as a premise because
     recovering it means ruling out a relevant cofixpoint scrutinee. *)
  | dn_cofix_case Γ ci p mfix idx args narg fn brs mdecl idecl _ _ _ =>
      forall T, typing Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) T ->
        typing Σ Γ (tCase ci p (mkApps fn args) brs) T
  | dn_cofix_proj Γ p u pars s mfix idx args narg fn _ =>
      forall T, typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
        typing Σ Γ (tProj p u pars s (mkApps fn args)) T
  (* Projection of a constructor: the declaration and the equation pinning the
     constructor node's declared type, as at iota, and the projected
     argument's typing at the node's own type. *)
  | dn_proj Γ p u pars s args u' arg _ _ =>
      (∑ mdecl idecl cdecl pdecl,
        declared_projection Σ p mdecl idecl cdecl pdecl
        × cstr_node_type p.(proj_ind) mdecl cdecl u args
            = tInd p.(proj_ind) u pars)
      × (forall T,
          typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
          typing Σ Γ arg T)
  | dn_fix_arg _ _ _ _ _ _ _ _ _ _ _ _ ha => elementary_reduction ha
  | dn_step_app _ _ _ _ _ _ _ _ _ hf => elementary_reduction hf
  | dn_step_proj _ _ _ _ _ _ _ hc => elementary_reduction hc
  | dn_step_case _ _ _ _ _ _ _ _ _ _ hc => elementary_reduction hc
  | dn_red_refl _ _ => unit
  | dn_red_step _ _ _ _ htu huv => elementary_reduction htu × elementary_reduction huv
  | _ => Empty_set
  end.

Definition reduction_comparison_sound {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_step Γ t u | nj_red Γ t u => forall T,
      typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T
  | _ => unit
  end.

Lemma normal_derivation_elementary_reduction_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
    j (h : normal_derivation Σ j) :
  elementary_reduction h -> reduction_comparison_sound Σ j.
Proof.
  induction h; cbn [elementary_reduction reduction_comparison_sound] in *;
    try solve [intros []].
  - intros _ Ty ht. exact (beta_step_comparison_injective wfΣ hInj ht).
  - intros _ Ty ht. exact (let_step_comparison_sound wfΣ ht).
  - intros _ Ty ht. eapply rel_step_comparison_sound; eassumption.
  - intros _ Ty ht. eapply constant_step_comparison_sound; eassumption.
  - intros [cdecl [hcd [hirl enode]]] Ty ht.
    eapply (iota_step_comparison_sound wfΣ); eassumption.
  - intros [hirl hguard] Ty ht.
    eapply (irrelevant_iota_step_comparison_sound wfΣ); eassumption.
  - intros hre Ty ht. eapply cumul_cofix_case;
      [eassumption|eassumption|exact ht|exact (hre Ty ht)|eassumption].
  - intros hre Ty ht. eapply cumul_cofix_proj;
      [exact ht|exact (hre Ty ht)|eassumption].
  - intros [[mdecl [idecl [cdecl [pdecl [hd enode]]]]] hre] Ty ht.
    eapply (proj_step_comparison_sound wfΣ);
      [eassumption|eassumption|exact hd|exact enode|exact ht|exact (hre Ty ht)].
  - intros _ Ty ht. eapply fix_step_comparison_sound; eassumption.
  - intros he Ty ht. apply (mkApps_argument_comparison_sound wfΣ ht).
    exact (IHh he).
  - intros he Ty ht. apply (app_head_comparison_sound wfΣ ht).
    exact (IHh he _ (annotated_app_head ht)).
  - intros he Ty ht. apply (case_scrutinee_comparison_sound wfΣ ht).
    exact (IHh he).
  - intros he Ty ht. apply (projection_scrutinee_comparison_sound wfΣ ht).
    exact (IHh he).
  - intros _ Ty ht. now apply cumul_Refl.
  - intros [he1 he2] Ty ht. pose proof (IHh1 he1 Ty ht) as hc.
    eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local ht))|exact hc|].
    apply (IHh2 he2 Ty). exact (cumul_typing wfΣ _ _ _ _ _ hc).2.
Qed.

Theorem elementary_whred_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ t u T}
    (hr : whred Σ Γ t u) :
  elementary_reduction hr -> typing Σ Γ t T ->
  typing Σ Γ u T × cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros he ht.
  pose proof (normal_derivation_elementary_reduction_sound wfΣ hInj _ hr he T ht) as hc.
  exact ((cumul_typing wfΣ _ _ _ _ _ hc).2, hc).
Qed.

Fixpoint normal_reduction_check {cf : checker_flags} {Σ : global_env_ext}
    {j} (h : normal_derivation Σ j) : Type :=
  match h with
  | dn_red_term _ _ _ _ _ hr _ | dn_red_type _ _ _ _ hr _ => elementary_reduction hr
  | dn_type_red _ _ _ _ _ hr _ => normal_reduction_check hr
  | dn_normal_red _ _ _ _ _ _ _ _ _ hr _ _ => normal_reduction_check hr
  | _ => unit
  end.

Lemma deep_type_atomic_trace_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ t n s T a}
    (hn : deep_type Σ Γ t n s) :
  normal_reduction_check hn -> typing Σ Γ t T -> normal_atom n = Some a ->
  cumulSpec0 typing Σ Γ Conv t a T.
Proof.
  unfold deep_type in hn. depelim hn.
  cbn [normal_reduction_check]. intros he ht ea.
  match goal with
  | hw : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ =>
    pose proof (normal_derivation_atomic_whnf_origin _ hw a ea) as eorigin
  end.
  subst a.
  match goal with
  | hr : normal_derivation _ (nj_red_type _ _ _ _) |- _ => depelim hr
  end.
  match goal with
  | hr : normal_derivation _ (nj_red _ _ _) |- _ =>
    exact (normal_derivation_elementary_reduction_sound wfΣ hInj _ hr he T ht)
  end.
Qed.

Theorem deep_type_atomic_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ A B n m s s' T a b}
    (hn : deep_type Σ Γ A n s) (hm : deep_type Σ Γ B m s') :
  normal_reduction_check hn -> normal_reduction_check hm ->
  typing Σ Γ A T -> typing Σ Γ B T ->
  normal_atom n = Some a -> normal_atom m = Some b ->
  normal_form_eqb Σ n m = true -> cumulSpec0 typing Σ Γ Conv A B T.
Proof.
  intros en em ht hu ea eb e.
  pose proof (deep_type_atomic_trace_sound wfΣ hInj hn en ht ea) as hta.
  pose proof (deep_type_atomic_trace_sound wfΣ hInj hm em hu eb) as hub.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hta).2 as ha.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hub).2 as hb.
  eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local ht))|exact hta|].
  eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local ht))| |].
  - eapply normal_atoms_eqb_sound; eassumption.
  - now apply cumul_Sym.
Qed.

Lemma deep_normal_atomic_trace_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ t n A nA s T a}
    (hn : deep_normal Σ Γ t n A nA s) :
  normal_reduction_check hn -> typing Σ Γ t T -> normal_atom n = Some a ->
  cumulSpec0 typing Σ Γ Conv t a T.
Proof.
  unfold deep_normal in hn. depelim hn.
  - cbn [normal_reduction_check]. intros he ht ea.
    match goal with
    | hw : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_atomic_whnf_origin _ hw a ea) as eorigin
    end.
    subst a.
    match goal with
    | hr : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => depelim hr
    end.
    match goal with
    | hr : normal_derivation _ (nj_red _ _ _) |- _ =>
      exact (normal_derivation_elementary_reduction_sound wfΣ hInj _ hr he T ht)
    end.
  - cbn [normal_atom]. intros _ _ ea. discriminate ea.
Qed.

(** Atomic comparison, including the checked reductions to the atomic
    endpoints. Typing of the endpoints comes from declarative conversion. *)
Theorem deep_normal_atomic_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
    {Γ t u A B n m nA nB s s' T a b}
    (hn : deep_normal Σ Γ t n A nA s)
    (hm : deep_normal Σ Γ u m B nB s') :
  normal_reduction_check hn -> normal_reduction_check hm ->
  typing Σ Γ t T -> typing Σ Γ u T ->
  normal_atom n = Some a -> normal_atom m = Some b ->
  normal_form_eqb Σ n m = true -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros en em ht hu ea eb e.
  pose proof (deep_normal_atomic_trace_sound wfΣ hInj hn en ht ea) as hta.
  pose proof (deep_normal_atomic_trace_sound wfΣ hInj hm em hu eb) as hub.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hta).2 as ha.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hub).2 as hb.
  eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local ht))|exact hta|].
  eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local ht))| |].
  - eapply normal_atoms_eqb_sound; eassumption.
  - now apply cumul_Sym.
Qed.

End ComputationalSoundness.

Print Assumptions ComputationalSoundness.deep_normal_whnf_atomic_comparison_sound.
Print Assumptions ComputationalSoundness.deep_normal_proof_comparison_sound.
Print Assumptions ComputationalSoundness.normal_derivation_elementary_reduction_sound.
Print Assumptions ComputationalSoundness.deep_normal_atomic_comparison_sound.
Print Assumptions ComputationalSoundness.deep_type_atomic_comparison_sound.
Print Assumptions ComputationalSoundness.elementary_whred_sound.
