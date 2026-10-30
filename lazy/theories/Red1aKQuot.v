(* Distributed under the terms of the MIT license. *)
(** * Red1aKQuot.v — the quotient rules of [red1a_k]: subject reduction and side conditions
      (plan LAZY_URP_NOFUEL §2.14 U3/U6, packet Q1)

    [Red1aK.rk_quot_lift]/[rk_quot_ind] are upstream's certificate rules
    [dn_quot_lift]/[dn_quot_ind] verbatim, so their soundness is upstream's
    ([PCUICComputationalNormalSound.normal_derivation_elementary_reduction_sound],
    the two quotient cases): the matched node's typing and sort
    ([annotated_mkApps_argument]), [cumul_quot_lift]/[cumul_quot_ind] with no
    further nodes, and the reduct's typing at the redex's type from the
    redex's typing alone ([PCUICQuotReductRetyping.quot_reduct_retyping], which
    needs [Property1] and the neutral injectivity [LazyHeads]).

      [quot_lift_sound], [quot_ind_sound] : the redex converts to the reduct
                                             at the redex's type.

    The side conditions the Template-level engine cannot read off its terms
    (the rules' annotations) are derived from typing and well-formedness
    (§2.14 U6), for the engine's soundness (packet Q4):

      [quot_matched_relevant]     : the engine's relevance read (upstream
                                    Template's [template_quot_relevance]) and
                                    the spine's typing give
                                    [isSortRel a.(aa_sdom) Relevant];
      [quot_mk_node_scod]         : a typed [Quot.mk] spine's third node has a
                                    non-propositional stored codomain (the
                                    schema's [Quot r : Type u], product
                                    injectivity);
      [quot_function_domain_declared] : the reduct's node exists (the schema's
                                    fourth binder is a product);
      [agree_template_constant]   : a constant the engine looks up is a
                                    declared constant with the same kind. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICConversionBoundary
  PCUICAnnotatedSpine PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSyntax PCUICNormalInjectivity
  PCUICComputationalNormalSound PCUICQuotReductRetyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.SafeChecker Require TemplateConversionPartial TemplateConversionPartialProofs.
From MetaRocq.Lazy Require Import LazyGuard StagedAgree.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section QuotSound.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}.

(** ** Subject reduction of the two rules *)

Lemma quot_lift_sound {Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  isSortRel n6.(aa_sdom) Relevant -> Sort.is_propositional mk3.(aa_scod) = false ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  typing Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) T ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
    (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T.
Proof.
  intros hd hk dmk hmk hspine hrel hm3 hdom ht.
  pose proof (hre := fst (quot_reduct_retyping wfΣ hInj (lazy_heads hH)) Γ lift u decl mk u' decl'
    n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T hd hk dmk hmk hspine hdom ht).
  destruct (ComputationalSoundness.annotated_mkApps_argument ht (n := 5) (a := n6) eq_refl) as [ha hA].
  eapply cumul_quot_lift with (fa := mk_app_annot na sA sB A B mk3.(aa_arg)) (m3 := mk3) (args := []);
    [| | | |eassumption|reflexivity|eassumption|exact ha| |exact ht|exact hre];
    [eassumption|eassumption|eassumption|eassumption|].
  exists n6.(aa_sdom). split; assumption.
Qed.

Lemma quot_ind_sound {Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  isSortRel n5.(aa_sdom) Relevant ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  typing Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) T ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tConst ind u) [n1; n2; n3; n4; n5])
    (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T.
Proof.
  intros hd hk dmk hmk hspine hrel hdom ht.
  pose proof (hre := snd (quot_reduct_retyping wfΣ hInj (lazy_heads hH)) Γ ind u decl mk u' decl'
    n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T hd hk dmk hmk hspine hdom ht).
  destruct (ComputationalSoundness.annotated_mkApps_argument ht (n := 4) (a := n5) eq_refl) as [ha hA].
  eapply cumul_quot_ind with (fa := mk_app_annot na sA sB A B mk3.(aa_arg)) (args := []);
    [| | | |eassumption|reflexivity|exact ha| |exact ht|exact hre];
    [eassumption|eassumption|eassumption|eassumption|].
  exists n5.(aa_sdom). split; assumption.
Qed.

End QuotSound.

(** ** The side conditions from typing (§2.14 U6) *)
Section QuotSide.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).

(** The relevance read of the Template engine (upstream's
    [template_quot_relevance], the eliminator's declared binder) says
    [Relevant]: the matched node's stored domain sort is relevant. *)
Lemma quot_matched_relevant {Γ c u decl args T matched a} k :
  declared_constant Σ c decl -> decl.(cst_quot) = Some k ->
  (match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end) ->
  typing Σ Γ (mkApps (tConst c u) args) T -> nth_error args matched = Some a ->
  TemplateConversionPartial.TemplatePartial.template_quot_relevance (trans_constant_body decl) u matched
    = Some Relevant ->
  isSortRel a.(aa_sdom) Relevant.
Proof.
  intros hd hk hi ht hn hr.
  destruct (ComputationalSoundness.annotated_mkApps_argument ht hn) as [ha hA].
  rewrite (TemplateConversionPartialProofs.TemplateConversionPartialEndpoint.template_quot_relevance_typed
    wfΣ hInj k hd hk hi ht hn ha hA) in hr.
  injection hr as hr. exact hr.
Qed.

(** A sort convertible to a [Type] is not propositional. *)
Lemma eq_sort_type_not_propositional φ s l :
  compare_sort φ Conv s (sType l) -> Sort.is_propositional s = false.
Proof. destruct s; cbn; easy. Qed.

(** The third node of a typed [Quot.mk] spine stores a non-propositional
    codomain: the head [Quot.mk α r] has the schema's type
    [Π a : α, Quot α r] whose codomain sort is [Type u], and the node's own
    product is convertible to it (product injectivity, [Property1]). *)
Lemma quot_mk_node_scod {Γ mk u' decl' m1 m2 m3 Tq} :
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  typing Σ Γ (mkApps (tConst mk u') [m1; m2; m3]) Tq ->
  Sort.is_propositional m3.(aa_scod) = false.
Proof.
  intros hd hk ht. cbn [mkApps mkApp] in ht.
  pose proof (h2 := annotated_app_head ht).
  pose proof (h1 := annotated_app_head h2).
  pose proof (h0 := annotated_app_head h1).
  destruct (inversion_tConst (wfΣ := wfΣ) h0) as [decl'' [wfΓ [hd'' cu]]].
  rewrite (PCUICNormalComplete.declared_constant_unique wfΣ hd hd'') in cu.
  pose proof (hc := type_Const Σ Γ mk u' decl' wfΓ hd cu).
  destruct (quot_declared_schema wfΣ hd hk) as [quot [mk' [eq [declq [_ _ hs _ _ _ _]]]]].
  rewrite hs in hc. cbn in hc.
  destruct (spine_step wfΣ hInj h1 hc) as [_ hc1]. cbn in hc1.
  destruct (spine_step wfΣ hInj h2 hc1) as [_ hc2]. cbn in hc2.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) h2) as [r hp].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc2) as [r' hp'].
  pose proof (hcmp := types_comparison wfΣ h2 hc2 hp).
  destruct (property1_product_injective hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp' hcmp)
    as [_ [_ [_ [hsB _]]]].
  exact (eq_sort_type_not_propositional _ _ _ hsB).
Qed.

(** The node of the reduct exists: the fourth binder of both eliminator
    schemas is a product. *)
Lemma quot_function_domain_schema q m e k u n1 n2 n3 :
  ((k = QuotLift) + (k = QuotInd)) ->
  ∑ na sA sB A B, quot_function_domain (quot_type q m e k) u n1 n2 n3 = Some (tProd na sA sB A B).
Proof. intros [-> | ->]; do 5 eexists; reflexivity. Qed.

Lemma quot_function_domain_declared {c decl k} u n1 n2 n3 :
  declared_constant Σ c decl -> decl.(cst_quot) = Some k -> ((k = QuotLift) + (k = QuotInd)) ->
  ∑ na sA sB A B, quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B).
Proof.
  intros hd hk hl.
  destruct (quot_declared_schema wfΣ hd hk) as [q [m [e [_ [_ _ hs _ _ _ _]]]]].
  rewrite hs. exact (quot_function_domain_schema q m e k u n1 n2 n3 hl).
Qed.

(** A constant the engine looks up in the (completed) Template environment
    is declared, with the same quotient kind. *)
Lemma agree_template_constant {declarations}
    (agree : env_agree Σ.1.(PCUICEnvironment.declarations) declarations) c cb :
  template_lookup declarations c = Some (Ast.Env.ConstantDecl cb) ->
  ∑ decl, declared_constant Σ c decl × (cb = trans_constant_body decl).
Proof.
  intros hl. destruct (agree_lookup_back wfΣ agree _ _ hl) as [[d|d] [hf ht]]; cbn [trans_global_decl] in ht.
  - injection ht as <-. exists d. split; [|reflexivity].
    apply declared_constant_from_gen. exact hf.
  - destruct (trans_minductive_body c d); discriminate ht.
Qed.

Lemma trans_cst_quot decl : (trans_constant_body decl).(Ast.Env.cst_quot) = decl.(cst_quot).
Proof. reflexivity. Qed.

End QuotSide.
