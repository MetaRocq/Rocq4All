(* Distributed under the terms of the MIT license. *)
(** Context evidence for one-context comparison. A retained domain can move
    into the runtime context when descending under a product. No fresh
    normalization certificate is introduced by this move. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder
 TemplateConversionPrincipalReaders TemplateConversionHeadRanks TemplateConversionComparisonRanks.
From Equations Require Import Equations.
From Stdlib Require Import Lia.
Import TemplateConversionContextOrder TemplateConversionRank TemplateConversionHeadOrder.
Import TemplateConversionCertificateRenameSize.
Module C := TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Section ContextOrder.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : C.DeepNormalizationIn Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

(** The sum, rather than just separate child bounds, leaves room for the
    context constructor that retains the domain. *)
Lemma direct_product_components Γ na sa sb A B n s
 (parent : C.deep_type Σ Γ (tProd na sa sb A B) n s) :
 {nA & {nB & {domain : C.deep_type Σ Γ A nA sa &
   {codomain : C.deep_type Σ (Γ ,, vass na sa A) B nB sb &
    (1 + csize domain + csize codomain < csize parent)%nat}}}}.
Proof.
 unfold C.deep_type in parent. depelim parent.
 rename parent1 into reducing. rename parent2 into normal.
 unfold C.deep_red_type in reducing. depelim reducing.
 unfold C.whred in reducing1. depelim reducing1.
 - unfold C.deep_type_whnf in normal. depelim normal.
   + exists nA, nB, normal1, normal2.
     cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec]. lia.
   + exfalso. now eapply deep_whne_not_product.
 - exfalso. eapply (deep_whnf_nostep wfΣ hNorm hInj).
   + apply C.dn_whnf_prod.
   + exact reducing1_1.
Qed.

Theorem direct_product_context_descent Γ Δ nΔ na sa sb A B n s
 (context : C.deep_context Σ Γ Δ nΔ)
 (parent : C.deep_type Σ (Γ ,,, Δ) (tProd na sa sb A B) n s) :
 {nA & {nB & {domain : C.deep_type Σ (Γ ,,, Δ) A nA sa &
   {codomain : C.deep_type Σ (Γ ,,, (vass na sa A :: Δ)) B nB sb &
    comparison_forest_lt
      [pack_comparison_certificate (C.dn_context_assum Σ Γ Δ na sa A nΔ nA context domain);
       pack_comparison_certificate codomain]
      [pack_comparison_certificate context; pack_comparison_certificate parent]}}}}.
Proof.
 destruct (direct_product_components _ _ _ _ _ _ _ _ parent)
   as [nA [nB [domain [codomain smaller]]]].
 exists nA, nB, domain, codomain.
 change (S (csize context + csize domain) + (csize codomain + 0) <
   csize context + (csize parent + 0))%nat. lia.
Qed.

(** Both codomains retain their original source contexts. The runtime context
    is extended with the left domain; accounting for that extension does not
    require copying either parent certificate. Context transport of the right
    operand is a separate obligation. *)
Theorem direct_product_pair_context_descent Γ Δ nΔ Ξ
 na sa sb A B n s nb sc sd D E m r
 (context : C.deep_context Σ Γ Δ nΔ)
 (left : C.deep_type Σ (Γ ,,, Δ) (tProd na sa sb A B) n s)
 (right : C.deep_type Σ Ξ (tProd nb sc sd D E) m r) :
 {nΔ' & {nB & {nE &
   {extended : C.deep_context Σ Γ (vass na sa A :: Δ) nΔ' &
    {body_left : C.deep_type Σ (Γ ,,, (vass na sa A :: Δ)) B nB sb &
     {body_right : C.deep_type Σ (Ξ ,, vass nb sc D) E nE sd &
       comparison_forest_lt
         [pack_comparison_certificate extended; pack_comparison_certificate body_left;
          pack_comparison_certificate body_right]
         [pack_comparison_certificate context; pack_comparison_certificate left;
          pack_comparison_certificate right]}}}}}}.
Proof.
 destruct (direct_product_components _ _ _ _ _ _ _ _ left)
   as [nA [nB [domain [body_left smaller_left]]]].
 destruct (direct_product_components _ _ _ _ _ _ _ _ right)
   as [nD [nE [other_domain [body_right smaller_right]]]].
 exists _, nB, nE,
   (C.dn_context_assum Σ Γ Δ na sa A nΔ nA context domain), body_left, body_right.
 change (S (csize context + csize domain) + (csize body_left + (csize body_right + 0)) <
   csize context + (csize left + (csize right + 0)))%nat. lia.
Qed.

(** A lookup takes its type certificate from the destination context at the
    declaration's prefix. This does not assert any bound from a certificate
    in a merely convertible source context. *)
Theorem direct_context_entry_head Γ Δ nΔ
 (context : C.deep_context Σ Γ Δ nΔ) i declaration
 (selected : nth_error Δ i = Some declaration) :
 {head : template_head_task (Σ := Σ) (Γ ,,, skipn (S i) Δ) declaration.(decl_type) &
   (template_head_task_size head < csize context)%nat}.
Proof.
 destruct (template_context_entry _ context i declaration selected)
   as [n [entry smaller]].
 destruct (template_retained_type_head _ entry) as [head lower].
 exists head. exact (Nat.lt_trans _ _ _ lower smaller).
Qed.
(** The runtime reader lifts a declaration type out of its prefix. Its head
    evidence stays strictly below the retained full-context certificate. *)
Theorem direct_context_entry_lifted_head Γ Δ nΔ (context : C.deep_context Σ Γ Δ nΔ)
 (valid : wf_local Σ (Γ ,,, Δ)) i declaration
 (selected : nth_error Δ i = Some declaration) :
 {head : template_head_task (Σ := Σ) (Γ ,,, Δ) (lift0 (S i) declaration.(decl_type)) &
  (template_head_task_size head < certified_derivation_size _ context)%nat}.
Proof.
 destruct (direct_context_entry_head Γ Δ nΔ context i declaration selected)
   as [head smaller].
 assert (destination : (Γ ,,, skipn (S i) Δ) ,,, firstn (S i) Δ = Γ ,,, Δ).
 { unfold app_context. rewrite app_assoc, firstn_skipn. reflexivity. }
 assert (width : #|firstn (S i) Δ| = S i).
 { rewrite length_firstn. apply Nat.min_l. apply nth_error_Some_length in selected. lia. }
 assert (wfDestination : wf_local Σ ((Γ ,,, skipn (S i) Δ) ,,, firstn (S i) Δ)).
 { now rewrite destination. }
 destruct (template_head_task_lift wfΣ _ (firstn (S i) Δ) _ head wfDestination)
  as [lifted same].
 revert lifted same. rewrite destination, width. intros lifted same.
 exists lifted. rewrite same. exact smaller.
Qed.
End ContextOrder.

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
Section InitialContext.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (normalizes : C.DeepNormalizationIn Σ).

(** The additional context resource follows from the existing normalization
    hypothesis. It is not an extra theory parameter. *)
Lemma direct_context_normalization Γ (valid : wf_local Σ Γ) :
 {nΓ & C.deep_context Σ [] Γ nΓ}.
Proof.
 induction valid as [|Γ na s A valid ih sorted|Γ na s b A valid ih typed].
 - eexists. apply C.dn_context_nil.
 - destruct ih as [nΓ prefix].
   destruct (comparison_type_normalization wfΣ normalizes (unlift_TypUniv sorted))
     as [nA domain].
   eexists. eapply (C.dn_context_assum Σ [] Γ na s A nΓ nA); [exact prefix|].
   change (C.deep_type Σ (Γ ++ []) A nA s). now rewrite app_nil_r.
 - destruct ih as [nΓ prefix].
   destruct (@C.deep_type_normalization_in cf gc Σ normalizes Γ b A s
     (unlift_TermTyp typed) (unlift_TypUniv typed)) as [nA [nb value]].
   pose proof (domain := C.deep_normal_boundary Σ Γ b nb A nA s value).
   eexists. eapply (C.dn_context_def Σ [] Γ na s b A nΓ nA nb); [exact prefix| |].
   + change (C.deep_type Σ (Γ ++ []) A nA s). now rewrite app_nil_r.
   + change (C.deep_normal Σ (Γ ++ []) b nb A nA s). now rewrite app_nil_r.
Qed.
End InitialContext.
