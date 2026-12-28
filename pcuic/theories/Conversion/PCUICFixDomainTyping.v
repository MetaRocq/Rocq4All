(* Distributed under the terms of the MIT license. *)
(** Domain obligations of a typed block of fixpoints.

    [type_Fix] and [conv_Fix] ask the typing of the domain obligations of a
    block ([PCUICGuard.domain_obligations]): for the abstractions of each body
    the guard reads, the variable of the signature at the abstraction's own
    domain, and the abstraction's codomain and body in the signature's
    context.  A body typed at its signature has them when products are
    injective: the abstraction's principal product and the signature's product
    are related by a chain, which collapses to a chain of the domains and of
    the codomains.  This is the script of
    [ComputationalSoundness.beta_step_comparison_injective]. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedTypingUnique PCUICConversionChain PCUICConversionBoundary
  PCUICSubstitution PCUICWeakeningTyp PCUICTelescopeWf PCUICFixObligation PCUICGuard
  PCUICGuardObligations PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICChainCollapse PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import ComputationalSoundness.

Section FixDomainTyping.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
Context {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ).

(** An abstraction typed at a product, read in the product's context. *)
Lemma lambda_at_product {Γ na sA sB A B na' sA' sB' A' B' b} :
  Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
  Σ ⨾ Γ ⊢ tLambda na' sA' sB' A' B' b : tProd na sA sB A B ->
  Σ ⨾ Γ ,, vass na sA A ⊢ tRel 0 : lift0 1 A' ×
  Σ ⨾ Γ ,, vass na sA A ⊢ B' : tSort sB' ×
  Σ ⨾ Γ ,, vass na sA A ⊢ b : B' ×
  Σ ⨾ Γ ,, vass na sA A ⊢ b : B.
Proof.
  intros hB hf.
  destruct (annotated_lambda_parts hf) as [hj' [hB' hb']].
  pose proof (annotated_lambda_principal_typing hf) as hf'.
  assert (wfΓ' : wf_local Σ (Γ ,, vass na sA A)) by exact (typing_wf_local hB).
  pose proof (weakening Σ Γ [vass na sA A] _ _ wfΣ wfΓ' hf) as w1.
  pose proof (weakening Σ Γ [vass na sA A] _ _ wfΣ wfΓ' hf') as w2.
  pose proof (weakening Σ Γ [vass na sA A] _ _ wfΣ wfΓ'
    (type_Prod Σ Γ na' A' B' sA' sB' hj' hB')) as hp.
  cbn in w1, w2, hp.
  pose proof (typing_unique wfΣ _ _ _ _ w2 w1) as ch.
  destruct (chain_product_collapse wfΣ hNorm hInj hp ch) as [chA hcod].
  pose proof (type_Rel Σ _ 0 (vass na sA A) wfΓ' eq_refl) as hRel. cbn in hRel.
  assert (hr0 : Σ ;;; Γ ,, vass na sA A |- tRel 0 : lift0 1 A').
  { exact (type_chain_with_sortings (chain_sym chA)
      (chain_target_sortings_of wfΣ _) _ hRel). }
  pose proof (hcod _ hr0) as chB.
  rw !beta_subst_rel0_lift_id in chB.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na' sA' A'])
    (Γ'' := [vass na sA A]) wfΓ' hb') as hw.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na' sA' A'])
    (Γ'' := [vass na sA A]) wfΓ' hB') as hwB.
  cbn in hw, hwB.
  pose proof (substitution0 (wfΣ := wfΣ) hw hr0) as hbB.
  pose proof (substitution0 (wfΣ := wfΣ) hwB hr0) as hBB.
  rw !beta_subst_rel0_lift_id in hbB.
  rw !beta_subst_rel0_lift_id in hBB.
  pose proof (type_chain_with_sortings chB (chain_target_sortings_of wfΣ _) _ hbB) as hb.
  exact (hr0, (hBB, (hbB, hb))).
Qed.

(** A body of the shape the depth asks, typed at its type, agrees with it. *)
Lemma dom_agree_typed T : forall n b Γ s,
  dom_shape n b T ->
  Σ ⨾ Γ ⊢ T : tSort s -> Σ ⨾ Γ ⊢ b : T ->
  dom_agree (typing Σ) n Γ b T.
Proof.
  induction T; intros [|dn] b Γ s0 hs hT hb.
  all: try exact tt.
  all: try (cbn in hs; unfold is_true in hs; discriminate).
  - (* a lift: the walk reads through it *)
    cbn in hs. destruct (inversion_tUp hT) as [hA [w l]].
    exact (IHT (S dn) b Γ _ hs hA (type_Lower _ _ _ _ _ _ hb hA w l)).
  - destruct b; try (cbn in hs; unfold is_true in hs; discriminate). cbn in hs.
    pose proof (unlift_TypUniv (inversion_Prod_dom hT)) as hA.
    pose proof (inversion_Prod_codom hT) as hB.
    destruct (lambda_at_product hB hb) as [h1 [h2 [h3 h4]]].
    cbn. refine (hA, (h1, (h2, (h3, _)))).
    exact (IHT2 dn _ _ _ hs hB h4).
Qed.

(** The domain obligations of an accepted block whose bodies are typed. *)
Lemma domain_obligations_typed Γ mfix :
  fix_guard Σ Γ mfix ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mfix ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mfix).
Proof.
  intros hg hobl hbod.
  apply (domain_agree_obligations (typing Σ) (guard_depth Σ) Γ mfix (fix_context mfix)).
  pose proof (hsh := guard_depth_shape Σ Γ mfix hg hobl).
  apply forallb_All in hsh.
  eapply All_impl; [exact (All_mix hsh hbod)|]. intros d [sh hd]. cbn in sh.
  destruct hd as [hb [s [hty _]]]. cbn in hb, hty.
  rewrite fix_context_length in hb, hty.
  eapply dom_agree_typed; [|exact hty|exact hb].
  now rewrite dom_shape_lift.
Qed.

End FixDomainTyping.
