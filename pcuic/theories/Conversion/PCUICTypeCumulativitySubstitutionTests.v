(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalComplete PCUICNormalCumulativity PCUICNormalSound
  PCUICTypeCumulativity PCUICTypeCumulativityTransport PCUICTypeCumulativityRules
  PCUICTypeCumulativitySubstitution PCUICSubslet PCUICCumulativitySpec.
Import TypingCertificates.
Set Default Goal Selector "!".

Local Definition env : global_env_ext := empty_ext empty_global_env.
Local Definition u0 := Sort.type0.
Local Definition u1 := Sort.super u0.
Local Definition u2 := Sort.super u1.
Local Definition na : binder_annot name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Local Definition funty := tProd na u2 u2 (tSort u1) (tSort u1).
Local Definition funsort := Sort.sort_of_product u2 u2.
Local Definition identity := tLambda na u2 u2 (tSort u1) (tSort u1) (tRel 0).
Local Definition app f := tApp na u2 u2 (tSort u1) (tSort u1) f (tSort u0).
Local Definition prod0 A := tProd na u1 u1 A (tSort u0).
Local Definition prod1 A := tProd na u1 u2 A (tSort u1).

Section Tests.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (wfΣ : wf env) (normalizes : DeepNormalizationIn env)
  (injective : Property1 env) (heads : DeclarativeComparisonInjectivity env).

Local Lemma wf0 : wf_sort env u0.
Proof. apply wf_sort_type0. Qed.
Local Lemma wf1 : wf_sort env u1.
Proof. apply wf_sort_super, wf0. Qed.

Local Lemma sort1_binder Γ : wf_local env Γ ->
  lift_typing typing env Γ (j_vass_s na (tSort u1) u2).
Proof.
  intro local. split; [exact tt|]. exists u2. split.
  - apply type_Sort; [exact local|exact wf1].
  - split; reflexivity.
Qed.

Local Lemma identity_typed : typing env [] identity funty.
Proof.
  assert (local : wf_local env ([] ,, vass na u2 (tSort u1))).
  { constructor; [constructor|apply sort1_binder; constructor]. }
  apply type_Lambda.
  - apply sort1_binder; constructor.
  - apply type_Sort; [exact local|exact wf1].
  - exact (type_Rel env _ 0 (vass na u2 (tSort u1)) local eq_refl).
Qed.

Local Lemma funty_typed : typing env [] funty (tSort funsort).
Proof.
  apply type_Prod; [apply sort1_binder; constructor|].
  apply type_Sort; [constructor; [constructor|apply sort1_binder; constructor]|exact wf1].
Qed.

Local Lemma app_typed Γ f : typing env Γ f funty -> typing env Γ (app f) (tSort u1).
Proof.
  intro typed. pose proof (typing_wf_local typed) as local.
  change (typing env Γ (app f) (subst10 (tSort u0) (tSort u1))).
  apply type_App.
  - exact (sort1_binder Γ local).
  - apply type_Sort; [constructor; [exact local|exact (sort1_binder Γ local)]|exact wf1].
  - exact typed.
  - apply type_Sort; [exact local|exact wf0].
Qed.

Local Lemma products_ordered Γ A : typing env Γ A (tSort u1) ->
  type_cumul env Γ (prod0 A) (prod1 A).
Proof.
  intro typed.
  assert (binder : lift_typing typing env Γ (j_vass_s na A u1)).
  { split; [exact tt|]. exists u1. split; [exact typed|split; reflexivity]. }
  assert (local : wf_local env (Γ ,, vass na u1 A)).
  { constructor; [exact (typing_wf_local typed)|exact binder]. }
  eapply type_cumul_prod; [exact wfΣ|exact normalizes|exact injective|exact binder| | | |].
  - apply type_Sort; [exact local|exact wf0].
  - apply type_Sort; [exact local|exact wf1].
  - apply normal_sort_leqb_spec. vm_compute. reflexivity.
  - apply type_cumul_sort; [exact local|exact wf0|exact wf1|].
    apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.

Local Definition fctx := [vass na funsort funty].
Local Lemma fctx_local : wf_local env fctx.
Proof.
  constructor; [constructor|]. split; [exact tt|]. exists funsort.
  split; [exact funty_typed|split; reflexivity].
Qed.
Local Lemma f_typed : typing env fctx (tRel 0) funty.
Proof. exact (type_Rel env _ 0 (vass na funsort funty) fctx_local eq_refl). Qed.
Local Lemma before_substitution : type_cumul env fctx (prod0 (app (tRel 0))) (prod1 (app (tRel 0))).
Proof. apply products_ordered, app_typed, f_typed. Qed.

(** The source domain has a neutral head. Substituting the lambda produces
    a beta redex, so normal-form renaming alone cannot establish this check. *)
Example substitution_creates_a_beta_redex :
  type_cumul env [] (prod0 (app identity)) (prod1 (app identity)).
Proof.
  exact (type_cumul_substitution1 (wfΣ := wfΣ) normalizes injective heads
    identity_typed before_substitution).
Qed.

Example rules_characterize_the_new_redex :
  type_cumul_rules env [] (prod0 (app identity)) (prod1 (app identity)).
Proof.
  apply (type_cumul_rules_complete wfΣ normalizes injective heads).
  exact substitution_creates_a_beta_redex.
Qed.

Local Definition extra := [vass na u1 (tSort u0)].
Local Lemma extended_local : wf_local env (fctx ,,, extra).
Proof.
  constructor; [exact fctx_local|]. split; [exact tt|]. exists u1. split.
  - apply type_Sort; [exact fctx_local|exact wf0].
  - split; reflexivity.
Qed.

Example substitution_beneath_a_retained_binder :
  type_cumul env extra (prod0 (app identity)) (prod1 (app identity)).
Proof.
  pose proof (type_cumul_lift wfΣ extended_local before_substitution) as lifted.
  exact (type_cumul_substitution (wfΣ := wfΣ) normalizes injective heads
    (Γ := []) (Γ' := fctx) (Δ := extra) (subslet_ass_tip identity_typed) lifted).
Qed.

Local Definition defctx := [vdef na funsort identity funty].
Local Lemma defctx_local : wf_local env defctx.
Proof.
  constructor; [constructor|]. split; [exact identity_typed|]. exists funsort.
  split; [exact funty_typed|split; reflexivity].
Qed.

Example substitution_of_a_context_definition :
  type_cumul env [] (prod0 (app identity)) (prod1 (app identity)).
Proof.
  assert (source : type_cumul env defctx (prod0 (app (tRel 0))) (prod1 (app (tRel 0)))).
  { apply products_ordered, app_typed.
    exact (type_Rel env _ 0 (vdef na funsort identity funty) defctx_local eq_refl). }
  exact (type_cumul_substitution0 (wfΣ := wfΣ) normalizes injective heads
    (subslet_def_tip identity_typed) source).
Qed.

Example substitution_preserves_promoted_checking :
  cumulative_check env [] identity
    (tProd na u2 (Sort.super u2) (tSort u1) (tSort u2)).
Proof.
  assert (ordered : type_cumul env fctx funty
      (tProd na u2 (Sort.super u2) (tSort u1) (tSort u2))).
  { eapply type_cumul_prod; [exact wfΣ|exact normalizes|exact injective|apply sort1_binder; exact fctx_local| | | |].
    - apply type_Sort; [constructor; [exact fctx_local|apply sort1_binder; exact fctx_local]|exact wf1].
    - apply type_Sort; [constructor; [exact fctx_local|apply sort1_binder; exact fctx_local]|apply wf_sort_super, wf1].
    - apply normal_sort_leqb_spec. vm_compute. reflexivity.
    - apply type_cumul_sort; [constructor; [exact fctx_local|apply sort1_binder; exact fctx_local]|exact wf1|apply wf_sort_super, wf1|].
      apply normal_sort_leqb_spec. vm_compute. reflexivity. }
  assert (checked : cumulative_check env fctx (tRel 0)
    (tProd na u2 (Sort.super u2) (tSort u1) (tSort u2))).
  { exists funty. split; [constructor; exact f_typed|exact ordered]. }
  exact (cumulative_check_substitution1 (wfΣ := wfΣ) normalizes injective heads identity_typed checked).
Qed.
End Tests.
