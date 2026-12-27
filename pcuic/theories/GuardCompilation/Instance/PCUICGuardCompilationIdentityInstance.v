(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.GuardCompilation Require Import PCUICGuardCompilationSpecification PCUICGuardCompilationLemmas.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound.
From Equations.Prop Require Import DepElim.
Import PCUICEnvironment.

Local Lemma translate_list_identity {A} (f : A -> option A)
    (same : forall x, f x = Some x) xs :
  translate_list f xs = Some xs.
Proof.
  induction xs as [|x xs ih]; [reflexivity|].
  unfold translate_list in *. simpl. now rewrite same, ih.
Qed.

Section IdentityOnSyntax.
Context (f : term -> option term) (same : forall t, f t = Some t).

Lemma translate_context_identity Γ :
  translate_context f Γ = Some Γ.
Proof.
  apply translate_list_identity. intros [na [b|] ty s]; unfold translate_decl, translate_optional;
    cbn; now rewrite !same.
Qed.

Local Lemma constructor_identity c :
  translate_constructor_body f c = Some c.
Proof.
  destruct c. unfold translate_constructor_body. simpl.
  rewrite translate_context_identity, (translate_list_identity _ same).
  now rewrite same.
Qed.

Local Lemma component_identity i :
  translate_one_inductive_body f i = Some i.
Proof.
  assert (projs : forall p, translate_projection_body f p = Some p)
    by (intros []; unfold translate_projection_body; cbn; now rewrite same).
  destruct i. unfold translate_one_inductive_body. simpl.
  rewrite translate_context_identity, same, (translate_list_identity _ constructor_identity),
    (translate_list_identity _ projs). reflexivity.
Qed.

Lemma translate_global_decl_identity d :
  translate_global_decl f d = Some d.
Proof.
  destruct d as [[ty [body|] univs rel quot height abbrev opaque]|m];
    try solve [unfold translate_global_decl, translate_constant_body, translate_optional;
      cbn; now rewrite !same].
  destruct m. simpl. unfold translate_mutual_inductive_body. simpl.
  rewrite translate_context_identity, (translate_list_identity _ component_identity).
  reflexivity.
Qed.

End IdentityOnSyntax.

Lemma translate_environment_same compile Σ :
  (forall Σ' t, compile Σ' t = Some t) ->
  translate_environment compile Σ = Some Σ.
Proof.
  intros same. destruct Σ as [[u ds r] ext].
  assert (hdecls : translate_global_declarations compile u r ds = Some ds).
  { induction ds as [|[kn d] ds ih]; [reflexivity|].
    cbn [translate_global_declarations]. rewrite ih.
    rewrite translate_global_decl_identity by apply same. reflexivity. }
  unfold translate_environment, translate_global_env. simpl. rewrite hdecls. reflexivity.
Qed.

Definition identity_tFix (_ : global_env_ext) (defs : mfixpoint) (i : nat) :=
  Some (tFix defs i).

Lemma identity_fixpoint_translation Σ t :
  translate_fixpoints identity_tFix Σ t = Some t.
Proof. apply translate_fixpoints_identity. reflexivity. Qed.

Lemma translate_environment_identity Σ :
  translate_environment (translate_fixpoints identity_tFix) Σ = Some Σ.
Proof. apply translate_environment_same, identity_fixpoint_translation. Qed.

Theorem identity_compilation cf pc gc :
  GuardCompilationSpecification cf pc gc gc (translate_fixpoints identity_tFix).
Proof.
  apply fixpoint_compilation_specification.
  - intros Σ wfΣ. exists Σ. split; auto.
    apply translate_environment_same, identity_fixpoint_translation.
  - intros Σ Σ' Γ t T _ hΣ ht.
    rewrite translate_environment_same in hΣ by apply identity_fixpoint_translation.
    injection hΣ as <-.
    exists Γ, t, T. cbv zeta.
    rewrite !identity_fixpoint_translation.
    repeat split; auto.
    apply translate_context_identity, identity_fixpoint_translation.
Qed.

Theorem identity_relative_consistency cf pc gc Σ :
  @wf_ext pc cf gc Σ ->
  consistency cf gc Σ ->
  consistency cf gc Σ.
Proof.
  intros wfΣ consistent.
  apply (relative_consistency (identity_compilation cf pc gc) Σ wfΣ).
  intros Σ' env _.
  rewrite translate_environment_identity in env. injection env as <-.
  exact consistent.
Qed.

Section IdentityFixpointSpecification.
Context (cf : checker_flags) (gc : GuardChecker) (Σ : global_env_ext)
  (empty : forall Σ defs, @guard_obligations gc Σ defs = []).

Local Lemma identity_fixpoint_context Γ :
  translate_context (translate_fixpoints identity_tFix Σ) Γ = Some Γ.
Proof. apply translate_context_identity, identity_fixpoint_translation. Qed.

Local Lemma identity_fixpoint_block defs :
  translate_mfixpoint (translate_fixpoints identity_tFix Σ) defs = Some defs.
Proof.
  apply translate_mfixpoint_same. induction defs; constructor; auto.
  split; apply identity_fixpoint_translation.
Qed.

Local Lemma identity_fixpoint_spine args :
  translate_spine (translate_fixpoints identity_tFix Σ) args = Some args.
Proof.
  apply translate_list_identity. intros [].
  unfold translate_annot. cbn. now rewrite !identity_fixpoint_translation.
Qed.

Local Lemma typed_fixpoint_types Γ defs index T :
  @typing cf gc Σ Γ (tFix defs index) T ->
  All_def_type_c (@typing cf gc Σ) Γ defs.
Proof. intros h. depind h; eauto. Qed.

Lemma identity_tFix_lift : compile_tFix_lift identity_tFix Σ.
Proof. intros defs i out n k h. injection h as <-. reflexivity. Qed.

Lemma identity_tFix_subst : compile_tFix_subst identity_tFix Σ.
Proof.
  intros defs i out values values' k hvalues hout.
  rewrite translate_list_identity in hvalues by apply identity_fixpoint_translation.
  injection hvalues as <-. injection hout as <-. reflexivity.
Qed.

Theorem identity_fixpoint_specification :
  FixpointCompilationSpecification cf gc gc identity_tFix Σ Σ.
Proof.
  constructor.
  - intros Γ source_defs translated_defs index compiled amount depth _ _.
    apply identity_tFix_lift.
  - intros Γ source_defs translated_defs index compiled values values' depth _ _.
    apply identity_tFix_subst.
  - intros defs i out u h. injection h as <-. reflexivity.
  - intros Γ Γ' defs defs' hΓ hdefs hs _ _ _.
      apply forall_nth_error_Alli. intros i d hi.
      rewrite identity_fixpoint_context in hΓ. injection hΓ as <-.
      rewrite identity_fixpoint_block in hdefs. injection hdefs as <-.
      exists (tFix defs i). split; [reflexivity|].
      destruct hs. eapply type_Fix; eauto using wf_local_c_of_wf_local.
      rewrite empty. constructor.
  - intros Γ Γ' defs defs' block other i d out out' hΓ hblock hother hs hs' _ _ _ _ hc hi h1 h2 _ _.
      rewrite identity_fixpoint_context in hΓ. injection hΓ as <-.
      rewrite identity_fixpoint_block in hblock, hother.
      injection hblock as <-. injection hother as <-.
      injection h1 as <-. injection h2 as <-.
      destruct hs, hs'.
      eapply conv_Fix; eauto using All_def_type_of_c, All_def_body_of_c.
      all: rewrite empty; constructor.
  - intros Γ Γ' defs defs' block raised i T' out out' cumulative _ _ _ hc h1 h2 ht1 ht2.
      injection h1 as <-. injection h2 as <-.
      eapply conv_fix_up; [exact cumulative|exact ht2|exact ht1|].
      apply raises_up_premise; [exact cumulative| |exact hc].
      apply on_def_type_typing, All_def_type_of_c.
      exact (typed_fixpoint_types _ _ _ _ ht1).
  - intros Γ Γ' defs defs' i args args' narg fn arg Targ T T' out d' values
        hΓ hdefs hargs hi hout hvalues ht hunfold hcon harg htarg hrel _ ht'.
      rewrite identity_fixpoint_context in hΓ. injection hΓ as <-.
      rewrite identity_fixpoint_block in hdefs. injection hdefs as <-.
      rewrite identity_fixpoint_spine in hargs. injection hargs as <-.
      rewrite translate_list_identity in hvalues by apply identity_fixpoint_translation.
      injection hvalues as <-. injection hout as <-.
      unfold unfold_fix in hunfold. rewrite hi in hunfold. injection hunfold as <- <-.
      eapply conv_fix; try eassumption.
      unfold unfold_fix. now rewrite hi.
Qed.


End IdentityFixpointSpecification.
