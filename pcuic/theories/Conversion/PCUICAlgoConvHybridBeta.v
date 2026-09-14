(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICValidity PCUICValidityFull PCUICSubstitution
  PCUICSubslet PCUICAlgoConvSound PCUICSortRelevance PCUICTelescopeChain
  PCUICCumulTyping.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** The closure of the type changes made by [type_Cumul]. Each edge retains
    the target sorting at precisely the index of its conversion. Different
    edges may use different sorts. Thus transport does not need to compose
    conversions at incompatible indices or invoke specification validity. *)
Inductive typed_cumul_path {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
    : term -> term -> Type :=
| tcp_refl A : typed_cumul_path Σ Γ A A
| tcp_cons A B C s :
    typing Σ Γ B (tSort s) ->
    cumulSpec0 typing Σ Γ Cumul A B (tSort s) ->
    typed_cumul_path Σ Γ B C -> typed_cumul_path Σ Γ A C.

Arguments tcp_refl {cf Σ Γ} A.
Arguments tcp_cons {cf Σ Γ A B C s} _ _ _.

Section Paths.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma typed_cumul_path_trans Γ A B C :
  typed_cumul_path Σ Γ A B -> typed_cumul_path Σ Γ B C ->
  typed_cumul_path Σ Γ A C.
Proof. induction 1; intro h; [exact h|eapply tcp_cons; eauto]. Qed.

Lemma typing_along_cumul_path Γ t A B :
  typed_cumul_path Σ Γ A B -> typing Σ Γ t A -> typing Σ Γ t B.
Proof.
  induction 1 as [A|A B C s hB hc hp IH]; intro ht; [exact ht|].
  apply IH. now eapply type_Cumul.
Qed.

Lemma conversion_along_cumul_path Γ pb t u A B :
  typed_cumul_path Σ Γ A B ->
  cumulSpec0 typing Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u B.
Proof.
  induction 1 as [A|A B C s hB hc hp IH]; intro htu; [exact htu|].
  apply IH. now eapply cumul_Cumul.
Qed.

Lemma typed_cumul_path_subst0 {wfΣ : wf Σ} Γ na A a B C :
  typing Σ Γ a A -> wf_local Σ (Γ ,, vass na A) ->
  typed_cumul_path Σ (Γ ,, vass na A) B C ->
  typed_cumul_path Σ Γ (B {0 := a}) (C {0 := a}).
Proof.
  intros ha wfΓ h. induction h as [B|B C D s hC hc hp IH].
  - apply tcp_refl.
  - eapply tcp_cons; [exact (substitution0 hC ha)| |exact IH].
    exact (substitution_cumulSpec0_0 (subslet_ass_tip ha) wfΓ hc).
Qed.

End Paths.

(** Lambda generation loses no [type_Cumul] steps. In particular, its
    conclusion does not falsely assert a single conversion at one sort. *)
Lemma typing_lambda_cumul_path {cf : checker_flags} {Σ : global_env_ext}
    Γ t T (ht : typing Σ Γ t T) :
  forall na A b, t = tLambda na A b ->
  ∑ B, lift_typing typing Σ Γ (j_vass na A) *
    typing Σ (Γ ,, vass na A) b B *
    typed_cumul_path Σ Γ (tProd na A B) T.
Proof.
  induction ht; intros na0 A0 b0 he; try discriminate he.
  - inversion he; subst. exists B. split; [split; assumption|apply tcp_refl].
  - destruct (IHht1 _ _ _ he) as [B0 [[hj hb] hp]].
    exists B0. split; [exact (hj, hb)|].
    eapply typed_cumul_path_trans; [exact hp|].
    exact (tcp_cons ht2 c (tcp_refl _)).
Qed.

(** The product-injectivity fact needed by beta: domains move
    contravariantly, and codomains move in the original lambda context.
    It concerns only TYPES and their cumulative paths, not reduction or
    algorithmic conversion. It is deliberately a named hypothesis, not an
    instance or axiom. Deriving it from weak-head type-constructor
    injectivity remains separate from the beta proof below. *)
Definition TypedProductPathInjectivity {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
  forall Γ na0 A0 B0 na A B s0 s,
    typing Σ Γ (tProd na0 A0 B0) (tSort s0) ->
    typing Σ Γ (tProd na A B) (tSort s) ->
    typed_cumul_path Σ Γ (tProd na0 A0 B0) (tProd na A B) ->
    typed_cumul_path Σ Γ A A0 *
    typed_cumul_path Σ (Γ ,, vass na0 A0) B0 B.

Section ExistingChains.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma typed_cumul_path_to_chain Γ A B :
  typed_cumul_path Σ Γ A B -> Chain Σ Γ A B.
Proof.
  induction 1 as [A|A B C s hB hc hp IH].
  - apply chain_nil.
  - eapply chain_cons; [now exists s|exact IH].
Qed.

(** The bridge to the pre-existing, undecorated chain notion is explicit
    about its cost: reconstructing the target sortings uses the repository's
    still-conditional specification boundary theorem. The beta proof itself
    does not need that theorem. *)
Lemma chain_to_typed_cumul_path {wfΣ : wf Σ} (gaps : cumul_typing_gaps Σ) Γ A B :
  Chain Σ Γ A B -> typed_cumul_path Σ Γ A B.
Proof.
  induction 1 as [A|A B C [s hc] hp IH].
  - apply tcp_refl.
  - eapply tcp_cons; [|exact hc|exact IH].
    exact (snd (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ hc)).
Qed.

Lemma typed_product_path_injectivity_of_chain {wfΣ : wf Σ}
    (gaps : cumul_typing_gaps Σ) (hPi : chain_tProd_inj Σ) :
  TypedProductPathInjectivity Σ.
Proof.
  intros Γ na0 A0 B0 na A B s0 s hP0 hP hp.
  destruct (hPi _ _ _ _ _ _ _ _ _ hP0 hP (typed_cumul_path_to_chain _ _ _ hp))
    as [hA hB].
  split; now apply (chain_to_typed_cumul_path gaps).
Qed.
End ExistingChains.

Section Beta.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The transport part is unconditional: when product injectivity has
    supplied these two paths, substitution preserves every edge and its
    sorting witness. This also exposes the exact use of injectivity. *)
Lemma beta_of_component_paths Γ na0 A0 b B0 A B a :
  lift_typing typing Σ Γ (j_vass na0 A0) ->
  typing Σ (Γ ,, vass na0 A0) b B0 -> typing Σ Γ a A ->
  typed_cumul_path Σ Γ A A0 ->
  typed_cumul_path Σ (Γ ,, vass na0 A0) B0 B ->
  typing Σ Γ (b {0 := a}) (B {0 := a}) *
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na0 A0 b) a)
    (b {0 := a}) (B {0 := a}).
Proof.
  intros hj hb ha hA hB.
  pose proof (typing_along_cumul_path _ _ _ _ hA ha) as ha0.
  pose proof (typed_cumul_path_subst0 _ _ _ _ _ _ ha0 (typing_wf_local hb) hB) as hp.
  split.
  - eapply typing_along_cumul_path; [exact hp|exact (substitution0 hb ha0)].
  - eapply conversion_along_cumul_path; [exact hp|].
    destruct (validity_sort_full hb) as [sB hB0].
    exact (cumul_beta typing Σ Γ Conv na0 A0 b a B0 sB hj hb hB0 ha0).
Qed.

Context (hPi : TypedProductPathInjectivity Σ).

Lemma beta_at_assigned_product_typed Γ na0 A0 b na A B s a :
  typing Σ Γ (tProd na A B) (tSort s) ->
  typing Σ Γ (tLambda na0 A0 b) (tProd na A B) ->
  typing Σ Γ a A ->
  typing Σ Γ (b {0 := a}) (B {0 := a}) *
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na0 A0 b) a)
    (b {0 := a}) (B {0 := a}).
Proof.
  intros hP hf ha.
  destruct (typing_lambda_cumul_path _ _ _ hf _ _ _ eq_refl)
    as [B0 [[hj hb] hp]].
  pose proof (type_Lambda Σ Γ na0 A0 b B0 hj hb) as hf0.
  destruct (validity_sort_full hf0) as [s0 hP0].
  destruct (hPi _ _ _ _ _ _ _ _ _ hP0 hP hp) as [hA hB].
  exact (beta_of_component_paths _ _ _ _ _ _ _ _ hj hb ha hA hB).
Qed.
End Beta.

(** Beta at ANY assigned application type, including cumulative changes
    above the application as well as above the lambda. No head-reduction
    soundness, normalization, algorithmic completeness, or endpoint-typing
    gap is assumed. *)
Theorem beta_typing_and_conversion_of_product_paths {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ}
    (hPi : TypedProductPathInjectivity Σ) Γ na A b a T :
  typing Σ Γ (tApp (tLambda na A b) a) T ->
  typing Σ Γ (b {0 := a}) T *
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na A b) a) (b {0 := a}) T.
Proof.
  intro ht.
  remember (tApp (tLambda na A b) a) as t eqn:he.
  revert wfΣ hPi na A b a he.
  induction ht; intros wfΣ hPi name0 dom0 body0 arg0 he; try discriminate he.
  - inversion he; subst. eapply beta_at_assigned_product_typed; eassumption.
  - destruct (IHht1 wfΣ hPi _ _ _ _ he) as [hred hc]. split.
    + eapply type_Cumul; [exact hred|exact ht2|exact c].
    + eapply cumul_Cumul; [exact hc|exact ht2|exact c].
Qed.

Corollary beta_obligation_of_product_paths {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ}
    (hPi : TypedProductPathInjectivity Σ) : beta_obligation Σ.
Proof.
  intros Γ na A b a T ht.
  exact (snd (beta_typing_and_conversion_of_product_paths hPi _ _ _ _ _ _ ht)).
Qed.

Corollary beta_subject_reduction_of_product_paths {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ}
    (hPi : TypedProductPathInjectivity Σ) Γ na A b a T :
  typing Σ Γ (tApp (tLambda na A b) a) T -> typing Σ Γ (b {0 := a}) T.
Proof.
  intro ht.
  exact (fst (beta_typing_and_conversion_of_product_paths hPi _ _ _ _ _ _ ht)).
Qed.

Corollary beta_obligation_of_chain_injectivity {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ} (gaps : cumul_typing_gaps Σ)
    (hPi : chain_tProd_inj Σ) : beta_obligation Σ.
Proof.
  exact (beta_obligation_of_product_paths
    (typed_product_path_injectivity_of_chain gaps hPi)).
Qed.
