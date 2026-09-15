(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICNormalReduction PCUICNormalSound PCUICNormal.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition ambiguity_binder : aname :=
  {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition ambiguity_family_type (s : sort) :=
  tProd ambiguity_binder (tSort sProp) (tSort s).
Definition ambiguity_type (f p : nat) :=
  tProd ambiguity_binder (tApp (tRel f) (tRel p)) (tSort sProp).
Definition ambiguity_form (f p : nat) (s : sort) :=
  nfProd Relevant
    (nfApp (nfRel f) (nfSort sProp) (nfSort s) (nfRel p)) (nfSort sProp).

Section Cumulativity.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.
Context (wfΓ : wf_local Σ Γ).

Local Lemma prop_binder :
  lift_typing typing Σ Γ (j_vass_s ambiguity_binder (tSort sProp) (Sort.super sProp)).
Proof.
  split; [exact tt|]. exists (Sort.super sProp). split.
  - apply type_Sort; [exact wfΓ|exact I].
  - split; reflexivity.
Qed.

Local Lemma prop_context : wf_local Σ (Γ ,, vass ambiguity_binder (tSort sProp)).
Proof.
  constructor; [exact wfΓ|]. split; [exact tt|].
  exists (Sort.super sProp). split.
  - apply type_Sort; [exact wfΓ|exact I].
  - split; [exact I|reflexivity].
Qed.

Lemma ambiguity_family_sorted s : wf_sort Σ s ->
  typing Σ Γ (ambiguity_family_type s)
    (tSort (Sort.sort_of_product (Sort.super sProp) (Sort.super s))).
Proof.
  intro ws. apply type_Prod; [exact prop_binder|].
  apply type_Sort; [exact prop_context|exact ws].
Qed.

(** A neutral family can be assigned either product type by ordinary
    cumulativity. This changes the codomain recorded by [nfApp]. *)
Lemma ambiguity_family_cumul lo hi f :
  wf_sort Σ lo -> wf_sort Σ hi -> leq_sort Σ lo hi ->
  typing Σ Γ f (ambiguity_family_type lo) ->
  typing Σ Γ f (ambiguity_family_type hi).
Proof.
  intros wl wh le hf.
  eapply type_Cumul; [exact hf|exact (ambiguity_family_sorted hi wh)|].
  eapply cumul_Prod; [reflexivity|exact prop_binder| |].
  - apply cumul_Refl, type_Sort; [exact wfΓ|exact I].
  - apply cumul_Sort; [exact prop_context|exact wl|exact wh|exact le].
Qed.

Local Lemma sort_deep s (ws : wf_sort Σ s) :
  deep_type Σ Γ (tSort s) (nfSort s) (Sort.super s).
Proof.
  eapply dn_type_red; [|now apply dn_type_sort, type_Sort].
  apply dn_red_type; [now apply type_Sort|apply dn_red_refl|apply dn_whnf_sort|].
  apply cumul_Refl. now apply type_Sort.
Qed.

Local Lemma proposition_variable_normal p :
  typing Σ Γ (tRel p) (tSort sProp) -> whne Σ Γ (tRel p) ->
  deep_normal Σ Γ (tRel p) (nfRel p) (tSort sProp) (nfSort sProp) (Sort.super sProp).
Proof.
  intros hp wp.
  assert (hProp : typing Σ Γ (tSort sProp) (tSort (Sort.super sProp)))
    by (apply type_Sort; [exact wfΓ|exact I]).
  eapply dn_normal_red with (A' := tSort sProp) (t' := tRel p).
  - apply dn_red_type; [exact hProp|apply dn_red_refl|apply dn_whnf_sort|].
    now apply cumul_Refl.
  - apply dn_red_term; [exact hProp|exact hp|apply dn_red_refl| |].
    + now apply dn_whnf_ne.
    + now apply cumul_Refl.
  - eapply dn_normal_neutral.
    + now apply dn_type_sort.
    + exact I.
    + intros i u args md id e hd.
      destruct (mkApps_nisApp (eq_sym e) eq_refl) as [eh _]. discriminate eh.
    + now apply dn_neutral_rel.
  - reflexivity.
Qed.

Lemma ambiguity_application_normal f p s :
  wf_sort Σ s -> typing Σ Γ (tRel f) (ambiguity_family_type s) ->
  typing Σ Γ (tRel p) (tSort sProp) ->
  whne Σ Γ (tRel f) -> whne Σ Γ (tRel p) ->
  deep_type Σ Γ (tApp (tRel f) (tRel p))
    (nfApp (nfRel f) (nfSort sProp) (nfSort s) (nfRel p)) s.
Proof.
  intros ws hf hp wf wp.
  pose proof (ambiguity_family_sorted s ws) as hPi.
  assert (ht : typing Σ Γ (tApp (tRel f) (tRel p)) (tSort s)).
  { exact (type_App Σ Γ (tRel f) ambiguity_binder (tSort sProp) (tSort s)
      _ (tRel p) hPi hf hp). }
  assert (wt : whne Σ Γ (tApp (tRel f) (tRel p)))
    by (apply dn_whne_app; [exact wf|reflexivity]).
  eapply dn_type_red.
  - apply dn_red_type; [exact ht|apply dn_red_refl|now apply dn_whnf_ne|].
    now apply cumul_Refl.
  - apply dn_type_neutral; [exact ht|exact wt|].
    eapply dn_neutral_app with (na := ambiguity_binder)
      (A := tSort sProp) (B := tSort s) (s1 := Sort.super sProp).
    + exact wt.
    + now apply dn_neutral_rel with
        (s := Sort.sort_of_product (Sort.super sProp) (Sort.super s)).
    + exact (sort_deep sProp I).
    + eapply dn_type_red.
      * apply dn_red_type; [|apply dn_red_refl|apply dn_whnf_sort|].
        -- apply type_Sort; [exact prop_context|exact ws].
        -- apply cumul_Refl, type_Sort; [exact prop_context|exact ws].
      * apply dn_type_sort, type_Sort; [exact prop_context|exact ws].
    + exact (proposition_variable_normal p hp wp).
Qed.
End Cumulativity.

(** The outer type and its sorting are fixed. Only the sorting chosen when
    normalizing its domain changes. Both choices are admitted by
    [dn_type_prod]. *)
Theorem ambiguity_product_normal_forms {cf : checker_flags} {Σ : global_env_ext}
    {Γ : context} (wfΓ : wf_local Σ Γ) (lo hi : Universe.t) f p :
  wf_sort Σ (sType lo) -> wf_sort Σ (sType hi) ->
  leq_sort Σ (sType lo) (sType hi) ->
  typing Σ Γ (tRel f) (ambiguity_family_type (sType lo)) ->
  typing Σ Γ (tRel p) (tSort sProp) ->
  whne Σ Γ (tRel f) -> whne Σ Γ (tRel p) ->
  let S := Sort.sort_of_product (sType lo) (Sort.super sProp) in
  deep_type_whnf Σ Γ (ambiguity_type f p) (ambiguity_form f p (sType lo)) S *
  deep_type_whnf Σ Γ (ambiguity_type f p) (ambiguity_form f p (sType hi)) S.
Proof.
  intros wl wh le hf hp wf wp S.
  pose proof (ambiguity_application_normal wfΓ f p (sType lo) wl hf hp wf wp) as nl.
  pose proof (ambiguity_family_cumul wfΓ _ _ _ wl wh le hf) as hf'.
  pose proof (ambiguity_application_normal wfΓ f p (sType hi) wh hf' hp wf wp) as nh.
  pose proof (deep_type_typing _ _ _ _ _ nl) as hApp.
  assert (hj : lift_typing typing Σ Γ
    (j_vass_s ambiguity_binder (tApp (tRel f) (tRel p)) (sType lo))).
  { exact (tt, existT _ (sType lo) (hApp, conj eq_refl eq_refl)). }
  assert (wfP : wf_local Σ (Γ ,, vass ambiguity_binder (tApp (tRel f) (tRel p)))).
  { constructor; [exact wfΓ|]. exact (tt, existT _ (sType lo) (hApp, conj I eq_refl)). }
  assert (hProp : typing Σ (Γ ,, vass ambiguity_binder (tApp (tRel f) (tRel p)))
    (tSort sProp) (tSort (Sort.super sProp))) by (apply type_Sort; [exact wfP|exact I]).
  pose proof (type_Prod Σ Γ ambiguity_binder _ _ _ _ hj hProp) as hP.
  pose proof (sort_deep wfP sProp I) as nProp.
  split; eapply dn_type_prod; [exact hP|exact nl|exact nProp|exact hP|exact nh|exact nProp].
Qed.

Lemma ambiguity_forms_unequal phi f p lo hi :
  ~ eq_sort phi lo hi ->
  normal_form_eqb phi (ambiguity_form f p lo) (ambiguity_form f p hi) = false.
Proof.
  intro ne. unfold ambiguity_form. cbn [normal_form_eqb].
  assert (es : normal_sort_eqb phi sProp sProp = true)
    by (apply normal_sort_eqb_spec; reflexivity).
  assert (ed : normal_sort_eqb phi lo hi = false).
  { destruct (normal_sort_eqb phi lo hi) eqn:e; [|reflexivity].
    exfalso. apply ne. now apply normal_sort_eqb_spec. }
  rewrite !eqb_refl es ed. reflexivity.
Qed.

(** The same case data, indices and outer sort can select both outcomes.
    The hypotheses only ask that its two guard types have certified
    reductions to the product above. Constant motives supply precisely
    this situation. *)
Theorem irrelevant_case_inconsistent_of_ambiguous_product
    {cf : checker_flags} {Σ : global_env_ext} {Γ ci pred c brs}
    (d : irrelevant_case_data Σ Γ ci pred c brs) lo hi f p :
  wf_sort Σ (sType lo) -> wf_sort Σ (sType hi) ->
  leq_sort Σ (sType lo) (sType hi) -> ~ eq_sort Σ (sType lo) (sType hi) ->
  typing Σ (ic_context d) (tRel f) (ambiguity_family_type (sType lo)) ->
  typing Σ (ic_context d) (tRel p) (tSort sProp) ->
  whne Σ (ic_context d) (tRel f) -> whne Σ (ic_context d) (tRel p) ->
  ic_sort d = Sort.sort_of_product (sType lo) (Sort.super sProp) ->
  normal_derivation Σ (nj_red_type (ic_context d) (ic_left d) (ambiguity_type f p) (ic_sort d)) ->
  normal_derivation Σ (nj_red_type (ic_context d) (ic_right d) (ambiguity_type f p) (ic_sort d)) ->
  IrrelevantCaseTestConsistent Σ -> False.
Proof.
  intros wl wh le ne hf hp wf wp es rl rr consistent.
  destruct (ambiguity_product_normal_forms (ic_context_wf d) lo hi f p
    wl wh le hf hp wf wp) as [nl nh].
  rewrite -es in nl, nh.
  pose (ll := dn_type_red Σ _ _ _ _ _ rl nl).
  pose (rlow := dn_type_red Σ _ _ _ _ _ rr nl).
  pose (rhigh := dn_type_red Σ _ _ _ _ _ rr nh).
  pose proof (consistent _ _ _ _ _ d d _ _ _ _ ll rlow ll rhigh) as e.
  rewrite normal_form_eqb_refl (ambiguity_forms_unequal Σ f p _ _ ne) in e.
  discriminate e.
Qed.
