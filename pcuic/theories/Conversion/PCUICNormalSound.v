(* Distributed under the terms of the MIT license. *)
(** Established cases and transport lemmas for deep comparison soundness. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp
  PCUICEndpointTyping PCUICContextConversionTyp PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICProofSubstitution
  PCUICInstTyp PCUICInstDef PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalFormEquality PCUICNormalInjectivity.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The full comparison theorem to be established: both terms are normalized
    at the same assigned type, and the finite comparison of their forms is
    enough for declarative conversion. *)
Definition DeepNormalComparisonSound {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
  forall Γ t u A n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ u m A mA s' ->
    normal_form_eqb Σ n m = true ->
    cumulSpec0 typing Σ Γ Conv t u A.

(** A comparison under a binder moves the right normalization derivation
    into the left context.  Keeping declaration bodies fixed is necessary
    for the reductions of relative variables to agree. *)
Definition normal_ctx_bodies_eq (Δ Γ : context) : Prop :=
  forall i, option_map decl_body (nth_error Δ i) =
    option_map decl_body (nth_error Γ i).

(** Identity substitutions only inspect declaration types and bodies.  The
    stored sort is checked by [wf_local] in the target context. *)
Definition normal_ctx_data_eq (Γ Δ : context) : Type :=
  All2 (fun d d' => decl_type d = decl_type d' ×
    decl_body d = decl_body d') Γ Δ.

Lemma normal_ctx_data_eq_refl {Γ} : normal_ctx_data_eq Γ Γ.
Proof.
  induction Γ as [|d Γ ih]; constructor; [split; reflexivity|exact ih].
Qed.

Lemma normal_ctx_data_eq_snoc {Γ Δ d d'} :
  normal_ctx_data_eq Γ Δ ->
  decl_type d = decl_type d' -> decl_body d = decl_body d' ->
  normal_ctx_data_eq (Γ ,, d) (Δ ,, d').
Proof. intros h ht hb. constructor; [exact (ht, hb)|exact h]. Qed.

Lemma normal_ctx_data_eq_vass_sort {Γ na na' s s' A} :
  normal_ctx_data_eq
    (Γ ,, vass na s A) (Γ ,, vass na' s' A).
Proof.
  apply normal_ctx_data_eq_snoc; [exact normal_ctx_data_eq_refl|reflexivity|reflexivity].
Qed.

Lemma normal_ctx_data_eq_identity {cf : checker_flags}
    {Σ : global_env_ext} {Γ Δ} :
  normal_ctx_data_eq Γ Δ -> wf_local Σ Δ -> Σ ;;; Δ ⊢ ids : Γ.
Proof.
  intros he hw. split.
  - intros x decl hn. rw subst_ids.
    destruct (All2_nth_error_Some _ _ he hn) as [decl' [hn' [ht _]]].
    rw ht. exact (type_Rel Σ Δ x decl' hw hn').
  - intros x decl hn b hb.
    destruct (All2_nth_error_Some _ _ he hn) as [decl' [hn' [ht hbody]]].
    rw hbody in hb.
    left. exists x, decl'.
    split; [reflexivity|]. split; [exact hn'|]. cbn. split.
    + rw hb. f_equal. sigma. reflexivity.
    + rw ht. sigma. reflexivity.
Qed.

Lemma normal_ctx_data_eq_typing {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ t T} :
  normal_ctx_data_eq Γ Δ -> wf_local Σ Δ ->
  typing Σ Γ t T -> typing Σ Δ t T.
Proof.
  intros he hw ht.
  pose proof (type_inst hw (normal_ctx_data_eq_identity he hw) ht) as h.
  now rw !subst_ids in h.
Qed.

Lemma normal_ctx_data_eq_cumul {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ pb t u T} :
  normal_ctx_data_eq Γ Δ -> wf_local Σ Δ ->
  cumulSpec0 typing Σ Γ pb t u T ->
  cumulSpec0 typing Σ Δ pb t u T.
Proof.
  intros he hw hc.
  pose proof (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ hc).1) as hwΓ.
  pose proof (cumulSpec0_inst hw (normal_ctx_data_eq_identity he hw)
    (wf_local_closed_context hwΓ) hc) as h.
  now rw !subst_ids in h.
Qed.

Lemma normal_vass_sort_typing {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na na' s s' A t T} :
  wf_local Σ (Γ ,, vass na' s' A) ->
  typing Σ (Γ ,, vass na s A) t T ->
  typing Σ (Γ ,, vass na' s' A) t T.
Proof.
  intros hw ht.
  exact (normal_ctx_data_eq_typing wfΣ normal_ctx_data_eq_vass_sort hw ht).
Qed.

Lemma normal_vass_sort_cumul {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na na' s s' A pb t u T} :
  wf_local Σ (Γ ,, vass na' s' A) ->
  cumulSpec0 typing Σ (Γ ,, vass na s A) pb t u T ->
  cumulSpec0 typing Σ (Γ ,, vass na' s' A) pb t u T.
Proof.
  intros hw hc.
  exact (normal_ctx_data_eq_cumul wfΣ normal_ctx_data_eq_vass_sort hw hc).
Qed.

Lemma normal_ctx_bodies_eq_refl {Γ} : normal_ctx_bodies_eq Γ Γ.
Proof. intro i; reflexivity. Qed.

Lemma normal_ctx_bodies_eq_snoc {Δ Γ d d'} :
  normal_ctx_bodies_eq Δ Γ -> decl_body d = decl_body d' ->
  normal_ctx_bodies_eq (Δ ,, d) (Γ ,, d').
Proof. intros h e [|i]; cbn; [now rw e|exact (h i)]. Qed.

Definition normal_ctx_move {cf : checker_flags} (Σ : global_env_ext)
    (Δ Γ : context) : Type :=
  cumul_ctx Σ Δ Γ × wf_local Σ Δ × normal_ctx_bodies_eq Δ Γ.

Lemma normal_ctx_move_refl {cf : checker_flags} {Σ : global_env_ext} {Γ} :
  wf_local Σ Γ -> normal_ctx_move Σ Γ Γ.
Proof.
  intro h. split; [exact (cumul_ctx_pb_refl h)|].
  split; [exact h|exact normal_ctx_bodies_eq_refl].
Qed.

Lemma normal_ctx_move_typing {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ t A} :
  normal_ctx_move Σ Δ Γ -> typing Σ Γ t A -> typing Σ Δ t A.
Proof.
  intros [hc [hw _]] ht.
  exact (context_cumulativity_typing hc hw ht).
Qed.

Lemma normal_ctx_move_cumul {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ pb t u A} :
  normal_ctx_move Σ Δ Γ ->
  cumulSpec0 typing Σ Γ pb t u A ->
  cumulSpec0 typing Σ Δ pb t u A.
Proof.
  intros [hc [hw _]] h.
  exact (context_cumulativity_cumulSpec0 hc hw h).
Qed.

Lemma normal_ctx_move_vass {cf : checker_flags} {Σ : global_env_ext}
    {Δ Γ na na' s A A'} :
  normal_ctx_move Σ Δ Γ ->
  wf_local Σ (Δ ,, vass na' s A') ->
  eq_binder_annot na' na ->
  cumulSpec0 typing Σ Δ Conv A' A (tSort s) ->
  typing Σ Δ A (tSort s) ->
  normal_ctx_move Σ (Δ ,, vass na' s A') (Γ ,, vass na s A).
Proof.
  intros [hc [hw hb]] hw' e hAA' hA. split; [|split].
  - constructor; [exact hc|].
    eapply all_decls_alpha_vass; [exact e|].
    split; [eapply cumulSpec0_change_pb; exact hAA'|exact hA].
  - exact hw'.
  - apply normal_ctx_bodies_eq_snoc; [exact hb|reflexivity].
Qed.

(** [Ξ] has the declaration types of the right context and the stored sorts
    of the left one.  It lets context conversion handle changed domains while
    identity substitution handles changed sort annotations. *)
Definition normal_ctx_bridge {cf : checker_flags} (Σ : global_env_ext)
    (Γ Δ : context) : Type :=
  ∑ Ξ, normal_ctx_move Σ Γ Ξ ×
    normal_ctx_data_eq Δ Ξ × wf_local Σ Ξ.

Lemma normal_ctx_bridge_refl {cf : checker_flags} {Σ : global_env_ext} {Γ} :
  wf_local Σ Γ -> normal_ctx_bridge Σ Γ Γ.
Proof.
  intro hw. exists Γ.
  exact (normal_ctx_move_refl hw, (normal_ctx_data_eq_refl, hw)).
Qed.

Lemma normal_ctx_bridge_typing {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ t T} :
  normal_ctx_bridge Σ Γ Δ -> typing Σ Δ t T -> typing Σ Γ t T.
Proof.
  intros [Ξ [hm [he hw]]] ht.
  apply (normal_ctx_move_typing wfΣ hm).
  exact (normal_ctx_data_eq_typing wfΣ he hw ht).
Qed.

Lemma normal_ctx_bridge_cumul {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ pb t u T} :
  normal_ctx_bridge Σ Γ Δ ->
  cumulSpec0 typing Σ Δ pb t u T ->
  cumulSpec0 typing Σ Γ pb t u T.
Proof.
  intros [Ξ [hm [he hw]]] hc.
  apply (normal_ctx_move_cumul wfΣ hm).
  exact (normal_ctx_data_eq_cumul wfΣ he hw hc).
Qed.

Definition neutral_nf (n : normal_form) : bool :=
  match n with
  | nfRel _ | nfConst _ _ | nfApp _ _ _ _ _ _ _
  | nfCase _ _ _ _ _ _ _ _ _ _ _
  | nfProj _ _ _ _ _ | nfFix _ _ _ => true
  | _ => false
  end.

Definition neutral_nf_property (j : normalization_judgment) : Type :=
  match j with nj_neutral _ _ n _ _ => neutral_nf n = true | _ => unit end.

Lemma normal_derivation_neutral_nf {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : neutral_nf_property j.
Proof. induction h; cbn [neutral_nf_property neutral_nf] in *; auto. Qed.

Lemma neutral_nf_eqb phi n m :
  neutral_nf n = true -> normal_form_eqb phi n m = true ->
  neutral_nf m = true.
Proof. destruct n, m; cbn [neutral_nf normal_form_eqb]; congruence. Qed.

Lemma neutral_nf_eqb_r phi n m :
  neutral_nf m = true -> normal_form_eqb phi n m = true ->
  neutral_nf n = true.
Proof. destruct n, m; cbn [neutral_nf normal_form_eqb]; congruence. Qed.

Definition normal_sort_index_property {cf : checker_flags}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ (nfSort s) si | nj_type_whnf _ _ (nfSort s) si =>
      normal_sort_eqb Σ si (Sort.super s) = true
  | _ => unit
  end.

Lemma normal_derivation_sort_index {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_sort_index_property Σ j.
Proof.
  induction h; cbn [normal_sort_index_property] in *; try exact tt;
    try assumption.
  all: try (destruct nA; cbn in *; try exact tt;
    exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf _ _ hn) as hf;
      cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end).
Qed.

Fixpoint read_normal_instance (n : normal_form) : option Instance.t :=
  match n with
  | nfNil => Some []
  | nfCons (nfUniverse u) ns =>
      option_map (cons u) (read_normal_instance ns)
  | _ => None
  end.

Lemma read_normal_instance_encode u :
  read_normal_instance (normal_instance u) = Some u.
Proof. induction u; cbn; now rw ?IHu. Qed.

Lemma read_normal_instance_decode n u :
  read_normal_instance n = Some u -> n = normal_instance u.
Proof.
  induction n in u |- *; cbn; try discriminate.
  - intros e. inversion e. reflexivity.
  - destruct n1; cbn; try discriminate.
    destruct (read_normal_instance n2) as [us|] eqn:e; cbn; try discriminate.
    intros h. inversion h; subst. cbn. f_equal. now apply IHn2.
Qed.

Definition normal_const_origin {cf : checker_flags} (Σ : global_env_ext)
    (j : normalization_judgment) : Type :=
  match j with
  | nj_type Γ _ (nfConst c ns) _
  | nj_type_whnf Γ _ (nfConst c ns) _
  | nj_neutral Γ _ (nfConst c ns) _ _ =>
      forall u, read_normal_instance ns = Some u ->
        ∑ decl, declared_constant Σ c decl ×
          typing Σ Γ (tConst c u) decl.(cst_type)@[u]
  | _ => unit
  end.

Lemma normal_derivation_const_origin {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_const_origin Σ j.
Proof.
  induction h; cbn [normal_const_origin] in *; try exact tt;
    try assumption.
  all: try (intros u eu; destruct nA; cbn in *; try discriminate eu;
    try exact tt).
  - intros u' eu. rw read_normal_instance_encode in eu.
    inversion eu; subst u'. exists decl. split; assumption.
Qed.

Definition normal_atom (n : normal_form) : option term :=
  match n with
  | nfSort s => Some (tSort s)
  | nfRel i => Some (tRel i)
  | nfConst c ns => option_map (tConst c) (read_normal_instance ns)
  | _ => None
  end.

Lemma normal_instance_eqb_spec phi u v :
  normal_form_eqb phi (normal_instance u) (normal_instance v) = true <->
  cmp_universe_instance (eq_universe phi) u v.
Proof.
  induction u as [|u us IH] in v |- *; destruct v as [|v vs]; cbn;
    try (split; intro h; [discriminate|inversion h]).
  - split; [intro; constructor|intro; reflexivity].
  - rw andb_true_iff normal_universe_eqb_spec IH.
    split; [intros [h hs]; now constructor|intro h; inversion h; auto].
Qed.

Definition neutral_atom_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ t n _ _ => forall a, normal_atom n = Some a -> a = t
  | _ => unit
  end.

Lemma normal_derivation_neutral_atom {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : neutral_atom_property j.
Proof.
  induction h; cbn [neutral_atom_property normal_atom] in *;
    try exact tt; try (intros ? ?; discriminate).
  - intros a ea. now inversion ea.
  - rw read_normal_instance_encode. intros a ea. now inversion ea.
  - exact IHh1.
Qed.

Definition normal_atom_sound {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A A' s =>
      typing Σ Γ A (tSort s) × cumulSpec0 typing Σ Γ Conv A A' (tSort s)
  | nj_red_term Γ t t' A _ =>
      typing Σ Γ t A × cumulSpec0 typing Σ Γ Conv t t' A
  | nj_type Γ A n s | nj_type_whnf Γ A n s =>
      forall a, normal_atom n = Some a ->
        typing Σ Γ a (tSort s) × cumulSpec0 typing Σ Γ Conv A a (tSort s)
  | nj_normal Γ t n A _ _ | nj_normal_whnf Γ t n A _ _
  | nj_neutral Γ t n A _ =>
      forall a, normal_atom n = Some a ->
        typing Σ Γ a A × cumulSpec0 typing Σ Γ Conv t a A
  | _ => unit
  end.

Section AtomicSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma sort_eqb_conv {Γ s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  normal_sort_eqb Σ s s' = true ->
  cumulSpec0 typing Σ Γ Conv (tSort s) (tSort s')
    (tSort (Sort.super s')).
Proof.
  intros wfΓ ws ws' e.
  apply cumul_Sort; [exact wfΓ|exact ws|exact ws'|].
  now apply normal_sort_eqb_spec.
Qed.

Lemma conv_retype_sort_eqb {Γ pb t u s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  normal_sort_eqb Σ s s' = true ->
  cumulSpec0 typing Σ Γ pb t u (tSort s') ->
  cumulSpec0 typing Σ Γ pb t u (tSort s).
Proof.
  intros wfΓ ws ws' e h.
  eapply cumul_Cumul; [exact h|apply type_Sort; [exact wfΓ|exact ws]|].
  apply sort_eqb_conv; [exact wfΓ|exact ws'|exact ws|].
  now apply normal_sort_eqb_sym.
Qed.

Lemma typing_retype_sort_eqb {Γ t s s'} :
  wf_sort Σ s -> normal_sort_eqb Σ s s' = true ->
  typing Σ Γ t (tSort s') -> typing Σ Γ t (tSort s).
Proof.
  intros ws e h.
  pose proof (typing_wf_local h) as wfΓ.
  pose proof (typing_wf_sort wfΣ h) as ws'.
  eapply type_Cumul; [exact h|apply type_Sort; [exact wfΓ|exact ws]|].
  apply sort_eqb_conv; [exact wfΓ|exact ws'|exact ws|].
  now apply normal_sort_eqb_sym.
Qed.

Lemma normal_ctx_bridge_vass {Γ Δ na na' s s' A A'} :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,, vass na s A) ->
  wf_local Σ (Δ ,, vass na' s' A') ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  normal_sort_eqb Σ s s' = true ->
  normal_ctx_bridge Σ
    (Γ ,, vass na s A) (Δ ,, vass na' s' A').
Proof.
  intros [Ξ [hm [he hwΞ]]] hwL hwR er cA es.
  pose proof (All_local_env_tip hwL).2 as hjL.
  pose proof (All_local_env_tip hwR).2 as hjR.
  pose proof (typing_wf_sort wfΣ (ept_vass_typ hjL)) as ws.
  destruct hjR as [_ [sr [hR [eqsr hr]]]].
  cbn in eqsr. subst sr.
  pose proof (normal_ctx_data_eq_typing wfΣ he hwΞ hR) as hRΞ.
  pose proof (typing_retype_sort_eqb ws es hRΞ) as hRΞs.
  assert (hr' : isSortRel s na'.(binder_relevance)).
  { eapply leq_relevance; [|exact hr].
    apply eq_leq_sort. symmetry. now apply normal_sort_eqb_spec. }
  cbn in hjL, hR, hr, ws, hRΞs.
  assert (hjΞ : lift_typing typing Σ Ξ (j_vass_s na' A' s)).
  { split; [exact tt|].
    exists s. exact (hRΞs, (conj eq_refl hr')). }
  assert (hwΞ' : wf_local Σ (Ξ ,, vass na' s A')).
  { apply All_local_env_snoc; [exact hwΞ|].
    cbn. exact hjΞ. }
  exists (Ξ ,, vass na' s A'). split; [|split].
  - eapply normal_ctx_move_vass; [exact hm|exact hwL|exact er|exact cA|].
    exact (cumul_typing wfΣ _ _ _ _ _ cA).2.
  - apply normal_ctx_data_eq_snoc; [exact he|reflexivity|reflexivity].
  - exact hwΞ'.
Qed.

Lemma normal_conversion_retype_sort {Γ t u s s'} :
  typing Σ Γ t (tSort s) ->
  cumulSpec0 typing Σ Γ Conv t u (tSort s') ->
  cumulSpec0 typing Σ Γ Conv t u (tSort s).
Proof.
  intros ht hc.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hc).1 as ht'.
  exact (conversion_along_cumul_path Γ Conv t u
    (tSort s') (tSort s) (typing_unique_path wfΣ Γ t _ _ ht' ht) hc).
Qed.

Lemma normal_product_components_conv
    {Γ na na' sA sB A A' B B' S nB} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA sB A' B') (tSort S).
Proof.
  intros hj hprod hB e cA cB eS.
  pose proof (deep_type_has_type Σ _ _ _ _ hB) as hBty.
  pose proof (type_Prod Σ Γ na A B sA sB hj hBty) as hcanonical.
  pose proof (typing_wf_sort wfΣ hprod) as wS.
  pose proof (typing_wf_sort wfΣ hcanonical) as wCanonical.
  eapply conv_retype_sort_eqb; [exact (typing_wf_local hprod)|exact wS|
    exact wCanonical|exact eS|].
  now apply cumul_Prod.
Qed.

(** After component congruence has produced a product with the left sorts,
    alpha conversion changes the stored sorts to the right ones. *)
Lemma normal_product_annotation_alpha
    {Γ na na' sA sA' sB sB' A B S} :
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  typing Σ Γ (tProd na' sA' sB' A B) (tSort S) ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sA sA' = true ->
  normal_sort_eqb Σ sB sB' = true ->
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA' sB' A B) (tSort S).
Proof.
  intros ht hu e eA eB.
  eapply cumul_Alpha; [exact ht|exact hu|].
  constructor; [exact e|now apply normal_sort_eqb_spec|
    now apply normal_sort_eqb_spec|reflexivity|reflexivity].
Qed.

Lemma normal_product_comparison_from_components
    {Γ na na' sA sA' sB sB' A A' B B' S S' nB} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  typing Σ Γ (tProd na' sA' sB' A' B') (tSort S') ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
  normal_sort_eqb Σ sA sA' = true ->
  normal_sort_eqb Σ sB sB' = true ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  normal_sort_eqb Σ S' (Sort.sort_of_product sA' sB') = true ->
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') (tSort S).
Proof.
  intros hj hLeft hRight hB e cA cB eA eB eS eS'.
  pose proof (normal_product_components_conv hj hLeft hB e cA cB eS) as hMid.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hMid).2 as hMidTyped.
  assert (eSS' : normal_sort_eqb Σ S S' = true).
  { eapply normal_sort_eqb_trans; [exact eS|].
    eapply normal_sort_eqb_trans.
    - exact (normal_sort_eqb_product Σ _ _ _ _ eA eB).
    - now apply normal_sort_eqb_sym. }
  pose proof (typing_retype_sort_eqb (typing_wf_sort wfΣ hLeft)
    eSS' hRight) as hRightTyped.
  eapply cumul_Trans; [exact (typing_closed_context hLeft)|exact hMid|].
  exact (normal_product_annotation_alpha hMidTyped hRightTyped eq_refl eA eB).
Qed.

Lemma normal_product_comparison_step
    {Γ Δ na na' sA sA' sB sB' A A' B B' S S' nA nA' nB nB'} :
  normal_ctx_bridge Σ Γ Δ ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  typing Σ Δ (tProd na' sA' sB' A' B') (tSort S') ->
  deep_type Σ Γ A nA sA ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  deep_type Σ Δ A' nA' sA' ->
  deep_type Σ (Δ ,, vass na' sA' A') B' nB' sB' ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  normal_sort_eqb Σ S' (Sort.sort_of_product sA' sB') = true ->
  normal_form_eqb Σ (nfProd na.(binder_relevance) sA sB nA nB)
    (nfProd na'.(binder_relevance) sA' sB' nA' nB') = true ->
  (forall Δ0 X n s, normal_ctx_bridge Σ Γ Δ0 ->
    deep_type Σ Δ0 X n s -> normal_form_eqb Σ nA n = true ->
    cumulSpec0 typing Σ Γ Conv A X (tSort sA)) ->
  (forall Δ0 X n s,
    normal_ctx_bridge Σ (Γ ,, vass na sA A) Δ0 ->
    deep_type Σ Δ0 X n s -> normal_form_eqb Σ nB n = true ->
    cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B X (tSort sB)) ->
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') (tSort S).
Proof.
  intros hm hj hLeft hRight hA hB hA' hB' eS eS' e hDom hCod.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eB].
  apply andb_true_iff in e0 as [e1 eA].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  pose proof (hDom Δ A' nA' sA' hm hA' eA) as cA.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB)) as hwL.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB')) as hwR.
  pose proof (normal_ctx_bridge_vass hm hwL hwR eRel cA eSA) as hm'.
  pose proof (hCod _ B' nB' sB' hm' hB' eB) as cB.
  pose proof (normal_ctx_bridge_typing wfΣ hm hRight) as hRightΓ.
  exact (normal_product_comparison_from_components hj hLeft hRightΓ hB
    eRel cA cB eSA eSB eS eS').
Qed.

Lemma normal_derivation_atom_sound j (h : normal_derivation Σ j) :
  normal_atom_sound Σ j.
Proof.
  induction h; cbn [normal_atom_sound normal_atom] in *;
    try exact tt; try (intros ? ?; discriminate).
  all: try (split; assumption).
  all: try (intros atom eAtom; inversion eAtom; subst;
    split; [assumption|now apply cumul_Refl]).
  all: try assumption.
  - intros a ea. destruct (IHh2 a ea) as [ha hc]. split; [exact ha|].
    eapply cumul_Trans; [exact (typing_closed_context IHh1.1)|exact IHh1.2|exact hc].
  - intros a ea. destruct (IHh2 a ea) as [ha hc].
    pose proof (typing_wf_sort wfΣ t) as ws.
    pose proof (typing_wf_sort wfΣ ha) as ws'.
    split.
    + exact (typing_retype_sort_eqb ws e ha).
    + exact (conv_retype_sort_eqb (typing_wf_local t) ws ws' e hc).
  - intros a ea. destruct (IHh3 a ea) as [ha hc]. split.
    + eapply type_Cumul; [exact ha|exact IHh1.1|].
      now apply cumul_Sym.
    + eapply cumul_Cumul; [|exact IHh1.1|now apply cumul_Sym].
      eapply cumul_Trans; [exact (typing_closed_context IHh2.1)|exact IHh2.2|exact hc].
  - intros a ea.
    pose proof (normal_derivation_neutral_atom Σ _ h2 a ea) as ->.
    split; [exact t0|now apply cumul_Refl].
  - intros a ea. inversion ea; subst.
    assert (hr : typing Σ Γ (tRel i) (lift0 (S i) decl.(decl_type))).
    { apply type_Rel; [exact (typing_wf_local t)|exact e]. }
    split; [exact hr|now apply cumul_Refl].
  - rw read_normal_instance_encode. intros a ea. inversion ea; subst.
    split; [exact t|now apply cumul_Refl].
  - intros a ea. destruct (IHh1 a ea) as [ha hc]. split.
    + eapply type_Cumul; [exact ha|exact t0|exact IHh2.2].
    + eapply cumul_Cumul; [exact hc|exact t0|exact IHh2.2].
Qed.

Lemma deep_type_atom_sound Γ A n s a :
  deep_type Σ Γ A n s -> normal_atom n = Some a ->
  typing Σ Γ a (tSort s) × cumulSpec0 typing Σ Γ Conv A a (tSort s).
Proof. intros h. exact (normal_derivation_atom_sound _ h a). Qed.

Lemma deep_normal_atom_sound Γ t n A nA s a :
  deep_normal Σ Γ t n A nA s -> normal_atom n = Some a ->
  typing Σ Γ a A × cumulSpec0 typing Σ Γ Conv t a A.
Proof. intros h. exact (normal_derivation_atom_sound _ h a). Qed.

Lemma cumulSpec_sort_eq_at_type Γ t T (ht : typing Σ Γ t T) :
  forall s s', t = tSort s -> wf_sort Σ s' -> eq_sort Σ s s' ->
    cumulSpec0 typing Σ Γ Conv t (tSort s') T.
Proof.
  induction ht; intros sAtom sAtom' eAtom wAtom eqAtom;
    try discriminate eAtom.
  - inversion eAtom; subst sAtom.
    eapply cumul_Cumul with (A := tSort (Sort.super sAtom'))
      (s := Sort.super (Sort.super s)).
    + now apply cumul_Sort.
    + apply type_Sort; [assumption|now apply wf_sort_super].
    + apply cumul_Sort; [assumption|now apply wf_sort_super|now apply wf_sort_super|].
      apply compare_sort_super'. now symmetry.
  - eapply cumul_Cumul; [exact (IHht1 wfΣ _ _ eAtom wAtom eqAtom)|exact ht2|exact c].
Qed.

Lemma normal_atoms_eqb_sound Γ nA nB a b T :
  typing Σ Γ a T -> typing Σ Γ b T ->
  normal_atom nA = Some a -> normal_atom nB = Some b ->
  normal_form_eqb Σ nA nB = true ->
  cumulSpec0 typing Σ Γ Conv a b T.
Proof.
  intros ha hb ea eb he.
  destruct nA, nB; cbn [normal_atom] in ea, eb; try discriminate;
    inversion ea; inversion eb; subst; cbn [normal_form_eqb] in he;
    try discriminate.
  - apply Nat.eqb_eq in he. subst. now apply cumul_Refl.
  - apply normal_sort_eqb_spec in he.
    eapply cumulSpec_sort_eq_at_type; [exact ha|reflexivity| |exact he].
    exact (ept_Sort_wf hb).
  - apply andb_true_iff in he as [hname hinst].
    apply eqb_eq in hname. subst name0.
    destruct (read_normal_instance nA) as [u|] eqn:eu;
      cbn in ea; try discriminate.
    destruct (read_normal_instance nB) as [v|] eqn:ev;
      cbn in eb; try discriminate.
    inversion ea; inversion eb; subst a b.
    pose proof (read_normal_instance_decode nA u eu) as ->.
    pose proof (read_normal_instance_decode nB v ev) as ->.
    apply normal_instance_eqb_spec in hinst.
    eapply cumul_Alpha; [exact ha|exact hb|].
    constructor. exact hinst.
Qed.

Lemma deep_type_atomic_comparison_sound Γ A B nA nB s a b :
  deep_type Σ Γ A nA s -> deep_type Σ Γ B nB s ->
  normal_atom nA = Some a -> normal_atom nB = Some b ->
  normal_form_eqb Σ nA nB = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hA hB ea eb he.
  destruct (deep_type_atom_sound _ _ _ _ _ hA ea) as [ha ca].
  destruct (deep_type_atom_sound _ _ _ _ _ hB eb) as [hb cb].
  pose proof (normal_atoms_eqb_sound Γ nA nB a b (tSort s)
    ha hb ea eb he) as cab.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact cab|].
  now apply cumul_Sym.
Qed.

Lemma deep_type_sort_comparison_sound Γ A B a b S S' :
  deep_type Σ Γ A (nfSort a) S ->
  deep_type Σ Γ B (nfSort b) S' ->
  normal_sort_eqb Σ a b = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB eAB.
  pose proof (normal_derivation_sort_index Σ _ hA) as eA.
  pose proof (normal_derivation_sort_index Σ _ hB) as eB.
  cbn [normal_sort_index_property] in eA, eB.
  assert (eSuper : normal_sort_eqb Σ (Sort.super a) (Sort.super b) = true).
  { apply normal_sort_eqb_spec, compare_sort_super'.
    now apply normal_sort_eqb_spec. }
  assert (eSS' : normal_sort_eqb Σ S S' = true).
  { eapply normal_sort_eqb_trans; [exact eA|].
    eapply normal_sort_eqb_trans; [exact eSuper|].
    now apply normal_sort_eqb_sym. }
  destruct (deep_type_atom_sound _ _ _ _ _ hA eq_refl) as [ha ca].
  destruct (deep_type_atom_sound _ _ _ _ _ hB eq_refl) as [hb cb].
  pose proof (typing_wf_sort wfΣ ha) as wS.
  pose proof (typing_wf_sort wfΣ hb) as wS'.
  pose proof (typing_retype_sort_eqb wS eSS' hb) as hb'.
  pose proof (normal_atoms_eqb_sound Γ (nfSort a) (nfSort b)
    (tSort a) (tSort b) (tSort S) ha hb' eq_refl eq_refl eAB) as cab.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact cab|].
  apply cumul_Sym.
  exact (conv_retype_sort_eqb (typing_wf_local hb) wS wS' eSS' cb).
Qed.

Lemma deep_type_rel_comparison_sound Γ A B i j S S' :
  deep_type Σ Γ A (nfRel i) S ->
  deep_type Σ Γ B (nfRel j) S' ->
  normal_form_eqb Σ (nfRel i) (nfRel j) = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB e. cbn [normal_form_eqb] in e.
  apply Nat.eqb_eq in e. subst j.
  destruct (deep_type_atom_sound _ _ _ _ _ hA eq_refl) as [ha ca].
  destruct (deep_type_atom_sound _ _ _ _ _ hB eq_refl) as [_ cb].
  assert (cBsym : cumulSpec0 typing Σ Γ Conv (tRel i) B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort ha cBsym) as cbr.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|exact cbr].
Qed.

Lemma deep_type_const_comparison_sound Γ A B c u v S S' :
  deep_type Σ Γ A (nfConst c (normal_instance u)) S ->
  deep_type Σ Γ B (nfConst c (normal_instance v)) S' ->
  normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB e.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [_ eInst].
  apply normal_instance_eqb_spec in eInst.
  destruct (normal_derivation_const_origin Σ _ hA u
    (read_normal_instance_encode u)) as [declA [dA hCanonA]].
  destruct (normal_derivation_const_origin Σ _ hB v
    (read_normal_instance_encode v)) as [declB [dB hCanonB]].
  assert (heq : declA = declB).
  { unshelve eapply declared_constant_to_gen in dA; tea.
    unshelve eapply declared_constant_to_gen in dB; tea.
    eapply declared_constant_inj; eassumption. }
  subst declB.
  pose proof (ept_Const_consistent hCanonA) as [declA' [dA' cu]].
  pose proof (ept_Const_consistent hCanonB) as [declB' [dB' cv]].
  assert (ea : declA' = declA).
  { unshelve eapply declared_constant_to_gen in dA'; tea.
    unshelve eapply declared_constant_to_gen in dA; tea.
    eapply declared_constant_inj; eassumption. }
  assert (eb : declB' = declA).
  { unshelve eapply declared_constant_to_gen in dB'; tea.
    unshelve eapply declared_constant_to_gen in dA; tea.
    eapply declared_constant_inj; eassumption. }
  subst declA' declB'.
  assert (eAtomA : normal_atom (nfConst c (normal_instance u)) =
    Some (tConst c u)) by (cbn [normal_atom]; now rw read_normal_instance_encode).
  assert (eAtomB : normal_atom (nfConst c (normal_instance v)) =
    Some (tConst c v)) by (cbn [normal_atom]; now rw read_normal_instance_encode).
  destruct (deep_type_atom_sound _ _ _ _ _ hA eAtomA) as [ha ca].
  destruct (deep_type_atom_sound _ _ _ _ _ hB eAtomB) as [_ cb].
  assert (hConst : cumulSpec0 typing Σ Γ Conv (tConst c u) (tConst c v)
    declA.(cst_type)@[u]).
  { eapply cumul_Const; [exact (typing_wf_local ha)|exact dA|
      exact cu|exact cv|exact eInst]. }
  pose proof (conversion_along_cumul_path Γ Conv (tConst c u) (tConst c v)
    _ (tSort S) (typing_unique_path wfΣ Γ (tConst c u) _ _ hCanonA ha)
    hConst) as hConstS.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hConstS).2 as hvS.
  assert (cBsym : cumulSpec0 typing Σ Γ Conv (tConst c v) B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort hvS cBsym) as cbr.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact hConstS|exact cbr].
Qed.

Lemma deep_normal_atomic_comparison_sound Γ t u n m A nA mA s s' a b :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A mA s' ->
  normal_atom n = Some a -> normal_atom m = Some b ->
  normal_form_eqb Σ n m = true ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu ea eb he.
  destruct (deep_normal_atom_sound _ _ _ _ _ _ _ ht ea) as [ha ca].
  destruct (deep_normal_atom_sound _ _ _ _ _ _ _ hu eb) as [hb cb].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)| |now apply cumul_Sym].
  exact (normal_atoms_eqb_sound Γ n m a b A ha hb ea eb he).
Qed.

Lemma deep_red_type_comparison_sound Γ A A' B B' s :
  normal_derivation Σ (nj_red_type Γ A A' s) ->
  normal_derivation Σ (nj_red_type Γ B B' s) ->
  cumulSpec0 typing Σ Γ Conv A' B' (tSort s) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hA hB hc.
  destruct (normal_derivation_atom_sound _ hA) as [tA cA].
  destruct (normal_derivation_atom_sound _ hB) as [_ cB].
  eapply cumul_Trans; [exact (typing_closed_context tA)|exact cA|].
  eapply cumul_Trans; [exact (typing_closed_context tA)|exact hc|].
  now apply cumul_Sym.
Qed.

End AtomicSoundness.

Definition normalization_proof_sound {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_normal Γ t n A _ _ => forall p, n = nfProof p ->
      typing Σ Γ t A × is_irrelevant typing Σ Γ A
  | nj_normal_whnf _ _ n _ _ _ | nj_neutral _ _ n _ _ =>
      forall p, n = nfProof p -> False
  | _ => unit
  end.

Lemma normal_derivation_proof_sound {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_proof_sound Σ j.
Proof.
  induction h; cbn [normalization_proof_sound] in *; try exact tt;
    try (intros proofNF eProof; discriminate eProof); try assumption.
  - intros proofNF eProof. exfalso. exact (IHh3 proofNF eProof).
  - intros p ep. split; [exact t0|].
    exists sProp. split; [exact (deep_type_has_type Σ Γ A nA sProp h)|reflexivity].
Qed.

Lemma deep_normal_proof_comparison_sound {cf : checker_flags} Σ Γ t u A nA mA p q s s' :
  deep_normal Σ Γ t (nfProof p) A nA s ->
  deep_normal Σ Γ u (nfProof q) A mA s' ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu.
  destruct (normal_derivation_proof_sound Σ _ ht _ eq_refl) as [ht' hi].
  destruct (normal_derivation_proof_sound Σ _ hu _ eq_refl) as [hu' _].
  now apply cumul_PI.
Qed.

Lemma normal_instance_eqb_shape phi u n :
  normal_form_eqb phi (normal_instance u) n = true ->
  ∑ v, n = normal_instance v.
Proof.
  induction u as [|x xs IH] in n |- *; destruct n;
    cbn [normal_instance normal_form_eqb]; try discriminate.
  - intro h. exists []. reflexivity.
  - destruct n1; cbn [normal_form_eqb]; try discriminate.
    intro he. apply andb_true_iff in he as [_ he].
    destruct (IH n2 he) as [vs ->]. exists (universe :: vs). reflexivity.
Qed.

Lemma normal_atom_eqb_shape phi n m a :
  normal_atom n = Some a -> normal_form_eqb phi n m = true ->
  ∑ b, normal_atom m = Some b.
Proof.
  destruct n, m; cbn [normal_atom normal_form_eqb];
    intros ha he; try discriminate.
  all: try (eexists; reflexivity).
  apply andb_true_iff in he as [_ he].
  destruct (read_normal_instance n) as [u|] eqn:eu;
    cbn in ha; try discriminate.
  pose proof (read_normal_instance_decode n u eu) as ->.
  destruct (normal_instance_eqb_shape phi u m he) as [v ->].
  exists (tConst name0 v). cbn [normal_atom]. now rw read_normal_instance_encode.
Qed.

Theorem deep_type_comparison_sound_atomic
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ A B n m S S' :
  deep_type Σ Γ A n S ->
  deep_type Σ Γ B m S' ->
  normal_form_eqb Σ n m = true ->
  (∑ a, normal_atom n = Some a) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB e [a ha].
  destruct (normal_atom_eqb_shape Σ n m a ha e) as [b hb].
  destruct n, m; cbn [normal_atom] in ha, hb; try discriminate;
    cbn [normal_form_eqb] in e; try discriminate.
  - exact (deep_type_rel_comparison_sound wfΣ _ _ _ _ _ _ _ hA hB e).
  - exact (deep_type_sort_comparison_sound wfΣ _ _ _ _ _ _ _ hA hB e).
  - destruct (read_normal_instance n) as [u|] eqn:eu;
      cbn in ha; try discriminate.
    destruct (read_normal_instance m) as [v|] eqn:ev;
      cbn in hb; try discriminate.
    apply read_normal_instance_decode in eu, ev. subst n m.
    apply andb_true_iff in e as [ec ei].
    apply eqb_eq in ec. subst name0.
    eapply (deep_type_const_comparison_sound wfΣ); [exact hA|exact hB|].
    cbn [normal_form_eqb]. now rw eqb_refl.
Qed.

Theorem deep_normal_comparison_sound_atomic_or_proof
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A n m nA mA s s' :
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true ->
  ((∑ a, normal_atom n = Some a) + (∑ p, n = nfProof p)) ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu he [[a ha]|[p hp]].
  - destruct (normal_atom_eqb_shape Σ n m a ha he) as [b hb].
    exact (deep_normal_atomic_comparison_sound wfΣ Γ t u n m A nA mA
      s s' a b ht hu ha hb he).
  - subst n. destruct m; cbn [normal_form_eqb] in he; try discriminate.
    exact (deep_normal_proof_comparison_sound Σ Γ t u A nA mA p m s s' ht hu).
Qed.

(** A deep type derivation exposes a typed weak-head representative and the
    conversion from its source.  This certificate is used when the comparison
    must inspect constructor shape. *)
Definition type_whnf_certificate {cf : checker_flags} Σ Γ A s : Type :=
  ∑ B, whred Σ Γ A B × whnf Σ Γ B ×
    typing Σ Γ B (tSort s) ×
    cumulSpec0 typing Σ Γ Conv A B (tSort s).

Definition normalization_type_head {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A B s =>
      whred Σ Γ A B × whnf Σ Γ B ×
      cumulSpec0 typing Σ Γ Conv A B (tSort s)
  | nj_type Γ A _ s => type_whnf_certificate Σ Γ A s
  | _ => unit
  end.

Lemma normal_derivation_type_head {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_type_head Σ j.
Proof.
  induction h; cbn [normalization_type_head] in *; try exact tt.
  - exact (h1, (h2, c)).
  - destruct IHh1 as [hr [hw hc]]. exists A'.
    exact (hr, (hw, (normal_derivation_type_sorting Σ _ h2, hc))).
Qed.

Lemma deep_type_whnf_certificate {cf : checker_flags} Σ Γ A n s :
  deep_type Σ Γ A n s -> type_whnf_certificate Σ Γ A s.
Proof. exact (normal_derivation_type_head Σ (nj_type Γ A n s)). Qed.

Lemma deep_type_whnf_product_inv {cf : checker_flags}
    {Σ : global_env_ext} Γ T r sa sb nA nB S :
  deep_type_whnf Σ Γ T (nfProd r sa sb nA nB) S ->
  ∑ na A B,
    T = tProd na sa sb A B ×
    na.(binder_relevance) = r ×
    typing Σ Γ (tProd na sa sb A B) (tSort S) ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    deep_type Σ Γ A nA sa ×
    deep_type Σ (Γ ,, vass na sa A) B nB sb.
Proof.
  intro h. unfold deep_type_whnf in h.
  depelim h; try discriminate.
  - injection H as hr hsa hsb hnA hnB.
    subst sa sb nA nB.
    exists na, A, B. repeat split; try reflexivity; try eassumption; congruence.
  - exfalso.
    pose proof (normal_derivation_neutral_nf Σ _ h2) as hn.
    cbn [neutral_nf_property neutral_nf] in hn. discriminate hn.
Qed.

Lemma deep_type_whnf_sort_inv {cf : checker_flags}
    {Σ : global_env_ext} Γ T s S :
  deep_type_whnf Σ Γ T (nfSort s) S ->
  T = tSort s × typing Σ Γ (tSort s) (tSort S) ×
    normal_sort_eqb Σ S (Sort.super s) = true.
Proof.
  intro h. unfold deep_type_whnf in h.
  depelim h; try discriminate.
  - injection H as <-. repeat split; try reflexivity; assumption.
  - exfalso.
    pose proof (normal_derivation_neutral_nf Σ _ h2) as hn.
    cbn [neutral_nf_property neutral_nf] in hn. discriminate hn.
Qed.

Lemma deep_type_sort_whnf_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ B s s' S S'} :
  typing Σ Γ (tSort s) (tSort S) ->
  deep_type_whnf Σ Δ B (nfSort s') S' ->
  normal_form_eqb Σ (nfSort s) (nfSort s') = true ->
  cumulSpec0 typing Σ Γ Conv (tSort s) B (tSort S).
Proof.
  intros hLeft hRight e.
  destruct (deep_type_whnf_sort_inv Δ B s' S' hRight)
    as [-> [hRight' _]].
  cbn [normal_form_eqb] in e.
  eapply (cumulSpec_sort_eq_at_type wfΣ); [exact hLeft|reflexivity| |].
  - exact (ept_Sort_wf hRight').
  - now apply normal_sort_eqb_spec.
Qed.

Lemma deep_type_product_whnf_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ na sA sB A B S nA nB T r sa sb mA mB S'} :
  normal_ctx_bridge Σ Γ Δ ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  deep_type Σ Γ A nA sA ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  deep_type_whnf Σ Δ T (nfProd r sa sb mA mB) S' ->
  normal_form_eqb Σ (nfProd na.(binder_relevance) sA sB nA nB)
    (nfProd r sa sb mA mB) = true ->
  (forall Δ0 X n s, normal_ctx_bridge Σ Γ Δ0 ->
    deep_type Σ Δ0 X n s -> normal_form_eqb Σ nA n = true ->
    cumulSpec0 typing Σ Γ Conv A X (tSort sA)) ->
  (forall Δ0 X n s,
    normal_ctx_bridge Σ (Γ ,, vass na sA A) Δ0 ->
    deep_type Σ Δ0 X n s -> normal_form_eqb Σ nB n = true ->
    cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B X (tSort sB)) ->
  cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B) T (tSort S).
Proof.
  intros hm hj hLeft hA hB eS hRight e hDom hCod.
  destruct (deep_type_whnf_product_inv Δ T r sa sb mA mB S' hRight)
    as [na' [A' [B' [-> [er [hRight' [eS' [hA' hB']]]]]]]].
  eapply (normal_product_comparison_step wfΣ hm hj hLeft hRight'
    hA hB hA' hB' eS eS'); [|exact hDom|exact hCod].
  now rw er.
Qed.

Lemma deep_type_reduction_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ A A' B n m S S'} :
  normal_ctx_bridge Σ Γ Δ ->
  normal_derivation Σ (nj_red_type Γ A A' S) ->
  deep_type_whnf Σ Γ A' n S ->
  deep_type Σ Δ B m S' ->
  normal_form_eqb Σ n m = true ->
  (forall Δ0 X p R, normal_ctx_bridge Σ Γ Δ0 ->
    deep_type_whnf Σ Δ0 X p R -> normal_form_eqb Σ n p = true ->
    cumulSpec0 typing Σ Γ Conv A' X (tSort S)) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hRed hA' hB e hWhnf.
  unfold deep_type in hB. depelim hB.
  pose proof (hWhnf Δ A'0 m S' hm hB2 e) as cA'B'.
  destruct (normal_derivation_atom_sound wfΣ _ hRed) as [hAT cAA'].
  destruct (normal_derivation_atom_sound wfΣ _ hB1) as [_ cBB'].
  pose proof (normal_ctx_bridge_cumul wfΣ hm cBB') as cBB'Γ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cA'B').2 as hB'Γ.
  assert (cB'B : cumulSpec0 typing Σ Γ Conv A'0 B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort wfΣ hB'Γ cB'B) as cB'Br.
  eapply cumul_Trans; [exact (typing_closed_context hAT)|exact cAA'|].
  eapply cumul_Trans; [exact (typing_closed_context hAT)|exact cA'B'|exact cB'Br].
Qed.
