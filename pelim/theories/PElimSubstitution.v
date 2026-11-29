(* Distributed under the terms of the MIT license. *)
(** Substituting for one declaration in a PElim local context. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties PElimLiftSubst
  PElimClosed PElimTelescopeSubstitution PElimWeakening PElimAnnotatedSpine.
From MetaRocq.PElim Require Import PElimEliminators PElimEmptySignatureLemmas.
Import PElimEnvTyping.

Lemma nth_error_subst_context values k Γ i binder :
  nth_error Γ i = Some binder ->
  nth_error (subst_context values k Γ) i = Some (subst_decl values (#|Γ| - S i + k) binder).
Proof.
  intro found. rw subst_context_alt nth_error_mapi found.
  now replace (Nat.pred #|Γ| - i) with (#|Γ| - S i) by lia.
Qed.

Lemma subst_single_rel_before value cut i : i < cut ->
  subst [value] cut (tRel i) = tRel i.
Proof.
  intros before. cbn [subst]. now rw (proj2 (Nat.leb_gt _ _) before).
Qed.

Lemma subst_single_rel_at value cut :
  subst [value] cut (tRel cut) = lift0 cut value.
Proof.
  cbn [subst]. now rw Nat.leb_refl Nat.sub_diag.
Qed.

Lemma subst_single_rel_after value cut i : cut < S i ->
  subst [value] cut (tRel (S i)) = tRel i.
Proof.
  intros after. cbn [subst].
  rw (proj2 (Nat.leb_le cut (S i)) ltac:(lia)).
  assert (outside : nth_error [value] (S i - cut) = None)
    by (apply nth_error_None; change (1 <= S i - cut); lia).
  rw outside. cbn. f_equal. lia.
Qed.

Lemma subst_single_lift_before value cut i T : i < cut ->
  subst [value] cut (lift0 (S i) T) = lift0 (S i) (subst [value] (cut - S i) T).
Proof.
  intros before. rw (commut_lift_subst_rec _ _ _ _ 0 ltac:(lia)).
  now replace (cut - S i + S i) with cut by lia.
Qed.

Lemma subst_single_lift_after value cut i T : cut <= i ->
  subst [value] cut (lift0 (S i) T) = lift0 i T.
Proof.
  intros past.
  pose proof (simpl_lift T i 0 1 cut ltac:(lia) ltac:(lia)) as together.
  change (lift 1 cut (lift0 i T) = lift0 (S i) T) in together.
  rw -together. exact (subst_lift_cancel [value] cut (lift0 i T)).
Qed.

(** A retained declaration has the same instantiated type and let body after
    the cut is removed. *)
Lemma singleton_subst_lookup base prefix binder value i d :
  nth_error (prefix ++ binder :: base) i = Some d ->
  i <> #|prefix| ->
  ∑ j d', nth_error (subst_context [value] 0 prefix ++ base) j = Some d' /\
    subst [value] #|prefix| (tRel i) = tRel j /\
    map_decl (lift0 (S j)) d' =
      map_decl (subst [value] #|prefix|) (map_decl (lift0 (S i)) d).
Proof.
  intros found outside.
  destruct (lt_dec i #|prefix|) as [before|after].
  - assert (in_prefix : nth_error prefix i = Some d) by now rw nth_error_app_lt in found.
    exists i, (subst_decl [value] (#|prefix| - S i + 0) d). repeat split.
    + assert (bound : i < #|subst_context [value] 0 prefix|) by now rw subst_context_length.
      rw (nth_error_app_lt _ _ _ bound). now apply nth_error_subst_context.
    + now apply subst_single_rel_before.
    + destruct d as [na [body|] A sd]; unfold subst_decl, map_decl; cbn.
      all: now rw Nat.add_0_r !subst_single_lift_before.
  - assert (strict : #|prefix| < i) by lia. destruct i as [|i]; [lia|].
    exists i, d. repeat split.
    + assert (source_tail : nth_error base (i - #|prefix|) = Some d).
      { rw (nth_error_app_ge prefix (binder :: base) (S i) ltac:(lia)) in found.
        replace (S i - #|prefix|) with (S (i - #|prefix|)) in found by lia.
        exact found. }
      assert (bound : #|subst_context [value] 0 prefix| <= i) by (rw subst_context_length; lia).
      now rw (nth_error_app_ge _ _ _ bound) subst_context_length.
    + now apply subst_single_rel_after.
    + destruct d as [na [body|] A sd]; unfold map_decl; cbn.
      all: now rw !(subst_single_lift_after value #|prefix| (S i) _ ltac:(lia)).
Qed.

Local Lemma subst_subst_telescope outer k inner tel :
  subst_telescope outer k (subst_telescope inner 0 tel) =
  subst_telescope (map (subst outer k) inner) 0 (subst_telescope outer (#|inner| + k) tel).
Proof.
  unfold subst_telescope, mapi. rw !mapi_rec_compose.
  apply mapi_rec_ext. intros depth [na [value|] A sd] _; unfold subst_decl, map_decl; cbn.
  all: rw !Nat.add_0_r !distr_subst_rec; now rw !Nat.add_assoc.
Qed.

Lemma ctx_inst_subst_transport P Q Γ Γ' args tel values k :
  (forall t T, P Γ t T -> Q Γ' (subst values k t) (subst values k T)) ->
  ctx_inst P Γ args tel ->
  ctx_inst Q Γ' (map (subst values k) args) (subst_telescope values k tel).
Proof.
  intros transport walk. induction walk.
  - constructor.
  - cbn [map]. rw subst_telescope_cons. cbn [subst_decl map_decl vass].
    constructor; [now apply transport|].
    rw subst_subst_telescope in IHwalk. exact IHwalk.
  - rw subst_telescope_cons. cbn [subst_decl map_decl vdef].
    constructor. rw subst_subst_telescope in IHwalk. exact IHwalk.
Qed.

Lemma cumul_ctx_inst_subst_transport P Q Γ Γ' args args' tel values k :
  (forall t u T, P Γ t u T -> Q Γ' (subst values k t) (subst values k u) (subst values k T)) ->
  conv_ctx_inst P Γ args args' tel ->
  conv_ctx_inst Q Γ' (map (subst values k) args) (map (subst values k) args')
    (subst_telescope values k tel).
Proof.
  intros transport walk. induction walk.
  - constructor.
  - cbn [map]. rw subst_telescope_cons. cbn [subst_decl map_decl vass].
    constructor; [now apply transport|].
    rw subst_subst_telescope in IHwalk. exact IHwalk.
  - rw subst_telescope_cons. cbn [subst_decl map_decl vdef].
    constructor. rw subst_subst_telescope in IHwalk. exact IHwalk.
Qed.

Lemma subst_closed_telescope values k tel :
  closedn_ctx 0 (List.rev tel) -> subst_telescope values k tel = tel.
Proof.
  intros closed. apply rev_inj. rw rev_subst_telescope.
  apply subst_context_closed. apply (closedn_ctx_upwards 0); [exact closed|lia].
Qed.

Section Substitution.
Context {cf : checker_flags}
  (scheme : PElimEliminators.induction_hypothesis_scheme)
  (Σ : global_env_ext).

Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

Context (weaken : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).

(** The argument replaces an assumption or is the stored value of a let. *)
Definition typing_subst_pred (Γ : context) (t T : term) : Type :=
  forall base prefix binder value,
    Γ = prefix ++ binder :: base ->
    typed base value binder.(decl_type) ->
    (forall body, binder.(decl_body) = Some body -> value = body) ->
    local (subst_context [value] 0 prefix ++ base) ->
    typed (subst_context [value] 0 prefix ++ base)
      (subst [value] #|prefix| t) (subst [value] #|prefix| T).

Definition comparison_subst_pred (Γ : context) t u T : Type :=
  forall base prefix binder value,
    Γ = prefix ++ binder :: base ->
    typed base value binder.(decl_type) ->
    (forall body, binder.(decl_body) = Some body -> value = body) ->
    local (subst_context [value] 0 prefix ++ base) ->
    compared (subst_context [value] 0 prefix ++ base)
      (subst [value] #|prefix| t) (subst [value] #|prefix| u) (subst [value] #|prefix| T).

Lemma subst_typing_binder base prefix binder value j :
  typed base value binder.(decl_type) ->
  (forall body, binder.(decl_body) = Some body -> value = body) ->
  local (subst_context [value] 0 prefix ++ base) ->
  lift_typing0 (typing_subst_pred (prefix ++ binder :: base)) j ->
  lift_typing0 (typed (subst_context [value] 0 prefix ++ base))
    (judgment_map (subst [value] #|prefix|) j).
Proof.
  intros checked local_value formed judgments.
  eapply lift_typing_f_impl; [exact judgments| |reflexivity].
  intros t T moved. exact (moved base prefix binder value eq_refl checked local_value formed).
Qed.

Lemma typing_subst_under_binder base prefix binder value d t T :
  typed base value binder.(decl_type) ->
  (forall body, binder.(decl_body) = Some body -> value = body) ->
  local (subst_context [value] 0 prefix ++ base) ->
  lift_typing0 (typing_subst_pred (prefix ++ binder :: base))
    (j_decl_s d (Some d.(decl_sort))) ->
  typing_subst_pred (d :: prefix ++ binder :: base) t T ->
  typed (subst_decl [value] #|prefix| d :: subst_context [value] 0 prefix ++ base)
    (subst [value] (S #|prefix|) t) (subst [value] (S #|prefix|) T).
Proof.
  intros checked local_value formed judgments transport.
  pose proof (subst_typing_binder _ _ _ _ _ checked local_value formed judgments) as typed_binder.
  specialize (transport base (d :: prefix) binder value eq_refl checked local_value).
  rw subst_context_snoc Nat.add_0_r in transport.
  apply transport, All_local_env_snoc; [exact formed|].
  destruct d as [na [body|] A s]; exact typed_binder.
Qed.

Lemma typing_subst_Rel Γ i d :
  nth_error Γ i = Some d ->
  typing_subst_pred Γ (tRel i) (lift0 (S i) d.(decl_type)).
Proof.
  intros found base prefix binder value -> typed_value local_value formed.
  destruct (Nat.eq_dec i #|prefix|) as [->|outside].
  - rw nth_error_app_ge // Nat.sub_diag in found. cbn in found. injection found as <-.
    rw subst_single_rel_at subst_single_lift_after //.
    pose proof (typing_lift_prefix scheme Σ weaken base (subst_context [value] 0 prefix)
      _ _ formed typed_value) as moved.
    now rw subst_context_length in moved.
  - destruct (singleton_subst_lookup base prefix binder value i d found outside)
      as [j [moved [lookup [term_at lifted]]]].
    rw term_at. pose proof (f_equal (@decl_type sort term) lifted) as type_at.
    change (lift0 (S j) moved.(decl_type) =
      subst [value] #|prefix| (lift0 (S i) d.(decl_type))) in type_at.
    rw -type_at. eapply type_Rel; eassumption.
Qed.

Lemma comparison_subst_rel Γ i d body :
  nth_error Γ i = Some d -> d.(decl_body) = Some body ->
  comparison_subst_pred Γ (tRel i) (lift0 (S i) body) (lift0 (S i) d.(decl_type)).
Proof.
  intros found body_at base prefix binder value -> typed_value local_value formed.
  destruct (Nat.eq_dec i #|prefix|) as [->|outside].
  - rw nth_error_app_ge // Nat.sub_diag in found. cbn in found. injection found as <-.
    rw subst_single_rel_at !subst_single_lift_after // -(local_value body body_at).
    apply conv_Refl.
    pose proof (typing_lift_prefix scheme Σ weaken base (subst_context [value] 0 prefix)
      _ _ formed typed_value) as moved.
    now rw subst_context_length in moved.
  - destruct (singleton_subst_lookup base prefix binder value i d found outside)
      as [j [moved [lookup [term_at lifted]]]].
    rw term_at. pose proof (f_equal (@decl_type sort term) lifted) as type_at.
    change (lift0 (S j) moved.(decl_type) =
      subst [value] #|prefix| (lift0 (S i) d.(decl_type))) in type_at.
    pose proof (f_equal (@decl_body sort term) lifted) as moved_body_at.
    change (option_map (lift0 (S j)) moved.(decl_body) =
      option_map (subst [value] #|prefix|) (option_map (lift0 (S i)) d.(decl_body))) in moved_body_at.
    rw body_at in moved_body_at. destruct moved.(decl_body) as [moved_body|] eqn:stored; [|discriminate].
    cbn in moved_body_at. injection moved_body_at as same_body.
    rw -type_at -same_body. eapply conv_rel; eassumption.
Qed.

Lemma type_Prod_subst Γ na A B sA sB :
  lift_typing0 (typing_subst_pred Γ) (j_vass_s na A sA) ->
  typing_subst_pred (Γ ,, vass na sA A) B (tSort sB) ->
  typing_subst_pred Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros binder codomain base prefix cut replacement -> checked local_value formed. cbn [subst].
  eapply type_Prod.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (typing_subst_under_binder base prefix cut replacement (vass na sA A) _ _ checked local_value formed binder codomain).
Qed.

Lemma type_Lambda_subst Γ na A B body sA sB :
  lift_typing0 (typing_subst_pred Γ) (j_vass_s na A sA) ->
  typing_subst_pred (Γ ,, vass na sA A) B (tSort sB) ->
  typing_subst_pred (Γ ,, vass na sA A) body B ->
  typing_subst_pred Γ (tLambda na sA sB A B body) (tProd na sA sB A B).
Proof.
  intros binder codomain body_typed base prefix cut replacement -> checked local_value formed. cbn [subst].
  eapply type_Lambda.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (typing_subst_under_binder base prefix cut replacement (vass na sA A) _ _ checked local_value formed binder codomain).
  - exact (typing_subst_under_binder base prefix cut replacement (vass na sA A) _ _ checked local_value formed binder body_typed).
Qed.

Lemma type_LetIn_subst Γ na value A B body sA sB :
  lift_typing0 (typing_subst_pred Γ)
    (Judge (Some value) A (Some sA) (Some na.(binder_relevance))) ->
  typing_subst_pred (Γ ,, vdef na sA value A) B (tSort sB) ->
  typing_subst_pred (Γ ,, vdef na sA value A) body B ->
  typing_subst_pred Γ (tLetIn na sA value A body B) (subst0 [value] B).
Proof.
  intros binder codomain body_typed base prefix cut replacement -> checked local_value formed. cbn [subst].
  rw distr_subst. cbn [map length].
  eapply type_LetIn.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (typing_subst_under_binder base prefix cut replacement (vdef na sA value A) _ _ checked local_value formed binder codomain).
  - exact (typing_subst_under_binder base prefix cut replacement (vdef na sA value A) _ _ checked local_value formed binder body_typed).
Qed.

Lemma type_App_subst Γ na A B f arg sA sB :
  lift_typing0 (typing_subst_pred Γ) (j_vass_s na A sA) ->
  typing_subst_pred (Γ ,, vass na sA A) B (tSort sB) ->
  typing_subst_pred Γ f (tProd na sA sB A B) ->
  typing_subst_pred Γ arg A ->
  typing_subst_pred Γ (tApp na sA sB A B f arg) (subst0 [arg] B).
Proof.
  intros binder codomain head argument base prefix cut replacement -> checked local_value formed. cbn [subst].
  rw distr_subst. cbn [map length].
  eapply type_App.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (typing_subst_under_binder base prefix cut replacement (vass na sA A) _ _ checked local_value formed binder codomain).
  - exact (head _ _ _ _ eq_refl checked local_value formed).
  - exact (argument _ _ _ _ eq_refl checked local_value formed).
Qed.

Lemma type_Cumul_subst Γ t A B s :
  typing_subst_pred Γ t A ->
  typing_subst_pred Γ B (tSort s) ->
  comparison_subst_pred Γ A B (tSort s) ->
  typing_subst_pred Γ t B.
Proof.
  intros typed sorted equivalent base prefix cut replacement -> checked local_value formed.
  eapply type_Conv.
  - exact (typed _ _ _ _ eq_refl checked local_value formed).
  - exact (sorted _ _ _ _ eq_refl checked local_value formed).
  - exact (equivalent _ _ _ _ eq_refl checked local_value formed).
Qed.

Lemma comparison_subst_under_binder base prefix cut value d t u T :
  typed base value cut.(decl_type) ->
  (forall body, cut.(decl_body) = Some body -> value = body) ->
  local (subst_context [value] 0 prefix ++ base) ->
  lift_typing0 (typing_subst_pred (prefix ++ cut :: base))
    (j_decl_s d (Some d.(decl_sort))) ->
  comparison_subst_pred (d :: prefix ++ cut :: base) t u T ->
  compared (subst_decl [value] #|prefix| d :: subst_context [value] 0 prefix ++ base)
    (subst [value] (S #|prefix|) t) (subst [value] (S #|prefix|) u) (subst [value] (S #|prefix|) T).
Proof.
  intros checked local_value formed judgments transport.
  pose proof (subst_typing_binder _ _ _ _ _ checked local_value formed judgments) as typed_binder.
  specialize (transport base (d :: prefix) cut value eq_refl checked local_value).
  rw subst_context_snoc Nat.add_0_r in transport.
  apply transport, All_local_env_snoc; [exact formed|].
  destruct d as [na [body|] A s]; exact typed_binder.
Qed.

Lemma cumul_beta_subst Γ na A t a B sA sB na' A' B' sA' sB' :
  lift_typing0 (typing_subst_pred Γ) (j_vass_s na A sA) ->
  typing_subst_pred (Γ ,, vass na sA A) B (tSort sB) ->
  typing_subst_pred (Γ ,, vass na sA A) t B ->
  typing_subst_pred Γ a A ->
  typing_subst_pred Γ (tLambda na' sA' sB' A' B' t) (tProd na sA sB A B) ->
  comparison_subst_pred Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a)
    (subst0 [a] t) (subst0 [a] B).
Proof.
  intros binder codomain body argument lambda base prefix cut replacement -> checked local_value formed. cbn [subst].
  rw !distr_subst. cbn [map length].
  eapply conv_beta.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (typing_subst_under_binder base prefix cut replacement (vass na sA A) _ _ checked local_value formed binder codomain).
  - exact (typing_subst_under_binder base prefix cut replacement (vass na sA A) _ _ checked local_value formed binder body).
  - exact (argument _ _ _ _ eq_refl checked local_value formed).
  - exact (lambda _ _ _ _ eq_refl checked local_value formed).
Qed.

Lemma cumul_zeta_subst Γ na A t a B sA sB :
  lift_typing0 (typing_subst_pred Γ)
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  typing_subst_pred (Γ ,, vdef na sA a A) t B ->
  typing_subst_pred (Γ ,, vdef na sA a A) B (tSort sB) ->
  comparison_subst_pred Γ (tLetIn na sA a A t B) (subst0 [a] t) (subst0 [a] B).
Proof.
  intros binder body codomain base prefix cut replacement -> checked local_value formed. cbn [subst].
  rw !distr_subst. cbn [map length].
  eapply conv_zeta.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (typing_subst_under_binder base prefix cut replacement (vdef na sA a A) _ _ checked local_value formed binder body).
  - exact (typing_subst_under_binder base prefix cut replacement (vdef na sA a A) _ _ checked local_value formed binder codomain).
Qed.

Local Lemma lift_subst_one term replacement depth cutoff : cutoff <= depth ->
  lift 1 cutoff (subst [replacement] depth term) =
  subst [replacement] (S depth) (lift 1 cutoff term).
Proof. intros bound. replace (S depth) with (depth + 1) by lia. now apply commut_lift_subst_rec. Qed.

Lemma cumul_eta_fun_subst Γ na t u A B sA sB :
  lift_typing0 (typing_subst_pred Γ) (j_vass_s na A sA) ->
  typing_subst_pred (Γ ,, vass na sA A) B (tSort sB) ->
  typing_subst_pred Γ t (tProd na sA sB A B) ->
  typing_subst_pred Γ u (tProd na sA sB A B) ->
  comparison_subst_pred (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
  comparison_subst_pred Γ t u (tProd na sA sB A B).
Proof.
  intros binder codomain left right bodies base prefix cut replacement -> checked local_value formed. cbn [subst].
  eapply conv_η_fun.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (typing_subst_under_binder base prefix cut replacement (vass na sA A) _ _ checked local_value formed binder codomain).
  - exact (left _ _ _ _ eq_refl checked local_value formed).
  - exact (right _ _ _ _ eq_refl checked local_value formed).
  - pose proof (comparison_subst_under_binder base prefix cut replacement (vass na sA A)
      _ _ _ checked local_value formed binder bodies) as moved.
    cbn [subst] in moved.
    rw -(lift_subst_one A replacement #|prefix| 0 ltac:(lia)) in moved.
    rw -(lift_subst_one B replacement (S #|prefix|) 1 ltac:(lia)) in moved.
    rw -(lift_subst_one t replacement #|prefix| 0 ltac:(lia)) in moved.
    rw -(lift_subst_one u replacement #|prefix| 0 ltac:(lia)) in moved.
    exact moved.
Qed.

Lemma cumul_Prod_subst Γ na na' A A' B B' sA sA' sB sB' :
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
  lift_typing0 (typing_subst_pred Γ) (j_vass_s na A sA) ->
  comparison_subst_pred Γ A A' (tSort sA) ->
  comparison_subst_pred (Γ ,, vass na sA A) B B' (tSort sB) ->
  comparison_subst_pred Γ (tProd na sA sB A B) (tProd na' sA' sB' A' B')
    (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros names domain_sort wf_domain codomain_sort wf_codomain binder domain codomain
    base prefix cut replacement -> checked local_value formed. cbn [subst].
  eapply conv_Prod; try eassumption.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (domain _ _ _ _ eq_refl checked local_value formed).
  - exact (comparison_subst_under_binder base prefix cut replacement (vass na sA A)
      _ _ _ checked local_value formed binder codomain).
Qed.

Lemma cumul_Lambda_subst Γ na na' A A' B B' t t' sA sA' sB sB' :
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
  lift_typing0 (typing_subst_pred Γ) (j_vass_s na A sA) ->
  comparison_subst_pred Γ A A' (tSort sA) ->
  comparison_subst_pred (Γ ,, vass na sA A) B B' (tSort sB) ->
  comparison_subst_pred (Γ ,, vass na sA A) t t' B ->
  comparison_subst_pred Γ (tLambda na sA sB A B t) (tLambda na' sA' sB' A' B' t')
    (tProd na sA sB A B).
Proof.
  intros names domain_sort wf_domain codomain_sort wf_codomain binder domain codomain bodies
    base prefix cut replacement -> checked local_value formed. cbn [subst].
  eapply conv_Lambda; try eassumption.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (domain _ _ _ _ eq_refl checked local_value formed).
  - exact (comparison_subst_under_binder base prefix cut replacement (vass na sA A)
      _ _ _ checked local_value formed binder codomain).
  - exact (comparison_subst_under_binder base prefix cut replacement (vass na sA A)
      _ _ _ checked local_value formed binder bodies).
Qed.

Lemma cumul_LetIn_subst Γ na na' a a' A A' B B' sA sA' sB t t' :
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  lift_typing0 (typing_subst_pred Γ)
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  comparison_subst_pred Γ a a' A ->
  comparison_subst_pred Γ A A' (tSort sA) ->
  comparison_subst_pred (Γ ,, vdef na sA a A) B B' (tSort sB) ->
  comparison_subst_pred (Γ ,, vdef na sA a A) t t' B ->
  comparison_subst_pred Γ (tLetIn na sA a A t B) (tLetIn na' sA' a' A' t' B')
    (subst0 [a] B).
Proof.
  intros names domain_sort wf_domain binder values domain codomain bodies
    base prefix cut replacement -> checked local_value formed. cbn [subst].
  rw distr_subst. cbn [map length].
  eapply conv_LetIn; try eassumption.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (values _ _ _ _ eq_refl checked local_value formed).
  - exact (domain _ _ _ _ eq_refl checked local_value formed).
  - exact (comparison_subst_under_binder base prefix cut replacement (vdef na sA a A)
      _ _ _ checked local_value formed binder codomain).
  - exact (comparison_subst_under_binder base prefix cut replacement (vdef na sA a A)
      _ _ _ checked local_value formed binder bodies).
Qed.

Lemma cumul_App_subst Γ na na' t t' u u' A A' B B' sA sA' sB sB' :
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
  lift_typing0 (typing_subst_pred Γ) (j_vass_s na A sA) ->
  comparison_subst_pred Γ A A' (tSort sA) ->
  comparison_subst_pred (Γ ,, vass na sA A) B B' (tSort sB) ->
  comparison_subst_pred Γ t t' (tProd na sA sB A B) ->
  comparison_subst_pred Γ u u' A ->
  comparison_subst_pred Γ (tApp na sA sB A B t u) (tApp na' sA' sB' A' B' t' u')
    (subst0 [u] B).
Proof.
  intros names domain_sort wf_domain codomain_sort wf_codomain binder domain codomain heads args
    base prefix cut replacement -> checked local_value formed. cbn [subst].
  rw distr_subst. cbn [map length].
  eapply conv_App; try eassumption.
  - exact (subst_typing_binder _ _ _ _ _ checked local_value formed binder).
  - exact (domain _ _ _ _ eq_refl checked local_value formed).
  - exact (comparison_subst_under_binder base prefix cut replacement (vass na sA A)
      _ _ _ checked local_value formed binder codomain).
  - exact (heads _ _ _ _ eq_refl checked local_value formed).
  - exact (args _ _ _ _ eq_refl checked local_value formed).
Qed.

Local Lemma subst_map_prim_tag (f : term -> term) primitive :
  prim_val_tag (map_prim f primitive) = prim_val_tag primitive.
Proof. destruct primitive as [tag value]. destruct value; reflexivity. Qed.

Lemma type_Const_subst Γ c u decl :
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  closedn 0 decl.(cst_type) ->
  typing_subst_pred Γ (tConst c u) (decl.(cst_type)@[u]).
Proof.
  intros declared valid closed base prefix cut value -> checked local_value formed.
  assert (fixed : subst [value] #|prefix| (decl.(cst_type)@[u]) = decl.(cst_type)@[u]).
  { apply subst_closedn. rw closedn_subst_instance. eapply closedn_upwards; [eassumption|lia]. }
  cbn [subst]. rw fixed. eapply type_Const; eassumption.
Qed.

Lemma cumul_Const_subst Γ c u u' decl :
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  closedn 0 decl.(cst_type) ->
  comparison_subst_pred Γ (tConst c u) (tConst c u') (decl.(cst_type)@[u]).
Proof.
  intros declared valid valid' instances closed base prefix cut value -> checked local_value formed.
  assert (fixed : subst [value] #|prefix| (decl.(cst_type)@[u]) = decl.(cst_type)@[u]).
  { apply subst_closedn. rw closedn_subst_instance. eapply closedn_upwards; [eassumption|lia]. }
  cbn [subst]. rw fixed. eapply conv_Const; eassumption.
Qed.

Lemma cumul_delta_subst Γ c decl body u :
  declared_constant Σ c decl ->
  decl.(cst_body) = Some body ->
  closedn 0 body ->
  closedn 0 decl.(cst_type) ->
  typing_subst_pred Γ (tConst c u) (decl.(cst_type)@[u]) ->
  comparison_subst_pred Γ (tConst c u) (body@[u]) (decl.(cst_type)@[u]).
Proof.
  intros declared body_at closed_body closed_type head base prefix cut value -> checked local_value formed.
  specialize (head base prefix cut value eq_refl checked local_value formed).
  assert (type_fixed : subst [value] #|prefix| (decl.(cst_type)@[u]) = decl.(cst_type)@[u]).
  { apply subst_closedn. rw closedn_subst_instance. eapply closedn_upwards; [eassumption|lia]. }
  assert (body_fixed : subst [value] #|prefix| (body@[u]) = body@[u]).
  { apply subst_closedn. rw closedn_subst_instance. eapply closedn_upwards; [eassumption|lia]. }
  cbn [subst] in *. rw type_fixed in head. rw type_fixed body_fixed.
  eapply conv_delta; eassumption.
Qed.

Lemma type_Ind_subst Γ ind u args mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  closedn_ctx 0 (ind_telescope mdecl idecl u) ->
  ctx_inst typing_subst_pred Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  typing_subst_pred Γ (tInd ind u args) (tSort (idecl.(ind_sort)@[u])).
Proof.
  intros declared valid closed arguments base prefix cut value -> checked local_value formed. cbn [subst].
  eapply type_Ind; try eassumption.
  pose proof (ctx_inst_subst_transport typing_subst_pred typed _ _ _ _ [value] #|prefix|
    (fun _ _ step => step base prefix cut value eq_refl checked local_value formed) arguments) as transported.
  assert (fixed : closedn_ctx 0 (List.rev (List.rev (ind_telescope mdecl idecl u)))) by now rw List.rev_involutive.
  now rw (subst_closed_telescope _ _ _ fixed) in transported.
Qed.

Lemma cumul_Ind_subst Γ ind u u' args args' mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  closedn_ctx 0 (ind_telescope mdecl idecl u) ->
  conv_ctx_inst (fun Δ => comparison_subst_pred Δ)
    Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
  comparison_subst_pred Γ (tInd ind u args) (tInd ind u' args')
    (tSort (idecl.(ind_sort)@[u])).
Proof.
  intros declared valid valid' instances closed arguments base prefix cut value -> checked local_value formed. cbn [subst].
  eapply conv_Ind; try eassumption.
  pose proof (cumul_ctx_inst_subst_transport
    (fun Δ => comparison_subst_pred Δ) (fun Δ => compared Δ) _ _ _ _ _ [value] #|prefix|
    (fun _ _ _ step => step base prefix cut value eq_refl checked local_value formed) arguments) as transported.
  assert (fixed : closedn_ctx 0 (List.rev (List.rev (ind_telescope mdecl idecl u))))
    by now rw List.rev_involutive.
  now rw (subst_closed_telescope _ _ _ fixed) in transported.
Qed.

Lemma type_Elim_subst Γ ind u s mib idecl T q :
  declared_inductive Σ ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u -> wf_sort Σ s ->
  forallb (fun body => is_allowed_ind_elimination body.(ind_kelim) s) mib.(ind_bodies) = true ->
  PElimEliminators.generate_eliminator_type scheme Σ mib ind u s = Some T ->
  closedn 0 T ->
  typing_subst_pred Γ T (tSort q) ->
  typing_subst_pred Γ (tElim ind u s) T.
Proof.
  intros declared valid sorted allowed generated closed type_typed base prefix cut value -> checked local_value formed.
  assert (fixed : subst [value] #|prefix| T = T).
  { apply subst_closedn. apply (closedn_upwards T 0); [exact closed|lia]. }
  cbn [subst]. rw fixed. eapply type_Elim; try eassumption.
  now pose proof (type_typed base prefix cut value eq_refl checked local_value formed) as moved; rw fixed in moved.
Qed.

Lemma subst_prim_type values k primitive cst :
  subst values k (prim_type primitive cst) = prim_type (map_prim (subst values k) primitive) cst.
Proof.
  destruct primitive as [tag primitive]. destruct primitive; reflexivity.
Qed.

Lemma primitive_typing_hyps_subst base prefix cut value primitive :
  typed base value cut.(decl_type) ->
  (forall body, cut.(decl_body) = Some body -> value = body) ->
  local (subst_context [value] 0 prefix ++ base) ->
  primitive_typing_hyps (fun _ => typing_subst_pred) Σ (prefix ++ cut :: base) primitive ->
  primitive_typing_hyps (typing scheme)
    Σ (subst_context [value] 0 prefix ++ base) (map_prim (subst [value] #|prefix|) primitive).
Proof.
  intros checked local_value formed bounded. destruct bounded; cbn; constructor; try assumption.
  - exact (hty base prefix cut value eq_refl checked local_value formed).
  - exact (hdef base prefix cut value eq_refl checked local_value formed).
  - apply All_map. eapply All_impl; [exact hvalue|].
    intros arg transport. exact (transport base prefix cut value eq_refl checked local_value formed).
Qed.

Lemma cumul_prims_subst base prefix cut value primitive primitive' :
  typed base value cut.(decl_type) ->
  (forall body, cut.(decl_body) = Some body -> value = body) ->
  local (subst_context [value] 0 prefix ++ base) ->
  conv_prims (fun Γ => comparison_subst_pred Γ) (compare_universe Σ Conv)
    (prefix ++ cut :: base) primitive primitive' ->
  conv_prims (fun Γ => compared Γ) (compare_universe Σ Conv)
    (subst_context [value] 0 prefix ++ base)
    (map_prim (subst [value] #|prefix|) primitive) (map_prim (subst [value] #|prefix|) primitive').
Proof.
  intros checked local_value formed bounded. destruct bounded; cbn; constructor; try assumption.
  - exact (c0 base prefix cut value eq_refl checked local_value formed).
  - exact (c1 base prefix cut value eq_refl checked local_value formed).
  - apply All2_map. eapply All2_impl; [exact a0|].
    intros arg arg' transport. exact (transport base prefix cut value eq_refl checked local_value formed).
Qed.

Lemma type_Prim_subst Γ primitive prim_ty cdecl :
  primitive_constant Σ (prim_val_tag primitive) = Some prim_ty ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag primitive) cdecl ->
  primitive_typing_hyps (fun _ => typing_subst_pred) Σ Γ primitive ->
  typing_subst_pred Γ (tPrim primitive) (prim_type primitive prim_ty).
Proof.
  intros lookup declared invariants arguments base prefix cut value -> checked local_value formed.
  rw subst_prim_type. cbn [subst]. eapply type_Prim.
  - exact formed.
  - now rw subst_map_prim_tag.
  - exact declared.
  - now rw subst_map_prim_tag.
  - eapply primitive_typing_hyps_subst; eassumption.
Qed.

Lemma cumul_Prim_subst Γ primitive primitive' prim_ty cdecl :
  primitive_constant Σ (prim_val_tag primitive) = Some prim_ty ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag primitive) cdecl ->
  primitive_typing_hyps (fun _ => typing_subst_pred) Σ Γ primitive ->
  primitive_typing_hyps (fun _ => typing_subst_pred) Σ Γ primitive' ->
  conv_prims (fun Γ => comparison_subst_pred Γ) (compare_universe Σ Conv)
    Γ primitive primitive' ->
  comparison_subst_pred Γ (tPrim primitive) (tPrim primitive') (prim_type primitive prim_ty).
Proof.
  intros lookup declared invariants args args' compared_args base prefix cut value -> checked local_value formed.
  rw subst_prim_type. cbn [subst]. eapply conv_Prim.
  - exact formed.
  - now rw subst_map_prim_tag.
  - exact declared.
  - now rw subst_map_prim_tag.
  - eapply primitive_typing_hyps_subst; eassumption.
  - eapply primitive_typing_hyps_subst; eassumption.
  - eapply cumul_prims_subst; eassumption.
Qed.

Section ConstructorFree.
Context
  (no_constructor : forall c mdecl idecl cdecl, ~ declared_constructor Σ c mdecl idecl cdecl)
  (closed_constant_type : forall c decl, declared_constant Σ c decl -> closedn 0 decl.(cst_type))
  (closed_constant_body : forall c decl body, declared_constant Σ c decl ->
    decl.(cst_body) = Some body -> closedn 0 body)
  (closed_inductive_telescope : forall ind mib idecl u, declared_inductive Σ ind mib idecl ->
    closedn_ctx 0 (ind_telescope mib idecl u))
  (closed_eliminator_type : forall mib ind idecl u s T,
    declared_inductive Σ ind mib idecl ->
    PElimEliminators.generate_eliminator_type scheme Σ mib ind u s = Some T -> closedn 0 T).

Local Abbreviation ty_size := (@typing_size cf scheme Σ).
Local Abbreviation cm_size := (cumulSpec0_size scheme (@typing_size cf scheme)).

Local Ltac solve_max_bound :=
  first [apply Nat.le_refl | assumption |
    lazymatch goal with
    | |- _ <= Nat.max ?left ?right =>
      first [eapply Nat.le_trans with (m := left); [solve_max_bound | apply Nat.le_max_l]
           | eapply Nat.le_trans with (m := right); [solve_max_bound | apply Nat.le_max_r]]
    | |- _ <= S _ => apply le_S; solve_max_bound
    end].

Local Ltac solve_size_bound := apply Nat.lt_succ_r; solve_max_bound.

Local Ltac derive_typing ty :=
  match goal with
  | premise : typed _ _ _ |- _ =>
    exact (ty _ _ _ premise ltac:(solve_size_bound))
  end.

Local Ltac derive_comparison cm :=
  match goal with
  | premise : compared _ _ _ _ |- _ =>
    exact (cm _ _ _ _ premise ltac:(solve_size_bound))
  end.

Local Ltac derive_binder ty :=
  lazymatch goal with
  | premise : lift_typing0 _ _ |- _ =>
    eapply lift_typing_size_impl with (tu := premise)
      (Psize := fun _ _ proof => ty_size proof);
      let subproof := fresh "subproof" in let smaller := fresh "smaller" in intros ? ? subproof smaller;
      apply (ty _ _ _ subproof); solve_size_bound
  end.

Local Ltac typing_bound ty :=
  lazymatch type of ty with
  | forall Γ t T (proof : typed Γ t T), _ < ?bound -> _ => bound
  end.

Local Ltac derive_arguments ty :=
  match goal with
  | premise : ctx_inst _ _ _ _ |- _ =>
    let checked := fresh "checked" in let bound := typing_bound ty in
    assert (checked : ctx_inst (fun Γ t T => typed Γ t T × typing_subst_pred Γ t T) _ _ _) by
      (apply (@ctx_inst_conj_bounded cf scheme
        (fun _ => typing_subst_pred) Σ _ _ _ premise bound);
        [let subproof := fresh "subproof" in let smaller := fresh "smaller" in intros ? ? subproof smaller; now apply (ty _ _ _ subproof) | solve_size_bound]);
    apply (ctx_inst_impl _ _ _ _ _ checked); intros ? ? result; exact result.2
  end.

Local Ltac derive_primitive ty :=
  match goal with
  | premise : primitive_typing_hyps _ _ _ _ |- _ =>
    let checked := fresh "checked" in let bound := typing_bound ty in
    assert (checked : primitive_typing_hyps
      (fun env Γ t T => typing scheme env Γ t T ×
        typing_subst_pred Γ t T) Σ _ _) by
      (apply (@primitive_typing_hyps_conj_bounded cf scheme
        (fun _ => typing_subst_pred) Σ _ _ premise bound);
        [let subproof := fresh "subproof" in let smaller := fresh "smaller" in intros ? ? subproof smaller; now apply (ty _ _ _ subproof) | solve_size_bound]);
    destruct checked as [i|f|s|array universe hty hdef hvalue]; constructor; try assumption;
    [exact hty.2 | exact hdef.2 | eapply All_impl; [exact hvalue|intros value pair; exact pair.2]]
  end.

Local Ltac apply_typing_at_cut ty base prefix cut value checked local_value formed :=
  match goal with
  | premise : typed _ _ _ |- _ =>
    exact (ty _ _ _ premise ltac:(solve_size_bound) base prefix cut value eq_refl checked local_value formed)
  end.

Local Ltac apply_comparison_at_cut cm base prefix cut value checked local_value formed :=
  match goal with
  | premise : compared _ _ _ _ |- _ =>
    exact (cm _ _ _ _ premise ltac:(solve_size_bound) base prefix cut value eq_refl checked local_value formed)
  end.

Lemma typing_subst_step env Γ t T
    (derivation : typing scheme env Γ t T) :
  env = Σ ->
  (forall Γ t T (proof : typed Γ t T), ty_size proof < typing_size _ derivation ->
    typing_subst_pred Γ t T) ->
  (forall Γ t u A (proof : compared Γ t u A),
    cm_size proof < typing_size _ derivation -> comparison_subst_pred Γ t u A) ->
  typing_subst_pred Γ t T.
Proof.
  intros same ty cm. destruct derivation; subst; cbn [typing_size] in ty, cm; fold (@typing_size cf scheme) in ty, cm.
  - apply typing_subst_Rel; eassumption.
  - intros base prefix cut value -> checked local_value formed. cbn [subst]. eapply type_Sort; eassumption.
  - apply type_Prod_subst; [derive_binder ty|derive_typing ty].
  - apply type_Lambda_subst; [derive_binder ty|derive_typing ty|derive_typing ty].
  - eapply type_LetIn_subst; [derive_binder ty|derive_typing ty|derive_typing ty].
  - apply type_App_subst; [derive_binder ty|derive_typing ty|derive_typing ty|derive_typing ty].
  - eapply type_Const_subst; try eassumption. eapply closed_constant_type; eassumption.
  - eapply type_Ind_subst; try eassumption.
    + eapply closed_inductive_telescope; eassumption.
    + derive_arguments ty.
  - exfalso. eapply no_constructor; eassumption.
  - eapply type_Elim_subst; try eassumption.
    + eapply closed_eliminator_type; eassumption.
    + derive_typing ty.
  - exfalso. lazymatch goal with projection : declared_projection _ _ _ _ _ _ |- _ =>
      eapply no_constructor; exact (proj1 projection) end.
  - eapply type_Prim_subst; try eassumption. derive_primitive ty.
  - eapply type_Cumul_subst; [derive_typing ty|derive_typing ty|derive_comparison cm].
  - intros base prefix cut value -> checked local_value formed. cbn [subst].
    eapply type_Up; try eassumption. apply_typing_at_cut ty base prefix cut value checked local_value formed.
  - intros base prefix cut value -> checked local_value formed. cbn [subst].
    eapply type_Raise; try eassumption; apply_typing_at_cut ty base prefix cut value checked local_value formed.
  - intros base prefix cut value -> checked local_value formed. cbn [subst].
    eapply type_Lower; try eassumption; apply_typing_at_cut ty base prefix cut value checked local_value formed.
  - intros base prefix cut value -> checked local_value formed.
    rw (subst_arity_up [value] #|prefix| (tProd na sA sB A B) _ _ ltac:(cbn; eassumption)). cbn [subst].
    eapply type_UpA; try eassumption.
    + apply_typing_at_cut ty base prefix cut value checked local_value formed.
    + apply_typing_at_cut ty base prefix cut value checked local_value formed.
    + eapply subst_arity_concl; eassumption.
    + change (arity_relevant (subst [value] #|prefix| (tProd na sA sB A B))).
      eapply subst_arity_relevant; eassumption.
    + now match goal with
      | raised : typed _ (arity_up _ _) _ |- _ =>
        pose proof (ty _ _ _ raised ltac:(solve_size_bound) base prefix cut value eq_refl checked local_value formed) as moved;
        rewrite (subst_arity_up [value] #|prefix| (tProd na sA sB A B) _ _ ltac:(cbn; eassumption)) in moved
      end.
  - intros base prefix cut replacement -> checked local_value formed. cbn [subst]. eapply type_Nat; eassumption.
Qed.

Local Lemma cumul_ctx_inst_second Γ args args' Δ :
  conv_ctx_inst
    (fun Γ t u T => compared Γ t u T × comparison_subst_pred Γ t u T)
    Γ args args' Δ ->
  conv_ctx_inst (fun Γ => comparison_subst_pred Γ) Γ args args' Δ.
Proof.
  induction 1 as [|na s A a a' args args' tl head tail step|na s b A args args' tl tail step].
  - apply conv_ctx_inst_nil.
  - apply conv_ctx_inst_ass; [exact head.2|exact step].
  - now apply conv_ctx_inst_def.
Qed.

Local Ltac derive_compared_arguments cm :=
  lazymatch goal with
  | premise : conv_ctx_inst _ _ _ _ _ |- _ =>
    let checked := fresh "checked" in
    let bound := lazymatch type of cm with
      | forall Γ t u T (proof : compared Γ t u T), _ < ?bound -> _ => bound
      end
    in
    assert (checked : conv_ctx_inst
      (fun Γ t u T => compared Γ t u T × comparison_subst_pred Γ t u T)
      _ _ _ _) by
      (apply (@cumul_ctx_inst_conj_bounded cf scheme
        comparison_subst_pred Σ _ _ _ _ premise bound);
        [intros ? ? ? ? ? smaller; eapply cm; exact smaller | solve_size_bound]);
    exact (cumul_ctx_inst_second _ _ _ _ checked)
  end.

Local Lemma cumul_prims_second Γ primitive primitive' :
  conv_prims (fun Γ t u T => compared Γ t u T × comparison_subst_pred Γ t u T)
    (compare_universe Σ Conv) Γ primitive primitive' ->
  conv_prims (fun Γ => comparison_subst_pred Γ) (compare_universe Σ Conv) Γ primitive primitive'.
Proof.
  destruct 1 as [i|f|s|a a' instances types defaults values]; constructor; try assumption.
  - exact types.2.
  - exact defaults.2.
  - eapply All2_impl; [exact values|intros ? ? pair; exact pair.2].
Qed.

Local Ltac derive_compared_primitive cm :=
  lazymatch goal with
  | premise : conv_prims _ _ _ _ _ |- _ =>
    let bound := lazymatch type of cm with
      | forall Γ t u T (proof : compared Γ t u T), _ < ?bound -> _ => bound
      end
    in
    apply cumul_prims_second;
    apply (@cumul_prims_conj_bounded cf scheme
      comparison_subst_pred Σ _ _ _ premise bound);
    [intros ? ? ? ? ? smaller; eapply cm; exact smaller | solve_size_bound]
  end.

Local Ltac derive_body_binder ty body :=
  let bound := typing_bound ty in
  eapply (typing_binder_bounded scheme _ _ _ _ _ body typing_subst_pred bound);
  [exact ty|solve_size_bound].

Local Ltac transport_stored_binder ty checked local_value formed :=
  match goal with
  | binder : lift_typing0 (typed _) ?j |- _ =>
    eapply (subst_typing_binder _ _ _ _ j);
    [exact checked|exact local_value|exact formed|derive_binder ty]
  end.

Local Ltac transport_stored_body ty checked local_value formed :=
  match goal with
  | body : typed (_ ,, ?decl) ?t ?T |- _ =>
    eapply (typing_subst_under_binder _ _ _ _ decl t T);
    [exact checked|exact local_value|exact formed
    |first [derive_binder ty|derive_body_binder ty body]|derive_typing ty]
  end.

Lemma comparison_subst_step Γ t u T (derivation : compared Γ t u T) :
  (forall Γ t T (proof : typed Γ t T), ty_size proof < cm_size derivation ->
    typing_subst_pred Γ t T) ->
  (forall Γ t u A (proof : compared Γ t u A),
    cm_size proof < cm_size derivation -> comparison_subst_pred Γ t u A) ->
  comparison_subst_pred Γ t u T.
Proof.
  intros ty cm. destruct derivation.
  all: try (match goal with
    | relevance : is_irrelevant _ _ _ _ |- _ =>
      destruct relevance as [relevance_sort [sorted condition]]
    | relevance : is_relevant _ _ _ _ |- _ =>
      destruct relevance as [relevance_sort [sorted condition]]
    end).
  all: cbn [cumulSpec0_size] in ty, cm.
  - intros base prefix cut value -> checked local_value formed. eapply conv_Trans; [exact formed|..];
      apply_comparison_at_cut cm base prefix cut value checked local_value formed.
  - intros base prefix cut value -> checked local_value formed. eapply conv_Sym.
    apply_comparison_at_cut cm base prefix cut value checked local_value formed.
  - intros base prefix cut value -> checked local_value formed. eapply conv_Refl.
    apply_typing_at_cut ty base prefix cut value checked local_value formed.
  - intros base prefix cut value -> checked local_value formed. eapply conv_Conv.
    + apply_comparison_at_cut cm base prefix cut value checked local_value formed.
    + apply_typing_at_cut ty base prefix cut value checked local_value formed.
    + apply_comparison_at_cut cm base prefix cut value checked local_value formed.
  - eapply cumul_Ind_subst; try eassumption.
    + eapply closed_inductive_telescope; eassumption.
    + derive_compared_arguments cm.
  - exfalso. eapply no_constructor; eassumption.
  - intros base prefix cut value -> checked local_value formed. cbn [subst]. eapply conv_Sort; eassumption.
  - eapply cumul_Const_subst; try eassumption. eapply closed_constant_type; eassumption.
  - eapply cumul_App_subst; try eassumption; try derive_binder ty; derive_comparison cm.
  - eapply cumul_Lambda_subst; try eassumption; try derive_binder ty; derive_comparison cm.
  - eapply cumul_Prod_subst; try eassumption; try derive_binder ty; derive_comparison cm.
  - eapply cumul_LetIn_subst; try eassumption; try derive_binder ty; derive_comparison cm.
  - exfalso. lazymatch goal with projection : declared_projection _ _ _ _ _ _ |- _ =>
      eapply no_constructor; exact (proj1 projection) end.
  - eapply cumul_Prim_subst; try eassumption; try derive_primitive ty.
    derive_compared_primitive cm.
  - eapply cumul_beta_subst; [derive_binder ty|derive_typing ty..].
  - eapply cumul_zeta_subst; [derive_binder ty|derive_typing ty|derive_typing ty].
  - apply comparison_subst_rel; eassumption.
  - eapply cumul_delta_subst; try eassumption.
    + eapply closed_constant_body; eassumption.
    + eapply closed_constant_type; eassumption.
    + derive_typing ty.
  - exfalso. lazymatch goal with projection : declared_projection _ _ _ _ _ _ |- _ =>
      eapply no_constructor; exact (proj1 projection) end.
  - intros base prefix cut value -> checked local_value formed. rw !subst_mkApps. cbn [PElimAst.subst map].
    eapply conv_quot_lift with
      (m1 := map_annot_k (PElimAst.subst [value]) #|prefix| m1)
      (m2 := map_annot_k (PElimAst.subst [value]) #|prefix| m2)
      (m3 := map_annot_k (PElimAst.subst [value]) #|prefix| m3)
      (Tq := PElimAst.subst [value] #|prefix| Tq); try eassumption.
    + cbn. now rw e1 subst_mkApps.
    + cbn. now rw e2.
    + apply_typing_at_cut ty base prefix cut value checked local_value formed.
    + exists relevance_sort. split; [apply_typing_at_cut ty base prefix cut value checked local_value formed|exact condition].
    + pose proof (ty _ _ _ t0 ltac:(solve_size_bound) base prefix cut value eq_refl checked local_value formed) as moved.
      now rw subst_mkApps in moved.
    + pose proof (ty _ _ _ t1 ltac:(solve_size_bound) base prefix cut value eq_refl checked local_value formed) as moved.
      now rw subst_mkApps in moved.
  - intros base prefix cut value -> checked local_value formed. rw !subst_mkApps. cbn [subst map].
    eapply conv_quot_ind with
      (m1 := map_annot_k (subst [value]) #|prefix| m1)
      (m2 := map_annot_k (subst [value]) #|prefix| m2)
      (m3 := map_annot_k (subst [value]) #|prefix| m3)
      (Tq := subst [value] #|prefix| Tq); try eassumption.
    + cbn. now rw e1 subst_mkApps.
    + cbn. now rw e2.
    + apply_typing_at_cut ty base prefix cut value checked local_value formed.
    + exists relevance_sort. split; [apply_typing_at_cut ty base prefix cut value checked local_value formed|exact condition].
    + pose proof (ty _ _ _ t0 ltac:(solve_size_bound) base prefix cut value eq_refl checked local_value formed) as moved.
      now rw subst_mkApps in moved.
    + pose proof (ty _ _ _ t1 ltac:(solve_size_bound) base prefix cut value eq_refl checked local_value formed) as moved.
      now rw subst_mkApps in moved.
  - intros base prefix cut value -> checked local_value formed. eapply conv_PI.
    + apply_typing_at_cut ty base prefix cut value checked local_value formed.
    + apply_typing_at_cut ty base prefix cut value checked local_value formed.
    + exists relevance_sort. split.
      * apply_typing_at_cut ty base prefix cut value checked local_value formed.
      * exact condition.
  - eapply cumul_eta_fun_subst; [derive_binder ty|derive_typing ty|derive_typing ty|derive_typing ty|derive_comparison cm].
  - exfalso. eapply no_constructor; eassumption.
  - intros base prefix cut value -> checked local_value formed. cbn [subst]. eapply conv_Elim; try eassumption;
      apply_typing_at_cut ty base prefix cut value checked local_value formed.
  - exfalso. eapply no_constructor; eassumption.
  - intros base prefix cut replacement -> checked local_value formed. cbn [subst].
    eapply conv_Raise; try eassumption; [apply_comparison_at_cut cm base prefix cut replacement checked local_value formed
      |apply_typing_at_cut ty base prefix cut replacement checked local_value formed].
  - intros base prefix cut replacement -> checked local_value formed. cbn [subst].
    eapply conv_Lower; try eassumption; [apply_comparison_at_cut cm base prefix cut replacement checked local_value formed
      |apply_typing_at_cut ty base prefix cut replacement checked local_value formed].
  - intros base prefix cut replacement -> checked local_value formed. cbn [subst].
    eapply conv_Up; try eassumption; apply_comparison_at_cut cm base prefix cut replacement checked local_value formed.
  - intros base prefix cut replacement -> checked local_value formed. cbn [subst].
    eapply conv_up_refl; try eassumption; apply_typing_at_cut ty base prefix cut replacement checked local_value formed.
  - intros base prefix cut replacement -> checked local_value formed. cbn [subst].
    eapply conv_up_up; try eassumption; apply_typing_at_cut ty base prefix cut replacement checked local_value formed.
  - intros base prefix cut replacement -> checked local_value formed. cbn [subst].
    eapply conv_up_Prod; try eassumption.
    + transport_stored_binder ty checked local_value formed.
    + transport_stored_body ty checked local_value formed.
  - intros base prefix cut replacement -> checked local_value formed. cbn [subst].
    eapply conv_up_dom; try eassumption.
    + transport_stored_binder ty checked local_value formed.
    + transport_stored_body ty checked local_value formed.
    + transport_stored_body ty checked local_value formed.
  - intros base prefix cut replacement -> checked local_value formed.
    destruct (typing_upA_arity_concl scheme Σ _ T s' f _ t) as [conclusion concluded].
    rw (subst_arity_up [replacement] #|prefix| T conclusion _ concluded).
    cbn [subst].
    eapply conv_UpA; try eassumption; try apply_comparison_at_cut cm base prefix cut replacement checked local_value formed.
    all: match goal with
      | premise : typed _ (tUpA _ _ _) (arity_up _ _) |- _ =>
        let moved := fresh "moved" in
        pose proof (ty _ _ _ premise ltac:(solve_size_bound) base prefix cut replacement eq_refl checked local_value formed) as moved;
        rewrite (subst_arity_up [replacement] #|prefix| _ _ _ concluded) in moved;
        exact moved
      end.
  - intros base prefix cut replacement -> checked local_value formed.
    assert (concluded : ∑ conclusion, arity_concl (subst0 [a] B') = Some conclusion).
    { eexists. eapply subst_arity_concl; eassumption. }
    destruct concluded as [conclusion concluded].
    rw (subst_up_at [replacement] #|prefix| _ conclusion _ _ concluded). cbn [subst].
    rw !distr_subst. cbn [map length].
    eapply conv_upA_beta; try eassumption; try apply_typing_at_cut ty base prefix cut replacement checked local_value formed.
    + transport_stored_binder ty checked local_value formed.
    + transport_stored_body ty checked local_value formed.
    + eapply subst_arity_concl; eassumption.
    + match goal with
      | premise : typed _ (up_at _ _ _) _ |- _ =>
        let moved := fresh "moved" in
        pose proof (ty _ _ _ premise ltac:(solve_size_bound) base prefix cut replacement eq_refl checked local_value formed) as moved;
        now rewrite (subst_up_at [replacement] #|prefix| _ conclusion _ _ concluded) !distr_subst in moved
      end.
  - intros base prefix cut replacement -> checked local_value formed. cbn [subst].
    eapply conv_up_Ind; try eassumption.
    + match goal with
      | |- ctx_inst _ _ _ (List.rev (ind_telescope ?md ?body ?instance)) =>
        assert (fixed : closedn_ctx 0 (List.rev (List.rev (ind_telescope md body instance))))
          by (rw List.rev_involutive; eapply closed_inductive_telescope; eassumption);
        rewrite <- (subst_closed_telescope [replacement] #|prefix| _ fixed);
        eapply ctx_inst_subst_transport with (P := typing_subst_pred);
        [intros ? ? step; exact (step base prefix cut replacement eq_refl checked local_value formed)|derive_arguments ty]
      end.
    + match goal with
      | |- ctx_inst _ _ _ (List.rev (ind_telescope ?md ?body ?instance)) =>
        assert (fixed : closedn_ctx 0 (List.rev (List.rev (ind_telescope md body instance))))
          by (rw List.rev_involutive; eapply closed_inductive_telescope; eassumption);
        rewrite <- (subst_closed_telescope [replacement] #|prefix| _ fixed);
        eapply ctx_inst_subst_transport with (P := typing_subst_pred);
        [intros ? ? step; exact (step base prefix cut replacement eq_refl checked local_value formed)|derive_arguments ty]
      end.
    + apply All2_map. eapply All2_impl; [eassumption|].
      intros ? ? shape. destruct shape; constructor.
  - exfalso. eapply no_constructor; eassumption.
  - intros base prefix cut replacement -> checked local_value formed. cbn [subst]. rw subst_nat_literal_view.
    eapply conv_nat_view.
    + apply_typing_at_cut ty base prefix cut replacement checked local_value formed.
    + match goal with
      | premise : typed _ (nat_literal_view _ _) _ |- _ =>
        let moved := fresh "moved" in
        pose proof (ty _ _ _ premise ltac:(solve_size_bound) base prefix cut replacement eq_refl checked local_value formed) as moved;
        now rewrite subst_nat_literal_view in moved
      end.
  - intros base prefix cut replacement -> checked local_value formed.
    assert (selected : nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl)
      by (unfold declared_inductive in *; tauto).
    assert (law : motive_arguments ind mib idecl u (map (subst [replacement] #|prefix|) params) =
      subst_context [replacement] #|prefix| (motive_arguments ind mib idecl u params))
      by (apply motive_arguments_subst; assumption).
    rewrite !subst_empty_case_application //.
    eapply conv_eliminator_motive_up; try eassumption.
    all: try solve [now rw length_map | now rw law subst_context_length].
    all: multimatch goal with
      | typed_app : typed _ (empty_case_application _ _ _ _ _ _ _ _ _ _) _ |- _ =>
        let moved := fresh "moved" in
        pose proof (ty _ _ _ typed_app ltac:(solve_size_bound) base prefix cut replacement eq_refl checked local_value formed) as moved;
        rewrite (subst_empty_case_application _ _ _ _ _ _ _ _ _ _ _ _ selected) // in moved; exact moved
      end.
Qed.

Lemma typing_comparison_subst :
  (forall Γ t T, typed Γ t T -> typing_subst_pred Γ t T) ×
  (forall Γ t u T, compared Γ t u T -> comparison_subst_pred Γ t u T).
Proof.
  eapply typing_cumulSpec0_size_ind.
  - intros Γ t T derivation. apply (typing_subst_step Σ Γ t T derivation eq_refl).
  - exact comparison_subst_step.
Qed.

End ConstructorFree.

End Substitution.

Section SingletonSubstitution.
Context {cf : checker_flags}
  (scheme : PElimEliminators.induction_hypothesis_scheme)
  (Σ : global_env_ext).

Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).

(** Instantiate an assumption with a term at its declared type. *)
Lemma typing_subst0_assumption Γ na sd A a t T :
  typed (Γ ,, vass na sd A) t T -> typed Γ a A ->
  typed Γ (subst0 [a] t) (subst0 [a] T).
Proof.
  intros under checked.
  apply (substitute _ _ _ under Γ [] (vass na sd A) a eq_refl checked).
  - discriminate.
  - exact (typing_wf_local _ _ _ _ _ checked).
Qed.

(** Instantiate a let using the value already checked by local formation. *)
Lemma typing_subst0_definition Γ na sd A a t T :
  typed (Γ ,, vdef na sd a A) t T -> typed Γ (subst0 [a] t) (subst0 [a] T).
Proof.
  intro under.
  destruct (All_local_env_tip (typing_wf_local _ _ _ _ _ under)) as [formed binder].
  apply (substitute _ _ _ under Γ [] (vdef na sd a A) a eq_refl).
  - exact binder.1.
  - intros body equals. change (Some a = Some body) in equals. now injection equals.
  - exact formed.
Qed.

End SingletonSubstitution.

Lemma spine_substitution_substituted_telescope tel args acc outer :
  spine_substitution tel args (acc ++ outer) =
  option_map (fun entries => entries ++ outer)
    (spine_substitution (subst_telescope outer #|acc| tel) args acc).
Proof.
  induction tel as [|[na [value|] A sd] tel ih] in args, acc |- *.
  - destruct args; reflexivity.
  - rw subst_telescope_cons. cbn [spine_substitution subst_decl map_decl decl_body option_map].
    rw -(subst_app_simpl acc outer 0 value).
    exact (ih args (subst0 (acc ++ outer) value :: acc)).
  - rw subst_telescope_cons. destruct args as [|arg args]; [reflexivity|].
    exact (ih args (arg :: acc)).
Qed.

Local Lemma subst_app_context σ τ k (Δ : context) :
  subst_context (σ ++ τ) k Δ =
  subst_context σ k (subst_context τ (#|σ| + k) Δ).
Proof.
  pose proof (f_equal (@List.rev context_decl)
    (subst_app_telescope σ τ k (List.rev Δ))) as reversed.
  now rw !rev_subst_telescope List.rev_involutive in reversed.
Qed.

Local Lemma empty_subst_context k Δ : subst_context [] k Δ = Δ.
Proof.
  induction Δ as [|[na [value|] A sd] Δ ih]; [reflexivity|..];
    rw subst_context_snoc ih; unfold subst_decl, map_decl; cbn; now rw !subst_empty.
Qed.

Local Lemma subst_context_append σ k Δ Ξ :
  subst_context σ k (Δ ++ Ξ) =
  subst_context σ (#|Ξ| + k) Δ ++ subst_context σ k Ξ.
Proof.
  induction Δ as [|decl Δ ih]; [reflexivity|].
  cbn [app]. rw !subst_context_snoc ih length_app Nat.add_assoc. reflexivity.
Qed.

Local Lemma subst_telescope_length σ k tel :
  #|subst_telescope σ k tel| = #|tel|.
Proof. unfold subst_telescope. apply mapi_length. Qed.

Section ContextInstantiation.
Context {cf : checker_flags}
  (scheme : PElimEliminators.induction_hypothesis_scheme)
  (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).

(** Removing a declaration is justified one binder at a time, so the
    hypothesis that each substituted prefix is formed is already available. *)
Lemma wf_local_subst_singleton base prefix binder value :
  typed base value binder.(decl_type) ->
  (forall body, binder.(decl_body) = Some body -> value = body) ->
  local (prefix ++ binder :: base) ->
  local (subst_context [value] 0 prefix ++ base).
Proof.
  intros value_typed local_value formed.
  induction prefix as [|new prefix ih].
  - exact (All_local_env_tip formed).1.
  - cbn [app] in formed.
    destruct (All_local_env_tip formed) as [tail head].
    specialize (ih tail).
    rw subst_context_snoc Nat.add_0_r. cbn [app].
    apply All_local_env_snoc; [exact ih|].
    eapply (subst_typing_binder scheme Σ base prefix binder value
      (j_decl_s new (Some new.(decl_sort)))); try eassumption.
    eapply lift_typing_impl; [exact head|].
    intros t T checked. now apply substitute.
Qed.

(** A complete argument walk instantiates a dependent context. At a let
    binder it uses the checked value in the local context. *)
Lemma wf_local_subst_spine Γ args tel Δ :
  ctx_inst typed Γ args tel ->
  local (Δ ++ List.rev tel ++ Γ) ->
  ∑ σ, spine_substitution tel args [] = Some σ ×
    local (subst_context σ 0 Δ ++ Γ).
Proof.
  intro walk.
  induction walk as [|na sd A arg args tel arg_typed walk ih|
    na sd value A args tel walk ih] in Δ |- *.
  - cbn. intro formed. exists []. split; [reflexivity|].
    now rw empty_subst_context.
  - cbn [List.rev spine_substitution decl_body]. rw -app_assoc.
    intro formed.
    pose proof (wf_local_subst_singleton Γ (Δ ++ List.rev tel)
      (vass na sd A) arg arg_typed ltac:(discriminate) ltac:(now rw -app_assoc)) as removed.
    rw subst_context_append -rev_subst_telescope -app_assoc Nat.add_0_r in removed.
    destruct (ih (subst_context [arg] #|List.rev tel| Δ) removed)
      as [entries [made checked]].
    exists (entries ++ [arg]). split.
    + pose proof (spine_substitution_substituted_telescope tel args [] [arg]) as commutes.
      now rw /= made in commutes.
    + destruct (spine_substitution_lengths _ _ _ _ made) as [_ count].
      rw /= Nat.add_0_r subst_telescope_length in count.
      rw subst_app_context count Nat.add_0_r. now rw List.length_rev in checked.
  - cbn [List.rev spine_substitution decl_body]. rw -app_assoc.
    intro formed.
    assert (stored : local (vdef na sd value A :: Γ)).
    { assert (with_prefix : local ((vdef na sd value A :: Γ) ,,, (Δ ++ List.rev tel))).
      { unfold app_context. now rw -app_assoc. }
      exact (All_local_env_app_inv with_prefix).1. }
    pose proof (All_local_env_tip stored).2.1 as value_typed.
    pose proof (wf_local_subst_singleton Γ (Δ ++ List.rev tel)
      (vdef na sd value A) value value_typed
      ltac:(intros body equals; change (Some value = Some body) in equals; now injection equals)
      ltac:(now rw -app_assoc)) as removed.
    rw subst_context_append -rev_subst_telescope -app_assoc Nat.add_0_r in removed.
    destruct (ih (subst_context [value] #|List.rev tel| Δ) removed)
      as [entries [made checked]].
    exists (entries ++ [value]). split.
    + pose proof (spine_substitution_substituted_telescope tel args [] [value]) as commutes.
      cbn [vdef decl_body]. rw subst_empty.
      now rw /= made in commutes.
    + destruct (spine_substitution_lengths _ _ _ _ made) as [_ count].
      rw /= Nat.add_0_r subst_telescope_length in count.
      rw subst_app_context count Nat.add_0_r. now rw List.length_rev in checked.
Qed.

End ContextInstantiation.
