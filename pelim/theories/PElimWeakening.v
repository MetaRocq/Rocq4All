(* Distributed under the terms of the MIT license. *)
(** Local context insertion for variable typing and local unfolding. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Environment.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties PElimLiftSubst PElimClosed
  PElimTelescopeSubstitution.
From MetaRocq.PElim Require Import PElimEliminators PElimEmptySignatureLemmas.
Import PElimEnvTyping.

(** Transport argument typing through a lift. The premise is available for
    the immediate argument derivations in the joint induction. *)
Lemma ctx_inst_lift_transport P Q Γ Γ' args tel n k :
  (forall t T, P Γ t T -> Q Γ' (lift n k t) (lift n k T)) ->
  ctx_inst P Γ args tel ->
  ctx_inst Q Γ' (map (lift n k) args) (lift_telescope n k tel).
Proof.
  intros transport walk. induction walk.
  - constructor.
  - cbn [map]. rw lift_telescope_cons. cbn [lift_decl map_decl vass].
    constructor; [now apply transport|].
    rw lift_subst_telescope in IHwalk. exact IHwalk.
  - rw lift_telescope_cons. cbn [lift_decl map_decl vdef].
    constructor. rw lift_subst_telescope in IHwalk. exact IHwalk.
Qed.

Lemma cumul_ctx_inst_lift_transport P Q Γ Γ' args args' tel n k :
  (forall t u T, P Γ t u T -> Q Γ' (lift n k t) (lift n k u) (lift n k T)) ->
  conv_ctx_inst P Γ args args' tel ->
  conv_ctx_inst Q Γ' (map (lift n k) args) (map (lift n k) args')
    (lift_telescope n k tel).
Proof.
  intros transport walk. induction walk.
  - constructor.
  - cbn [map]. rw lift_telescope_cons. cbn [lift_decl map_decl vass].
    constructor; [now apply transport|].
    rw lift_subst_telescope in IHwalk. exact IHwalk.
  - rw lift_telescope_cons. cbn [lift_decl map_decl vdef].
    constructor. rw lift_subst_telescope in IHwalk. exact IHwalk.
Qed.

Lemma lift_closed_telescope n k tel :
  closedn_ctx 0 (List.rev tel) -> lift_telescope n k tel = tel.
Proof.
  intros closed. apply rev_inj. rw rev_lift_telescope.
  apply lift_context_closed. apply (closedn_ctx_upwards 0); [exact closed|lia].
Qed.

Section Weakening.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context {Σ : global_env_ext}.
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

(** The induction predicate carries the cut and the formed target context. *)
Definition typing_insert_pred (Γ : context) (t T : term) : Type :=
  forall base prefix new,
    Γ = prefix ++ base ->
    local (lift_context 1 0 prefix ++ new :: base) ->
    typed (lift_context 1 0 prefix ++ new :: base)
      (lift 1 #|prefix| t) (lift 1 #|prefix| T).

(** A binder's checking and sorting judgments inherit the induction
    hypothesis at the same cut. *)
Lemma lift_typing_insert Γ Δ new j :
  local (lift_context 1 0 Δ ++ new :: Γ) ->
  lift_typing0 (typing_insert_pred (Δ ++ Γ)) j ->
  lift_typing0 (typed (lift_context 1 0 Δ ++ new :: Γ)) (judgment_map (lift 1 #|Δ|) j).
Proof.
  intros formed judgments.
  eapply lift_typing_f_impl; [exact judgments| |reflexivity].
  intros t T transport. exact (transport Γ Δ new eq_refl formed).
Qed.

(** Enter a binder above the cut, increasing the cutoff for its body. *)
Lemma typing_insert_under_binder Γ Δ new d t T :
  local (lift_context 1 0 Δ ++ new :: Γ) ->
  lift_typing0 (typing_insert_pred (Δ ++ Γ)) (j_decl_s d (Some d.(decl_sort))) ->
  typing_insert_pred (d :: Δ ++ Γ) t T ->
  typed (lift_decl 1 #|Δ| d :: lift_context 1 0 Δ ++ new :: Γ)
    (lift 1 (S #|Δ|) t) (lift 1 (S #|Δ|) T).
Proof.
  intros formed judgments transport.
  pose proof (lift_typing_insert Γ Δ new _ formed judgments) as binder.
  specialize (transport Γ (d :: Δ) new eq_refl).
  rw lift_context_cons Nat.add_0_r in transport.
  apply transport, All_local_env_snoc; [exact formed|].
  destruct d as [na [b|] A sd]; exact binder.
Qed.

(** Rebuild the declarations above the cut from their induction hypotheses. *)
Lemma wf_local_insert Γ Δ new :
  local (new :: Γ) ->
  All_local_rel (lift_typing1 typing_insert_pred) Γ Δ ->
  local (lift_context 1 0 Δ ++ new :: Γ).
Proof.
  intros base hypotheses. induction hypotheses using All_local_rel_ind1.
  - exact base.
  - rw lift_context_cons Nat.add_0_r. cbn [app].
    apply All_local_env_snoc; [exact IHhypotheses|].
    destruct decl as [na [b|] A sd]; unfold lift_decl, map_decl; cbn.
    all: eapply lift_typing_f_impl with (f := lift 1 #|Δ|) (1 := X); [|reflexivity];
      intros t T transport; exact (transport Γ Δ new eq_refl IHhypotheses).
Qed.

(** Inserting an assumption or a definition uses the same variable rule. *)
Lemma type_Rel_insert Γ Δ new i decl :
  nth_error (Δ ++ Γ) i = Some decl ->
  local (lift_context 1 0 Δ ++ new :: Γ) ->
  typed (lift_context 1 0 Δ ++ new :: Γ) (lift 1 #|Δ| (tRel i))
    (lift 1 #|Δ| (lift0 (S i) decl.(decl_type))).
Proof.
  intros found formed.
  destruct (singleton_insert_lookup Γ Δ new i decl found) as [moved [lookup lifted]].
  pose proof (f_equal (@decl_type sort term) lifted) as same_type.
  change (lift0 (S (if #|Δ| <=? i then S i else i)) moved.(decl_type) =
    lift 1 #|Δ| (lift0 (S i) decl.(decl_type))) in same_type.
  rewrite <- same_type. cbn [lift]. eapply type_Rel; eassumption.
Qed.

(** The relocation equation also preserves the body used by local conversion. *)
Lemma cumul_rel_insert Γ Δ new i decl body :
  nth_error (Δ ++ Γ) i = Some decl ->
  decl.(decl_body) = Some body ->
  local (lift_context 1 0 Δ ++ new :: Γ) ->
  compared (lift_context 1 0 Δ ++ new :: Γ) (lift 1 #|Δ| (tRel i))
    (lift 1 #|Δ| (lift0 (S i) body))
    (lift 1 #|Δ| (lift0 (S i) decl.(decl_type))).
Proof.
  intros found local_body formed.
  destruct (singleton_insert_lookup Γ Δ new i decl found) as [moved [lookup lifted]].
  pose proof (f_equal (@decl_type sort term) lifted) as same_type.
  change (lift0 (S (if #|Δ| <=? i then S i else i)) moved.(decl_type) =
    lift 1 #|Δ| (lift0 (S i) decl.(decl_type))) in same_type.
  pose proof (f_equal (@decl_body sort term) lifted) as same_body.
  change (option_map (lift0 (S (if #|Δ| <=? i then S i else i))) moved.(decl_body) =
    option_map (lift 1 #|Δ|) (option_map (lift0 (S i)) decl.(decl_body))) in same_body.
  rw local_body in same_body.
  destruct (decl_body moved) as [moved_body|] eqn:body_at; cbn in same_body;
    [|discriminate].
  injection same_body as same_body.
  rewrite <- same_type, <- same_body. cbn [lift]. eapply conv_rel; eassumption.
Qed.

Lemma type_Prod_insert Γ na A B sA sB :
  lift_typing0 (typing_insert_pred Γ) (j_vass_s na A sA) ->
  typing_insert_pred (Γ ,, vass na sA A) B (tSort sB) ->
  typing_insert_pred Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros binder codomain base prefix new -> formed. cbn [lift].
  eapply type_Prod.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (typing_insert_under_binder base prefix new (vass na sA A) _ _ formed binder codomain).
Qed.

Lemma type_Lambda_insert Γ na A B body sA sB :
  lift_typing0 (typing_insert_pred Γ) (j_vass_s na A sA) ->
  typing_insert_pred (Γ ,, vass na sA A) B (tSort sB) ->
  typing_insert_pred (Γ ,, vass na sA A) body B ->
  typing_insert_pred Γ (tLambda na sA sB A B body) (tProd na sA sB A B).
Proof.
  intros binder codomain body_typed base prefix new -> formed. cbn [lift].
  eapply type_Lambda.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (typing_insert_under_binder base prefix new (vass na sA A) _ _ formed binder codomain).
  - exact (typing_insert_under_binder base prefix new (vass na sA A) _ _ formed binder body_typed).
Qed.

Lemma type_LetIn_insert Γ na value A B body sA sB :
  lift_typing0 (typing_insert_pred Γ)
    (Judge (Some value) A (Some sA) (Some na.(binder_relevance))) ->
  typing_insert_pred (Γ ,, vdef na sA value A) B (tSort sB) ->
  typing_insert_pred (Γ ,, vdef na sA value A) body B ->
  typing_insert_pred Γ (tLetIn na sA value A body B) (subst0 [value] B).
Proof.
  intros binder codomain body_typed base prefix new -> formed. cbn [lift].
  rw distr_lift_subst. cbn [map length].
  eapply type_LetIn.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (typing_insert_under_binder base prefix new (vdef na sA value A) _ _ formed binder codomain).
  - exact (typing_insert_under_binder base prefix new (vdef na sA value A) _ _ formed binder body_typed).
Qed.

Lemma type_App_insert Γ na A B f arg sA sB :
  lift_typing0 (typing_insert_pred Γ) (j_vass_s na A sA) ->
  typing_insert_pred (Γ ,, vass na sA A) B (tSort sB) ->
  typing_insert_pred Γ f (tProd na sA sB A B) ->
  typing_insert_pred Γ arg A ->
  typing_insert_pred Γ (tApp na sA sB A B f arg) (subst0 [arg] B).
Proof.
  intros binder codomain head argument base prefix new -> formed. cbn [lift].
  rw distr_lift_subst. cbn [map length].
  eapply type_App.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (typing_insert_under_binder base prefix new (vass na sA A) _ _ formed binder codomain).
  - exact (head _ _ _ eq_refl formed).
  - exact (argument _ _ _ eq_refl formed).
Qed.

Definition comparison_insert_pred Γ t u T : Type :=
  forall base prefix new,
    Γ = prefix ++ base ->
    local (lift_context 1 0 prefix ++ new :: base) ->
    compared (lift_context 1 0 prefix ++ new :: base)
      (lift 1 #|prefix| t) (lift 1 #|prefix| u) (lift 1 #|prefix| T).

Lemma type_Cumul_insert Γ t A B s :
  typing_insert_pred Γ t A ->
  typing_insert_pred Γ B (tSort s) ->
  comparison_insert_pred Γ A B (tSort s) ->
  typing_insert_pred Γ t B.
Proof.
  intros typed sorted equivalent base prefix new -> formed.
  eapply type_Conv.
  - exact (typed _ _ _ eq_refl formed).
  - exact (sorted _ _ _ eq_refl formed).
  - exact (equivalent _ _ _ eq_refl formed).
Qed.

Lemma comparison_insert_under_binder Γ Δ new d t u T :
  local (lift_context 1 0 Δ ++ new :: Γ) ->
  lift_typing0 (typing_insert_pred (Δ ++ Γ)) (j_decl_s d (Some d.(decl_sort))) ->
  comparison_insert_pred (d :: Δ ++ Γ) t u T ->
  compared (lift_decl 1 #|Δ| d :: lift_context 1 0 Δ ++ new :: Γ)
    (lift 1 (S #|Δ|) t) (lift 1 (S #|Δ|) u) (lift 1 (S #|Δ|) T).
Proof.
  intros formed judgments transport.
  pose proof (lift_typing_insert Γ Δ new _ formed judgments) as binder.
  specialize (transport Γ (d :: Δ) new eq_refl).
  rw lift_context_cons Nat.add_0_r in transport.
  apply transport, All_local_env_snoc; [exact formed|].
  destruct d as [na [b|] A sd]; exact binder.
Qed.

Lemma cumul_beta_insert Γ na A t a B sA sB na' A' B' sA' sB' :
  lift_typing0 (typing_insert_pred Γ) (j_vass_s na A sA) ->
  typing_insert_pred (Γ ,, vass na sA A) B (tSort sB) ->
  typing_insert_pred (Γ ,, vass na sA A) t B ->
  typing_insert_pred Γ a A ->
  typing_insert_pred Γ (tLambda na' sA' sB' A' B' t) (tProd na sA sB A B) ->
  comparison_insert_pred Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a)
    (subst0 [a] t) (subst0 [a] B).
Proof.
  intros binder codomain body argument lambda base prefix new -> formed. cbn [lift].
  rw !distr_lift_subst. cbn [map length].
  eapply conv_beta.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (typing_insert_under_binder base prefix new (vass na sA A) _ _ formed binder codomain).
  - exact (typing_insert_under_binder base prefix new (vass na sA A) _ _ formed binder body).
  - exact (argument _ _ _ eq_refl formed).
  - exact (lambda _ _ _ eq_refl formed).
Qed.

Lemma cumul_zeta_insert Γ na A t a B sA sB :
  lift_typing0 (typing_insert_pred Γ)
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  typing_insert_pred (Γ ,, vdef na sA a A) t B ->
  typing_insert_pred (Γ ,, vdef na sA a A) B (tSort sB) ->
  comparison_insert_pred Γ (tLetIn na sA a A t B) (subst0 [a] t) (subst0 [a] B).
Proof.
  intros binder body codomain base prefix new -> formed. cbn [lift].
  rw !distr_lift_subst. cbn [map length].
  eapply conv_zeta.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (typing_insert_under_binder base prefix new (vdef na sA a A) _ _ formed binder body).
  - exact (typing_insert_under_binder base prefix new (vdef na sA a A) _ _ formed binder codomain).
Qed.

Lemma cumul_eta_fun_insert Γ na t u A B sA sB :
  lift_typing0 (typing_insert_pred Γ) (j_vass_s na A sA) ->
  typing_insert_pred (Γ ,, vass na sA A) B (tSort sB) ->
  typing_insert_pred Γ t (tProd na sA sB A B) ->
  typing_insert_pred Γ u (tProd na sA sB A B) ->
  comparison_insert_pred (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
  comparison_insert_pred Γ t u (tProd na sA sB A B).
Proof.
  intros binder codomain left right bodies base prefix new -> formed. cbn [lift].
  eapply conv_η_fun.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (typing_insert_under_binder base prefix new (vass na sA A) _ _ formed binder codomain).
  - exact (left _ _ _ eq_refl formed).
  - exact (right _ _ _ eq_refl formed).
  - pose proof (comparison_insert_under_binder base prefix new
      (vass na sA A) _ _ _ formed binder bodies) as lifted.
    cbn [lift Nat.leb] in lifted.
    rw (permute_lift A 1 #|prefix| 1 0 ltac:(lia)).
    rw (permute_lift B 1 (S #|prefix|) 1 1 ltac:(lia)).
    rw (permute_lift t 1 #|prefix| 1 0 ltac:(lia)).
    rw (permute_lift u 1 #|prefix| 1 0 ltac:(lia)).
    now rw !Nat.add_1_r.
Qed.

Lemma cumul_Prod_insert Γ na na' A A' B B' sA sA' sB sB' :
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
  lift_typing0 (typing_insert_pred Γ) (j_vass_s na A sA) ->
  comparison_insert_pred Γ A A' (tSort sA) ->
  comparison_insert_pred (Γ ,, vass na sA A) B B' (tSort sB) ->
  comparison_insert_pred Γ (tProd na sA sB A B) (tProd na' sA' sB' A' B')
    (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros names domain_sort wf_domain codomain_sort wf_codomain binder domain codomain
    base prefix new -> formed. cbn [lift].
  eapply conv_Prod; try eassumption.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (domain _ _ _ eq_refl formed).
  - exact (comparison_insert_under_binder base prefix new (vass na sA A)
      _ _ _ formed binder codomain).
Qed.

Lemma cumul_Lambda_insert Γ na na' A A' B B' t t' sA sA' sB sB' :
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
  lift_typing0 (typing_insert_pred Γ) (j_vass_s na A sA) ->
  comparison_insert_pred Γ A A' (tSort sA) ->
  comparison_insert_pred (Γ ,, vass na sA A) B B' (tSort sB) ->
  comparison_insert_pred (Γ ,, vass na sA A) t t' B ->
  comparison_insert_pred Γ (tLambda na sA sB A B t) (tLambda na' sA' sB' A' B' t')
    (tProd na sA sB A B).
Proof.
  intros names domain_sort wf_domain codomain_sort wf_codomain binder domain codomain bodies
    base prefix new -> formed. cbn [lift].
  eapply conv_Lambda; try eassumption.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (domain _ _ _ eq_refl formed).
  - exact (comparison_insert_under_binder base prefix new (vass na sA A)
      _ _ _ formed binder codomain).
  - exact (comparison_insert_under_binder base prefix new (vass na sA A)
      _ _ _ formed binder bodies).
Qed.

Lemma cumul_LetIn_insert Γ na na' a a' A A' B B' sA sA' sB t t' :
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  lift_typing0 (typing_insert_pred Γ)
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  comparison_insert_pred Γ a a' A ->
  comparison_insert_pred Γ A A' (tSort sA) ->
  comparison_insert_pred (Γ ,, vdef na sA a A) B B' (tSort sB) ->
  comparison_insert_pred (Γ ,, vdef na sA a A) t t' B ->
  comparison_insert_pred Γ (tLetIn na sA a A t B) (tLetIn na' sA' a' A' t' B')
    (subst0 [a] B).
Proof.
  intros names domain_sort wf_domain binder values domain codomain bodies
    base prefix new -> formed. cbn [lift].
  rw distr_lift_subst. cbn [map length].
  eapply conv_LetIn; try eassumption.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (values _ _ _ eq_refl formed).
  - exact (domain _ _ _ eq_refl formed).
  - exact (comparison_insert_under_binder base prefix new (vdef na sA a A)
      _ _ _ formed binder codomain).
  - exact (comparison_insert_under_binder base prefix new (vdef na sA a A)
      _ _ _ formed binder bodies).
Qed.

Lemma cumul_App_insert Γ na na' t t' u u' A A' B B' sA sA' sB sB' :
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
  lift_typing0 (typing_insert_pred Γ) (j_vass_s na A sA) ->
  comparison_insert_pred Γ A A' (tSort sA) ->
  comparison_insert_pred (Γ ,, vass na sA A) B B' (tSort sB) ->
  comparison_insert_pred Γ t t' (tProd na sA sB A B) ->
  comparison_insert_pred Γ u u' A ->
  comparison_insert_pred Γ (tApp na sA sB A B t u) (tApp na' sA' sB' A' B' t' u')
    (subst0 [u] B).
Proof.
  intros names domain_sort wf_domain codomain_sort wf_codomain binder domain codomain heads args
    base prefix new -> formed. cbn [lift].
  rw distr_lift_subst. cbn [map length].
  eapply conv_App; try eassumption.
  - exact (lift_typing_insert _ _ _ _ formed binder).
  - exact (domain _ _ _ eq_refl formed).
  - exact (comparison_insert_under_binder base prefix new (vass na sA A)
      _ _ _ formed binder codomain).
  - exact (heads _ _ _ eq_refl formed).
  - exact (args _ _ _ eq_refl formed).
Qed.


(** Instantiating a type closed over its supplied arguments commutes with
    inserting an ambient declaration. *)
Lemma lift_subst0_closed (prefix : context) values T :
  closedn #|values| T ->
  lift 1 #|prefix| (subst0 values T) = subst0 (map (lift 1 #|prefix|) values) T.
Proof.
  intros scoped. rw distr_lift_subst.
  assert (fixed : lift 1 (#|values| + #|prefix|) T = T).
  { apply lift_closed. apply (closedn_upwards T #|values|); [exact scoped|lia]. }
  now rw fixed.
Qed.

Lemma type_Ind_insert Γ ind u args mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  closedn_ctx 0 (ind_telescope mdecl idecl u) ->
  ctx_inst typing_insert_pred Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  typing_insert_pred Γ (tInd ind u args) (tSort (idecl.(ind_sort)@[u])).
Proof.
  intros declared valid closed arguments base prefix new -> formed. cbn [lift].
  eapply type_Ind; try eassumption.
  pose proof (ctx_inst_lift_transport typing_insert_pred typed _ _ _ _ 1 #|prefix|
    (fun _ _ step => step base prefix new eq_refl formed) arguments) as transported.
  assert (fixed : closedn_ctx 0 (List.rev (List.rev (ind_telescope mdecl idecl u)))) by now rw List.rev_involutive.
  now rw (lift_closed_telescope _ _ _ fixed) in transported.
Qed.

Lemma type_Construct_insert Γ ind i u args mdecl idecl cdecl :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  closedn_ctx 0 (cstr_telescope ind mdecl cdecl u) ->
  ctx_inst typing_insert_pred Γ args (List.rev (cstr_telescope ind mdecl cdecl u)) ->
  (forall cut, lift 1 cut (cstr_node_type ind mdecl cdecl u args) =
    cstr_node_type ind mdecl cdecl u (map (lift 1 cut) args)) ->
  typing_insert_pred Γ (tConstruct ind i u args) (cstr_node_type ind mdecl cdecl u args).
Proof.
  intros declared valid closed arguments type_lift base prefix new -> formed.
  rw type_lift. cbn [lift].
  eapply type_Construct; try eassumption.
  pose proof (ctx_inst_lift_transport typing_insert_pred typed _ _ _ _ 1 #|prefix|
    (fun _ _ step => step base prefix new eq_refl formed) arguments) as transported.
  assert (fixed : closedn_ctx 0 (List.rev (List.rev (cstr_telescope ind mdecl cdecl u)))) by now rw List.rev_involutive.
  now rw (lift_closed_telescope _ _ _ fixed) in transported.
Qed.

Lemma type_Elim_insert Γ ind u s mib idecl T q :
  declared_inductive Σ ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u -> wf_sort Σ s ->
  forallb (fun body => is_allowed_ind_elimination body.(ind_kelim) s) mib.(ind_bodies) = true ->
  PElimEliminators.generate_eliminator_type scheme Σ mib ind u s = Some T ->
  closedn 0 T ->
  typing_insert_pred Γ T (tSort q) ->
  typing_insert_pred Γ (tElim ind u s) T.
Proof.
  intros declared valid sorted allowed generated closed type_typed base prefix new -> formed.
  assert (fixed : lift 1 #|prefix| T = T).
  { apply lift_closed. apply (closedn_upwards T 0); [exact closed|lia]. }
  cbn [lift]. rw fixed. eapply type_Elim; try eassumption.
  now pose proof (type_typed base prefix new eq_refl formed) as moved; rw fixed in moved.
Qed.

Lemma lift_closed_global (prefix : context) T :
  closedn 0 T -> lift 1 #|prefix| T = T.
Proof.
  intros closed. apply lift_closed. apply (closedn_upwards T 0); [exact closed|lia].
Qed.

Lemma type_Const_insert Γ c u decl :
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  closedn 0 decl.(cst_type) ->
  typing_insert_pred Γ (tConst c u) (decl.(cst_type)@[u]).
Proof.
  intros declared valid closed base prefix new -> formed.
  assert (fixed : lift 1 #|prefix| (decl.(cst_type)@[u]) = decl.(cst_type)@[u]).
  { apply lift_closed_global. now rw closedn_subst_instance. }
  cbn [lift]. rw fixed. eapply type_Const; eassumption.
Qed.

Lemma cumul_Const_insert Γ c u u' decl :
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  closedn 0 decl.(cst_type) ->
  comparison_insert_pred Γ (tConst c u) (tConst c u') (decl.(cst_type)@[u]).
Proof.
  intros declared valid valid' instances closed base prefix new -> formed.
  assert (fixed : lift 1 #|prefix| (decl.(cst_type)@[u]) = decl.(cst_type)@[u]).
  { apply lift_closed_global. now rw closedn_subst_instance. }
  cbn [lift]. rw fixed. eapply conv_Const; eassumption.
Qed.

Lemma cumul_delta_insert Γ c decl body u :
  declared_constant Σ c decl ->
  decl.(cst_body) = Some body ->
  closedn 0 body ->
  closedn 0 decl.(cst_type) ->
  typing_insert_pred Γ (tConst c u) (decl.(cst_type)@[u]) ->
  comparison_insert_pred Γ (tConst c u) (body@[u]) (decl.(cst_type)@[u]).
Proof.
  intros declared body_at closed_body closed_type head base prefix new -> formed.
  specialize (head base prefix new eq_refl formed).
  assert (type_fixed : lift 1 #|prefix| (decl.(cst_type)@[u]) = decl.(cst_type)@[u]).
  { apply lift_closed_global. now rw closedn_subst_instance. }
  assert (body_fixed : lift 1 #|prefix| (body@[u]) = body@[u]).
  { apply lift_closed_global. now rw closedn_subst_instance. }
  cbn [lift] in *. rw type_fixed in head. rw type_fixed body_fixed.
  eapply conv_delta; eassumption.
Qed.

Lemma cumul_Ind_insert Γ ind u u' args args' mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  closedn_ctx 0 (ind_telescope mdecl idecl u) ->
  conv_ctx_inst (fun Δ => comparison_insert_pred Δ)
    Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
  comparison_insert_pred Γ (tInd ind u args) (tInd ind u' args')
    (tSort (idecl.(ind_sort)@[u])).
Proof.
  intros declared valid valid' instances closed arguments base prefix new -> formed. cbn [lift].
  eapply conv_Ind; try eassumption.
  pose proof (cumul_ctx_inst_lift_transport
    (fun Δ => comparison_insert_pred Δ) (fun Δ => compared Δ) _ _ _ _ _ 1 #|prefix|
    (fun _ _ _ step => step base prefix new eq_refl formed) arguments) as transported.
  assert (fixed : closedn_ctx 0 (List.rev (List.rev (ind_telescope mdecl idecl u))))
    by now rw List.rev_involutive.
  now rw (lift_closed_telescope _ _ _ fixed) in transported.
Qed.

Lemma cumul_Construct_insert Γ ind i u u' args args' mdecl idecl cdecl :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  closedn_ctx 0 (cstr_telescope ind mdecl cdecl u) ->
  conv_ctx_inst (fun Δ => comparison_insert_pred Δ)
    Γ args args' (List.rev (cstr_telescope ind mdecl cdecl u)) ->
  (forall cut, lift 1 cut (cstr_node_type ind mdecl cdecl u args) =
    cstr_node_type ind mdecl cdecl u (map (lift 1 cut) args)) ->
  comparison_insert_pred Γ (tConstruct ind i u args) (tConstruct ind i u' args')
    (cstr_node_type ind mdecl cdecl u args).
Proof.
  intros declared valid valid' instances closed arguments type_lift base prefix new -> formed.
  rw type_lift. cbn [lift]. eapply conv_Construct; try eassumption.
  pose proof (cumul_ctx_inst_lift_transport
    (fun Δ => comparison_insert_pred Δ) (fun Δ => compared Δ) _ _ _ _ _ 1 #|prefix|
    (fun _ _ _ step => step base prefix new eq_refl formed) arguments) as transported.
  assert (fixed : closedn_ctx 0 (List.rev (List.rev (cstr_telescope ind mdecl cdecl u))))
    by now rw List.rev_involutive.
  now rw (lift_closed_telescope _ _ _ fixed) in transported.
Qed.

Local Lemma map_prim_tag (f : term -> term) primitive :
  prim_val_tag (map_prim f primitive) = prim_val_tag primitive.
Proof. destruct primitive as [tag value]. destruct value; reflexivity. Qed.

Lemma lift_prim_type n k primitive cst :
  lift n k (prim_type primitive cst) = prim_type (map_prim (lift n k) primitive) cst.
Proof.
  destruct primitive as [tag primitive]. destruct primitive; reflexivity.
Qed.

Lemma primitive_typing_hyps_insert base prefix new primitive :
  local (lift_context 1 0 prefix ++ new :: base) ->
  primitive_typing_hyps (fun _ => typing_insert_pred) Σ (prefix ++ base) primitive ->
  primitive_typing_hyps (typing scheme)
    Σ (lift_context 1 0 prefix ++ new :: base) (map_prim (lift 1 #|prefix|) primitive).
Proof.
  intros formed bounded. destruct bounded; cbn; constructor; try assumption.
  - exact (hty base prefix new eq_refl formed).
  - exact (hdef base prefix new eq_refl formed).
  - apply All_map. eapply All_impl; [exact hvalue|].
    intros value transport. exact (transport base prefix new eq_refl formed).
Qed.

Lemma cumul_prims_insert base prefix new primitive primitive' :
  local (lift_context 1 0 prefix ++ new :: base) ->
  conv_prims (fun Γ => comparison_insert_pred Γ) (compare_universe Σ Conv)
    (prefix ++ base) primitive primitive' ->
  conv_prims (fun Γ => compared Γ) (compare_universe Σ Conv)
    (lift_context 1 0 prefix ++ new :: base)
    (map_prim (lift 1 #|prefix|) primitive) (map_prim (lift 1 #|prefix|) primitive').
Proof.
  intros formed bounded. destruct bounded; cbn; constructor; try assumption.
  - exact (c0 base prefix new eq_refl formed).
  - exact (c1 base prefix new eq_refl formed).
  - apply All2_map. eapply All2_impl; [exact a0|].
    intros value value' transport. exact (transport base prefix new eq_refl formed).
Qed.

Lemma type_Prim_insert Γ primitive prim_ty cdecl :
  primitive_constant Σ (prim_val_tag primitive) = Some prim_ty ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag primitive) cdecl ->
  primitive_typing_hyps (fun _ => typing_insert_pred) Σ Γ primitive ->
  typing_insert_pred Γ (tPrim primitive) (prim_type primitive prim_ty).
Proof.
  intros lookup declared invariants arguments base prefix new -> formed.
  rw lift_prim_type. cbn [lift]. eapply type_Prim.
  - exact formed.
  - now rw map_prim_tag.
  - exact declared.
  - now rw map_prim_tag.
  - now apply primitive_typing_hyps_insert.
Qed.

Lemma cumul_Prim_insert Γ primitive primitive' prim_ty cdecl :
  primitive_constant Σ (prim_val_tag primitive) = Some prim_ty ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag primitive) cdecl ->
  primitive_typing_hyps (fun _ => typing_insert_pred) Σ Γ primitive ->
  primitive_typing_hyps (fun _ => typing_insert_pred) Σ Γ primitive' ->
  conv_prims (fun Γ => comparison_insert_pred Γ) (compare_universe Σ Conv)
    Γ primitive primitive' ->
  comparison_insert_pred Γ (tPrim primitive) (tPrim primitive') (prim_type primitive prim_ty).
Proof.
  intros lookup declared invariants args args' compared_args base prefix new -> formed.
  rw lift_prim_type. cbn [lift]. eapply conv_Prim.
  - exact formed.
  - now rw map_prim_tag.
  - exact declared.
  - now rw map_prim_tag.
  - now apply primitive_typing_hyps_insert.
  - now apply primitive_typing_hyps_insert.
  - now apply cumul_prims_insert.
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
    assert (checked : ctx_inst (fun Γ t T => typed Γ t T × typing_insert_pred Γ t T) _ _ _) by
      (apply (@ctx_inst_conj_bounded cf scheme
        (fun _ => typing_insert_pred) Σ _ _ _ premise bound);
        [let subproof := fresh "subproof" in let smaller := fresh "smaller" in intros ? ? subproof smaller; now apply (ty _ _ _ subproof) | solve_size_bound]);
    apply (ctx_inst_impl _ _ _ _ _ checked); intros ? ? result; exact result.2
  end.

Local Ltac derive_primitive ty :=
  match goal with
  | premise : primitive_typing_hyps _ _ _ _ |- _ =>
    let checked := fresh "checked" in let bound := typing_bound ty in
    assert (checked : primitive_typing_hyps
      (fun env Γ t T => typing scheme env Γ t T ×
        typing_insert_pred Γ t T) Σ _ _) by
      (apply (@primitive_typing_hyps_conj_bounded cf scheme
        (fun _ => typing_insert_pred) Σ _ _ premise bound);
        [let subproof := fresh "subproof" in let smaller := fresh "smaller" in intros ? ? subproof smaller; now apply (ty _ _ _ subproof) | solve_size_bound]);
    destruct checked as [i|f|s|array universe hty hdef hvalue]; constructor; try assumption;
    [exact hty.2 | exact hdef.2 | eapply All_impl; [exact hvalue|intros value pair; exact pair.2]]
  end.

Local Ltac apply_typing_at_cut ty base prefix new formed :=
  match goal with
  | premise : typed _ _ _ |- _ =>
    exact (ty _ _ _ premise ltac:(solve_size_bound) base prefix new eq_refl formed)
  end.

Local Ltac apply_comparison_at_cut cm base prefix new formed :=
  match goal with
  | premise : compared _ _ _ _ |- _ =>
    exact (cm _ _ _ _ premise ltac:(solve_size_bound) base prefix new eq_refl formed)
  end.

Lemma typing_insert_step env Γ t T
    (derivation : typing scheme env Γ t T) :
  env = Σ ->
  (forall Γ t T (proof : typed Γ t T), ty_size proof < typing_size _ derivation ->
    typing_insert_pred Γ t T) ->
  (forall Γ t u A (proof : compared Γ t u A),
    cm_size proof < typing_size _ derivation -> comparison_insert_pred Γ t u A) ->
  typing_insert_pred Γ t T.
Proof.
  intros same ty cm. destruct derivation; subst; cbn [typing_size] in ty, cm; fold (@typing_size cf scheme) in ty, cm.
  - intros base prefix new -> formed. eapply type_Rel_insert; eassumption.
  - intros base prefix new -> formed. cbn [lift]. eapply type_Sort; eassumption.
  - apply type_Prod_insert; [derive_binder ty|derive_typing ty].
  - apply type_Lambda_insert; [derive_binder ty|derive_typing ty|derive_typing ty].
  - eapply type_LetIn_insert; [derive_binder ty|derive_typing ty|derive_typing ty].
  - apply type_App_insert; [derive_binder ty|derive_typing ty|derive_typing ty|derive_typing ty].
  - eapply type_Const_insert; try eassumption. eapply closed_constant_type; eassumption.
  - eapply type_Ind_insert; try eassumption.
    + eapply closed_inductive_telescope; eassumption.
    + derive_arguments ty.
  - exfalso. eapply no_constructor; eassumption.
  - eapply type_Elim_insert; try eassumption.
    + eapply closed_eliminator_type; eassumption.
    + derive_typing ty.
  - exfalso. lazymatch goal with projection : declared_projection _ _ _ _ _ _ |- _ =>
      eapply no_constructor; exact (proj1 projection) end.
  - eapply type_Prim_insert; try eassumption. derive_primitive ty.
  - eapply type_Cumul_insert; [derive_typing ty|derive_typing ty|derive_comparison cm].
  - intros base prefix new -> formed. cbn [lift].
    eapply type_Up; try eassumption. apply_typing_at_cut ty base prefix new formed.
  - intros base prefix new -> formed. cbn [lift].
    eapply type_Raise; try eassumption; apply_typing_at_cut ty base prefix new formed.
  - intros base prefix new -> formed. cbn [lift].
    eapply type_Lower; try eassumption; apply_typing_at_cut ty base prefix new formed.
  - intros base prefix new -> formed.
    rw lift_arity_up. cbn [lift].
    eapply type_UpA; try eassumption.
    + apply_typing_at_cut ty base prefix new formed.
    + apply_typing_at_cut ty base prefix new formed.
    + now rewrite lift_arity_concl.
    + change (arity_relevant (lift 1 #|prefix| (tProd na sA sB A B))).
      now rewrite lift_arity_relevant.
    + now match goal with
      | raised : typed _ (arity_up _ _) _ |- _ =>
        pose proof (ty _ _ _ raised ltac:(solve_size_bound) base prefix new eq_refl formed) as moved;
        rewrite lift_arity_up in moved
      end.
  - intros base prefix new -> formed. cbn [lift]. eapply type_Nat; eassumption.
Qed.

Local Lemma cumul_ctx_inst_second Γ args args' Δ :
  conv_ctx_inst
    (fun Γ t u T => compared Γ t u T × comparison_insert_pred Γ t u T)
    Γ args args' Δ ->
  conv_ctx_inst (fun Γ => comparison_insert_pred Γ) Γ args args' Δ.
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
      (fun Γ t u T => compared Γ t u T × comparison_insert_pred Γ t u T)
      _ _ _ _) by
      (apply (@cumul_ctx_inst_conj_bounded cf scheme
        comparison_insert_pred Σ _ _ _ _ premise bound);
        [intros ? ? ? ? ? smaller; eapply cm; exact smaller | solve_size_bound]);
    exact (cumul_ctx_inst_second _ _ _ _ checked)
  end.

Local Lemma cumul_prims_second Γ primitive primitive' :
  conv_prims (fun Γ t u T => compared Γ t u T × comparison_insert_pred Γ t u T)
    (compare_universe Σ Conv) Γ primitive primitive' ->
  conv_prims (fun Γ => comparison_insert_pred Γ) (compare_universe Σ Conv) Γ primitive primitive'.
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
      comparison_insert_pred Σ _ _ _ premise bound);
    [intros ? ? ? ? ? smaller; eapply cm; exact smaller | solve_size_bound]
  end.

(** The stored typing of a binder body supplies the binder judgment even
    when the conversion rule does not store it separately. *)
Local Ltac derive_body_binder ty body :=
  let bound := typing_bound ty in
  eapply (typing_binder_bounded scheme _ _ _ _ _ body typing_insert_pred bound);
  [exact ty|solve_size_bound].

Local Ltac insert_binder ty formed :=
  match goal with
  | binder : lift_typing0 (typed _) ?j |- _ =>
    eapply (lift_typing_insert _ _ _ j); [exact formed|derive_binder ty]
  end.

Local Ltac insert_body ty formed :=
  match goal with
  | body : typed (_ ,, ?decl) ?t ?T |- _ =>
    eapply (typing_insert_under_binder _ _ _ decl t T);
    [exact formed|first [derive_binder ty|derive_body_binder ty body]|derive_typing ty]
  end.

Lemma comparison_insert_step Γ t u T (derivation : compared Γ t u T) :
  (forall Γ t T (proof : typed Γ t T), ty_size proof < cm_size derivation ->
    typing_insert_pred Γ t T) ->
  (forall Γ t u A (proof : compared Γ t u A),
    cm_size proof < cm_size derivation -> comparison_insert_pred Γ t u A) ->
  comparison_insert_pred Γ t u T.
Proof.
  intros ty cm. destruct derivation.
  all: try (match goal with
    | relevance : is_irrelevant _ _ _ _ |- _ =>
      destruct relevance as [relevance_sort [sorted condition]]
    | relevance : is_relevant _ _ _ _ |- _ =>
      destruct relevance as [relevance_sort [sorted condition]]
    end).
  all: cbn [cumulSpec0_size] in ty, cm.
  - intros base prefix new -> formed. eapply conv_Trans; [exact formed|..];
      apply_comparison_at_cut cm base prefix new formed.
  - intros base prefix new -> formed. eapply conv_Sym.
    apply_comparison_at_cut cm base prefix new formed.
  - intros base prefix new -> formed. eapply conv_Refl.
    apply_typing_at_cut ty base prefix new formed.
  - intros base prefix new -> formed. eapply conv_Conv.
    + apply_comparison_at_cut cm base prefix new formed.
    + apply_typing_at_cut ty base prefix new formed.
    + apply_comparison_at_cut cm base prefix new formed.
  - eapply cumul_Ind_insert; try eassumption.
    + eapply closed_inductive_telescope; eassumption.
    + derive_compared_arguments cm.
  - exfalso. eapply no_constructor; eassumption.
  - intros base prefix new -> formed. cbn [lift]. eapply conv_Sort; eassumption.
  - eapply cumul_Const_insert; try eassumption. eapply closed_constant_type; eassumption.
  - eapply cumul_App_insert; try eassumption; try derive_binder ty; derive_comparison cm.
  - eapply cumul_Lambda_insert; try eassumption; try derive_binder ty; derive_comparison cm.
  - eapply cumul_Prod_insert; try eassumption; try derive_binder ty; derive_comparison cm.
  - eapply cumul_LetIn_insert; try eassumption; try derive_binder ty; derive_comparison cm.
  - exfalso. lazymatch goal with projection : declared_projection _ _ _ _ _ _ |- _ =>
      eapply no_constructor; exact (proj1 projection) end.
  - eapply cumul_Prim_insert; try eassumption; try derive_primitive ty.
    derive_compared_primitive cm.
  - eapply cumul_beta_insert; [derive_binder ty|derive_typing ty..].
  - eapply cumul_zeta_insert; [derive_binder ty|derive_typing ty|derive_typing ty].
  - intros base prefix new -> formed. eapply cumul_rel_insert; eassumption.
  - eapply cumul_delta_insert; try eassumption.
    + eapply closed_constant_body; eassumption.
    + eapply closed_constant_type; eassumption.
    + derive_typing ty.
  - exfalso. lazymatch goal with projection : declared_projection _ _ _ _ _ _ |- _ =>
      eapply no_constructor; exact (proj1 projection) end.
  - intros base prefix new -> formed. rw !lift_mkApps. cbn [PElimAst.lift map].
    eapply conv_quot_lift with
      (m1 := map_annot_k (PElimAst.lift 1) #|prefix| m1)
      (m2 := map_annot_k (PElimAst.lift 1) #|prefix| m2)
      (m3 := map_annot_k (PElimAst.lift 1) #|prefix| m3)
      (Tq := PElimAst.lift 1 #|prefix| Tq); try eassumption.
    + cbn. now rw e1 lift_mkApps.
    + cbn. now rw e2.
    + apply_typing_at_cut ty base prefix new formed.
    + exists relevance_sort. split; [apply_typing_at_cut ty base prefix new formed|exact condition].
    + pose proof (ty _ _ _ t0 ltac:(solve_size_bound) base prefix new eq_refl formed) as moved.
      now rw lift_mkApps in moved.
    + pose proof (ty _ _ _ t1 ltac:(solve_size_bound) base prefix new eq_refl formed) as moved.
      now rw lift_mkApps in moved.
  - intros base prefix new -> formed. rw !lift_mkApps. cbn [lift map].
    eapply conv_quot_ind with
      (m1 := map_annot_k (lift 1) #|prefix| m1)
      (m2 := map_annot_k (lift 1) #|prefix| m2)
      (m3 := map_annot_k (lift 1) #|prefix| m3)
      (Tq := lift 1 #|prefix| Tq); try eassumption.
    + cbn. now rw e1 lift_mkApps.
    + cbn. now rw e2.
    + apply_typing_at_cut ty base prefix new formed.
    + exists relevance_sort. split; [apply_typing_at_cut ty base prefix new formed|exact condition].
    + pose proof (ty _ _ _ t0 ltac:(solve_size_bound) base prefix new eq_refl formed) as moved.
      now rw lift_mkApps in moved.
    + pose proof (ty _ _ _ t1 ltac:(solve_size_bound) base prefix new eq_refl formed) as moved.
      now rw lift_mkApps in moved.
  - intros base prefix new -> formed. eapply conv_PI.
    + apply_typing_at_cut ty base prefix new formed.
    + apply_typing_at_cut ty base prefix new formed.
    + exists relevance_sort. split.
      * apply_typing_at_cut ty base prefix new formed.
      * exact condition.
  - eapply cumul_eta_fun_insert; [derive_binder ty|derive_typing ty|derive_typing ty|derive_typing ty|derive_comparison cm].
  - exfalso. eapply no_constructor; eassumption.
  - intros base prefix new -> formed. cbn [lift]. eapply conv_Elim; try eassumption;
      apply_typing_at_cut ty base prefix new formed.
  - exfalso. eapply no_constructor; eassumption.
  - intros base prefix new -> formed. cbn [lift].
    eapply conv_Raise; try eassumption; [apply_comparison_at_cut cm base prefix new formed
      |apply_typing_at_cut ty base prefix new formed].
  - intros base prefix new -> formed. cbn [lift].
    eapply conv_Lower; try eassumption; [apply_comparison_at_cut cm base prefix new formed
      |apply_typing_at_cut ty base prefix new formed].
  - intros base prefix new -> formed. cbn [lift].
    eapply conv_Up; try eassumption; apply_comparison_at_cut cm base prefix new formed.
  - intros base prefix new -> formed. cbn [lift].
    eapply conv_up_refl; try eassumption; apply_typing_at_cut ty base prefix new formed.
  - intros base prefix new -> formed. cbn [lift].
    eapply conv_up_up; try eassumption; apply_typing_at_cut ty base prefix new formed.
  - intros base prefix new -> formed. cbn [lift].
    eapply conv_up_Prod; try eassumption.
    + insert_binder ty formed.
    + insert_body ty formed.
  - intros base prefix new -> formed. cbn [lift].
    eapply conv_up_dom; try eassumption.
    + insert_binder ty formed.
    + insert_body ty formed.
    + insert_body ty formed.
  - intros base prefix new -> formed. rw lift_arity_up. cbn [lift].
    eapply conv_UpA; try eassumption; try apply_comparison_at_cut cm base prefix new formed.
    all: match goal with
      | premise : typed _ (tUpA _ _ _) (arity_up _ _) |- _ =>
        let moved := fresh "moved" in
        pose proof (ty _ _ _ premise ltac:(solve_size_bound) base prefix new eq_refl formed) as moved;
        rewrite lift_arity_up in moved;
        exact moved
      end.
  - intros base prefix new -> formed.
    rw lift_up_at. cbn [lift].
    rw !distr_lift_subst. cbn [map length].
    eapply conv_upA_beta; try eassumption; try apply_typing_at_cut ty base prefix new formed.
    + insert_binder ty formed.
    + insert_body ty formed.
    + now rewrite lift_arity_concl.
    + match goal with
      | premise : typed _ (up_at _ _ _) _ |- _ =>
        let moved := fresh "moved" in
        pose proof (ty _ _ _ premise ltac:(solve_size_bound) base prefix new eq_refl formed) as moved;
        now rewrite lift_up_at !distr_lift_subst in moved
      end.
  - intros base prefix new -> formed. cbn [lift].
    eapply conv_up_Ind; try eassumption.
    + match goal with
      | |- ctx_inst _ _ _ (List.rev (ind_telescope ?md ?body ?instance)) =>
        assert (fixed : closedn_ctx 0 (List.rev (List.rev (ind_telescope md body instance))))
          by (rw List.rev_involutive; eapply closed_inductive_telescope; eassumption);
        rewrite <- (lift_closed_telescope 1 #|prefix| _ fixed);
        eapply ctx_inst_lift_transport with (P := typing_insert_pred);
        [intros ? ? step; exact (step base prefix new eq_refl formed)|derive_arguments ty]
      end.
    + match goal with
      | |- ctx_inst _ _ _ (List.rev (ind_telescope ?md ?body ?instance)) =>
        assert (fixed : closedn_ctx 0 (List.rev (List.rev (ind_telescope md body instance))))
          by (rw List.rev_involutive; eapply closed_inductive_telescope; eassumption);
        rewrite <- (lift_closed_telescope 1 #|prefix| _ fixed);
        eapply ctx_inst_lift_transport with (P := typing_insert_pred);
        [intros ? ? step; exact (step base prefix new eq_refl formed)|derive_arguments ty]
      end.
    + apply All2_map. eapply All2_impl; [eassumption|].
      intros ? ? shape. destruct shape; constructor.
  - exfalso. eapply no_constructor; eassumption.
  - intros base prefix new -> formed. cbn [lift]. rw lift_nat_literal_view.
    eapply conv_nat_view.
    + apply_typing_at_cut ty base prefix new formed.
    + match goal with
      | premise : typed _ (nat_literal_view _ _) _ |- _ =>
        let moved := fresh "moved" in
        pose proof (ty _ _ _ premise ltac:(solve_size_bound) base prefix new eq_refl formed) as moved;
        now rewrite lift_nat_literal_view in moved
      end.
  - intros base prefix new -> formed.
    assert (selected : nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl)
      by (unfold declared_inductive in *; tauto).
    assert (law : motive_arguments ind mib idecl u (map (lift 1 #|prefix|) params) =
      lift_context 1 #|prefix| (motive_arguments ind mib idecl u params))
      by (apply motive_arguments_lift; assumption).
    rewrite !lift_empty_case_application //.
    eapply conv_eliminator_motive_up; try eassumption.
    all: try solve [now rw length_map | now rw law lift_context_length].
    all: multimatch goal with
      | typed_app : typed _ (empty_case_application _ _ _ _ _ _ _ _ _ _) _ |- _ =>
        let moved := fresh "moved" in
        pose proof (ty _ _ _ typed_app ltac:(solve_size_bound) base prefix new eq_refl formed) as moved;
        rewrite (lift_empty_case_application _ _ _ _ _ _ _ _ _ _ _ _ selected) // in moved; exact moved
      end.
Qed.

Lemma typing_comparison_insert :
  (forall Γ t T, typed Γ t T -> typing_insert_pred Γ t T) ×
  (forall Γ t u T, compared Γ t u T -> comparison_insert_pred Γ t u T).
Proof.
  eapply typing_cumulSpec0_size_ind.
  - intros Γ t T derivation. apply (typing_insert_step Σ Γ t T derivation eq_refl).
  - exact comparison_insert_step.
Qed.

End ConstructorFree.

End Weakening.

(** Iterating singleton insertion at the newest end weakens a judgment by a
    whole formed prefix. *)
Lemma typing_lift_prefix {cf : checker_flags} scheme Σ :
  (forall Γ t T,
    typing scheme Σ Γ t T ->
    typing_insert_pred scheme (Σ := Σ) Γ t T) ->
  forall base prefix t T,
    All_local_env (lift_typing1 (typing scheme Σ))
      (prefix ++ base) ->
    typing scheme Σ base t T ->
    typing scheme Σ (prefix ++ base)
      (lift0 #|prefix| t) (lift0 #|prefix| T).
Proof.
  intros insert base prefix. induction prefix as [|binder prefix weaken]; intros t T formed typed.
  - now rw !lift_zero.
  - pose proof (All_local_env_tip formed) as [tail _].
    pose proof (weaken t T tail typed) as lifted.
    pose proof (insert _ _ _ lifted (prefix ++ base) [] binder eq_refl formed) as moved.
    cbn -[lift] in moved.
    rw !(simpl_lift _ #|prefix| 0 1 0 ltac:(lia) ltac:(lia)) in moved.
    exact moved.
Qed.

Lemma lift_context_same_cut n m k Δ :
  lift_context m k (lift_context n k Δ) = lift_context (m + n) k Δ.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih]; [reflexivity|..].
  all: rw !lift_context_cons lift_context_length ih.
  all: unfold lift_decl, map_decl; cbn.
  all: now rw !(simpl_lift _ n (#|Δ| + k) m (#|Δ| + k) ltac:(lia) ltac:(lia)).
Qed.

Lemma lift_context_zero k Δ : lift_context 0 k Δ = Δ.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; [reflexivity|..].
  all: rw lift_context_cons ih; unfold lift_decl, map_decl; cbn; now rw !lift_zero.
Qed.

(** Insert all declarations of a formed telescope below an existing prefix. *)
Lemma wf_local_insert_context {cf : checker_flags} scheme Σ :
  (forall Γ t T,
    typing scheme Σ Γ t T ->
    typing_insert_pred scheme (Σ := Σ) Γ t T) ->
  forall base prefix added,
    All_local_env (lift_typing1 (typing scheme Σ))
      (prefix ++ base) ->
    All_local_env (lift_typing1 (typing scheme Σ))
      (added ++ base) ->
    All_local_env (lift_typing1 (typing scheme Σ))
      (lift_context #|added| 0 prefix ++ added ++ base).
Proof.
  intros insert base prefix added. induction added as [|binder added ih]; intros source extended.
  - cbn [length app]. now rw lift_context_zero.
  - destruct (All_local_env_tip extended) as [tail _].
    specialize (ih source tail).

    pose proof (@All_local_env_app_inv _ (added ++ base) (lift_context #|added| 0 prefix) ih).2 as at_prefix.
    assert (smaller : All_local_rel
      (lift_typing1 (typing_insert_pred scheme (Σ := Σ)))
      (added ++ base) (lift_context #|added| 0 prefix)).
    { apply (All_local_env_impl _ _ _ at_prefix). intros Γ j checked.
      eapply lift_typing_impl; [exact checked|]. intros t T derivation. exact (insert _ _ _ derivation). }
    pose proof (wf_local_insert scheme _ _ _ extended smaller) as moved.
    now rw lift_context_same_cut in moved.
Qed.

(** Insert a whole formed context, lifting both the term and its type at the
    same cutoff as the local declarations above the insertion. *)
Lemma typing_insert_context {cf : checker_flags} scheme Σ :
  (forall Γ t T,
    typing scheme Σ Γ t T ->
    typing_insert_pred scheme (Σ := Σ) Γ t T) ->
  forall base prefix added t T,
    typing scheme Σ (prefix ++ base) t T ->
    All_local_env (lift_typing1 (typing scheme Σ)) (added ++ base) ->
    typing scheme Σ
      (lift_context #|added| 0 prefix ++ added ++ base)
      (lift #|added| #|prefix| t) (lift #|added| #|prefix| T).
Proof.
  intros insert base prefix added. induction added as [|binder added ih]; intros t T typed extended.
  - cbn [length app]. rw !lift_zero.
    now rw lift_context_zero.
  - destruct (All_local_env_tip extended) as [tail _].
    pose proof (ih t T typed tail) as moved.
    pose proof (typing_wf_local _ _ _ _ _ typed) as source.
    pose proof (wf_local_insert_context scheme Σ insert base prefix (binder :: added)
      source extended) as destination.
    rw -(lift_context_same_cut #|added| 1 0 prefix) in destination.
    pose proof (insert _ _ _ moved (added ++ base) (lift_context #|added| 0 prefix)
      binder eq_refl destination) as transported.
    rw lift_context_same_cut lift_context_length in transported.
    rw !(simpl_lift _ #|added| #|prefix| 1 #|prefix| ltac:(lia) ltac:(lia)) in transported.
    exact transported.
Qed.

Lemma lift_context_after_lift n m k i Δ :
  k <= i -> i <= k + n ->
  lift_context m i (lift_context n k Δ) = lift_context (m + n) k Δ.
Proof.
  intros below above.
  induction Δ as [|[na [b|] A s] Δ ih]; [reflexivity|..].
  all: rw !lift_context_cons lift_context_length ih.
  all: unfold lift_decl, map_decl; cbn.
  all: now rw !(simpl_lift _ n (#|Δ| + k) m (#|Δ| + i) ltac:(lia) ltac:(lia)).
Qed.

(** Move an existing self-instantiation past declarations inserted before its
    scope. Its argument variables are below the insertion cutoff. *)
Lemma ctx_inst_self_insert {cf : checker_flags} scheme Σ :
  (forall Γ t T,
    typing scheme Σ Γ t T ->
    typing_insert_pred scheme (Σ := Σ) Γ t T) ->
  forall base prefix added,
    All_local_env (lift_typing1 (typing scheme Σ)) (added ++ base) ->
    ctx_inst (typing scheme Σ) (prefix ++ base)
      (to_extended_list prefix) (List.rev (lift_context #|prefix| 0 prefix)) ->
    ctx_inst (typing scheme Σ)
      (lift_context #|added| 0 prefix ++ added ++ base)
      (to_extended_list prefix) (List.rev (lift_context (#|added| + #|prefix|) 0 prefix)).
Proof.
  intros insert base prefix added local_added original.
  pose proof (ctx_inst_lift_transport (typing scheme Σ)
    (typing scheme Σ)
    _ _ _ _ #|added| #|prefix|
    (fun t T typed => typing_insert_context scheme Σ insert base prefix added t T typed local_added)
    original) as moved.
  assert (arguments_fixed : map (lift #|added| #|prefix|) (to_extended_list prefix) =
    to_extended_list prefix).
  { transitivity (map (@id term) (to_extended_list prefix)).
    - apply map_ext_in. intros argument member.
      pose proof (to_extended_list_lift_above prefix) as indices.
      rewrite Forall_forall in indices.
      destruct (indices argument member) as [i [-> within]].
      cbn [lift id]. now rw (proj2 (Nat.leb_gt _ _) within).
    - apply map_id. }
  rw arguments_fixed in moved.
  assert (telescope_eq : lift_telescope #|added| #|prefix| (List.rev (lift_context #|prefix| 0 prefix)) =
    List.rev (lift_context (#|added| + #|prefix|) 0 prefix)).
  { apply rev_inj. rw rev_lift_telescope !List.rev_involutive.
    apply lift_context_after_lift; lia. }
  now rw telescope_eq in moved.
Qed.
