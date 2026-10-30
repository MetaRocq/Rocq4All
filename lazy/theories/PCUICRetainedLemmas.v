(* Distributed under the terms of the MIT license. *)
(** Lemmas of the inherited PCUIC files that unified-import removed as unused
    (d112c5c3c, "Remove unused lemmas from the inherited PCUIC files") and that
    lazy/ uses ([ValueDriverSoundC], [ValueDriverSoundD]).  Statements and
    proofs are copied verbatim from b3da157c7 (PCUICLiftSubst, PCUICClosed,
    PCUICClosedTyp; there [Σ : global_env_ext] came from the file's
    [Implicit Types], here it is explicit). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed
  PCUICTyping.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

(** A spine is a list of ANNOTATIONS, so lifting it moves each annotation with
    [map_annot_k]: the codomain of an application node lives under one binder
    while its domain and its argument do not. *)
Lemma lift_mkApps n k t l :
  lift n k (mkApps t l) = mkApps (lift n k t) (map (map_annot_k (lift n) k) l).
Proof.
  revert n k t; induction l; intros n k t. auto.
  simpl. rw (IHl n k (mkApp a t)). reflexivity.
Qed.

Lemma subst_context_comm s s' Γ :
  subst_context s 0 (subst_context s' 0 Γ) =
  subst_context (map (subst s 0) s' ++ s) 0 Γ.
Proof.
  intros.
  rw !subst_context_alt !mapi_compose.
  apply mapi_ext => i x.
  destruct x as [na [b|] ty] => //.
  - rw /subst_decl /map_decl /=; f_equal.
    + rw !mapi_length. f_equal. rw {2}Nat.add_0_r.
      rw subst_app_simpl.
      rw distr_subst_rec. rw Nat.add_0_r; f_equal; try lia.
      rw length_map. f_equal; lia.
    + rw mapi_length.
      rw subst_app_simpl.
      rw {2}Nat.add_0_r.
      rw distr_subst_rec. rw Nat.add_0_r; f_equal; try lia.
      rw length_map. f_equal; lia.
  - rw /subst_decl /map_decl /=; f_equal.
    rw !mapi_length. rw {2}Nat.add_0_r.
    rw subst_app_simpl.
    rw distr_subst_rec. rw Nat.add_0_r; f_equal; try lia.
    rw length_map. f_equal. lia.
Qed.

Lemma closedn_smash_context (Γ : context) n :
  closedn_ctx n Γ ->
  closedn_ctx n (smash_context [] Γ).
Proof.
  intros.
  epose proof (closed_smash_context_unfold n Γ).
  apply closedn_ctx_spec. rw -(Nat.add_0_r n). apply Alli_shiftn, X.
  apply closedn_ctx_spec in H. rw -(Nat.add_0_r n) in H.
  now apply (Alli_shiftn_inv 0 _ n) in H.
Qed.

Lemma declared_inductive_closed_params_inst {cf:checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {mdecl ind idecl} {wfΣ : wf Σ} {u} :
  declared_inductive Σ ind mdecl idecl ->
  closed_ctx (subst_instance u mdecl.(ind_params)).
Proof.
  intros h.
  rw closedn_subst_instance_context.
  now apply (declared_inductive_closed_params h).
Qed.
