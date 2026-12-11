(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICWeakeningEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
(** * Lemmas about PCUIC that the model uses

    Upstream removed these from the PCUIC theories as unused there; the
    statements and proofs are those it had. *)

Lemma eq_valuation v v'
      (H1 : forall s, valuation_mono v s = valuation_mono v' s)
      (H2 : forall n, valuation_poly v n = valuation_poly v' n)
  : forall u : sort, Sort.to_csort v u = Sort.to_csort v' u.
Proof.
  intros [| | u]; cbnr. f_equal.
  assert (He : forall e : LevelExpr.t, val v e = val v' e). {
    intros [[] b]; cbnr; rw ?H1 ?H2; reflexivity. }
  eapply val_eq_levels_alg. 2:{ reflexivity. }
  intros l _. specialize (He (l, 0)). now cbn in He.
Qed.

Lemma subst_instance_sort_val' u l v
  : Sort.to_csort v (subst_instance_sort u l) = Sort.to_csort (subst_instance_valuation u v) l.
Proof.
  now apply subst_instance_sort_val.
Qed.

Lemma satisfies_subst_instance {cf : checker_flags} φ φ' u :
  valid_constraints φ' (subst_instance_cstrs u φ) ->
  forall v, satisfies v φ' ->
       satisfies (subst_instance_valuation u v) φ.
Proof.
  intros HH v Hv.
  unfold valid_constraints, valid_constraints0 in HH.
  apply satisfies_subst_instance_ctr; rdest; eauto with univ_subst.
Qed.

Lemma lift_mkApps n k t l :
  lift n k (mkApps t l) = mkApps (lift n k t) (map (map_annot_k (lift n) k) l).
Proof.
  revert n k t; induction l; intros n k t. 1: auto.
  simpl. rw (IHl n k (mkApp a t)). reflexivity.
Qed.

Lemma declared_cstr_levels_sub l l' c :
  LevelSet.Subset l l' ->
  declared_univ_cstr_levels l c -> declared_univ_cstr_levels l' c.
Proof.
  intros sub; unfold declared_univ_cstr_levels.
  destruct c as [[l1 eq] l2]. firstorder.
Qed.

Lemma on_udecl_on_udecl_prop (Σ : global_env) ctx :
  on_udecl Σ.(universes) (Polymorphic_ctx ctx) -> on_udecl_prop Σ (Polymorphic_ctx ctx).
Proof.
  intros [? [? ?]]. red.
  intros x hin. specialize (H0 x hin).
  eapply declared_cstr_levels_sub; tea.
  intros x' hin'.
  eapply LevelSet.union_spec. apply LevelSet.union_spec in hin'.
  intuition auto.
Qed.

Section InstanceValuation.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}.

Lemma instance_valuation_satisfies (Σ Σ0 : global_env) φ univs u v :
  wf Σ0 -> Σ0.(universes) = Σ.(universes) -> on_udecl Σ.(universes) univs ->
  consistent_instance_ext (Σ, φ) univs u ->
  satisfies v (global_ext_constraints (Σ, φ)) ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ, univs)).
Proof.
  destruct Σ as [univs0 decls retro], Σ0 as [univs1 decls0 retro0]; cbn.
  intros wfΣ -> hud hu hv.
  change (satisfies (subst_instance_valuation u v)
            (global_ext_constraints (mk_global_env univs0 decls0 retro0, univs))).
  eapply satisfies_subst_instance; [|exact hv].
  eapply (consistent_instance_valid_constraints (positivity_stable := pst)
    (mk_global_env univs0 decls0 retro0)); [|exact hu].
  split; [exact wfΣ|].
  destruct univs as [|ctx]; [intros x hx; cbn in hx; clear -hx; ucsets|].
  now apply on_udecl_on_udecl_prop.
Qed.
End InstanceValuation.
