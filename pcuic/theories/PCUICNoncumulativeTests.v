(* Distributed under the terms of the MIT license. *)

From MetaRocq.Common Require Import config Universes UnivConstraintType.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICCumulativitySpec PCUICTyping.
From Stdlib Require Import List.
Import ListNotations.

Section Noncumulative.
Context {gc : GuardChecker} {Σ : global_env_ext} {Γ : context}.

Example noncumulative_prop_sort s :
  All_local_env_c (@typing prop_noncumulative_checker_flags gc Σ) Γ ->
  @wf_sort prop_noncumulative_checker_flags Σ s ->
  @typing prop_noncumulative_checker_flags gc Σ Γ (tSort s) (tSort (Sort.super s)).
Proof. apply type_Sort. Qed.

Example noncumulative_sprop_sort s :
  All_local_env_c (@typing sprop_noncumulative_checker_flags gc Σ) Γ ->
  @wf_sort sprop_noncumulative_checker_flags Σ s ->
  @typing sprop_noncumulative_checker_flags gc Σ Γ (tSort s) (tSort (Sort.super s)).
Proof. apply type_Sort. Qed.

Example noncumulative_rejects_lift s s' A T :
  @typing prop_noncumulative_checker_flags gc Σ Γ (tUp s s' A) T -> False.
Proof. intros typed. discriminate (typing_tUp_cumulative typed). Qed.

Example noncumulative_rejects_reflexive_lift s A T :
  @typing sprop_noncumulative_checker_flags gc Σ Γ (tUp s s A) T -> False.
Proof. intros typed. discriminate (typing_tUp_cumulative typed). Qed.

Example noncumulative_rejects_arity_lift T s' f A :
  @typing sprop_noncumulative_checker_flags gc Σ Γ (tUpA T s' f) A -> False.
Proof. intros typed. discriminate (typing_tUpA_cumulative typed). Qed.
Example cumulative_default_accepts_lift s A :
  @typing prop_checker_flags gc Σ Γ A (tSort s) ->
  @wf_sort prop_checker_flags Σ s ->
  @typing prop_checker_flags gc Σ Γ (tUp s s A) (tSort s).
Proof.
  intros typed sorted.
  apply type_Up; [reflexivity|exact typed|exact sorted|reflexivity].
Qed.

End Noncumulative.

Section FixResultSorts.

Context (Σ : global_env_ext) (na : aname).
Let product sb B := tProd na Sort.type0 sb (tRel 0) B.

Local Definition member r ty : def sort term :=
  {| dname := na; dtype := ty; dsort := Sort.type1; dbody := tRel 0; rarg := r |}.

Local Definition first := member 0 (product Sort.sProp (tRel 0)).
Local Definition with_let :=
  member 1 (product Sort.sProp
    (tLetIn na Sort.type0 (tRel 0) (tRel 1) (product Sort.sProp (tRel 0)) (tSort Sort.sProp))).
Local Definition different := member 0 (product Sort.type0 (tRel 0)).

Example common_result_sort_counts_products_only :
  common_fix_result_sort Σ [first; with_let].
Proof.
  exists Sort.sProp. apply Forall_forall. intros d member_of_block.
  destruct member_of_block as [<-|[<-|[]]];
    exists Sort.sProp; split; [reflexivity|exact I|reflexivity|exact I].
Qed.

Example noncumulative_fix_disallows_mixed_result_sorts :
  ~ @wf_fixpoint_typing prop_noncumulative_checker_flags Σ [first; different].
Proof.
  intros [_ agreement]. destruct (agreement eq_refl) as [s sorts].
  destruct (Forall_inv sorts) as [r [read eqr]].
  destruct (Forall_inv (Forall_inv_tail sorts)) as [r' [read' eqr']].
  change (Some Sort.sProp = Some r) in read.
  change (Some Sort.type0 = Some r') in read'.
  injection read as <-. injection read' as <-.
  destruct s; simpl in eqr, eqr'; contradiction.
Qed.

Example cumulative_fix_retains_structural_check :
  wf_fixpoint Σ [first; different] = true ->
  @wf_fixpoint_typing prop_checker_flags Σ [first; different].
Proof. intro shape. split; [exact shape|discriminate]. Qed.

Local Definition level_i := Universe.make (LevelExpr.make (Level.lvar 0)).
Local Definition level_j := Universe.make (LevelExpr.make (Level.lvar 1)).
Local Definition equated_levels : global_env_ext :=
  (empty_global_env, Polymorphic_ctx ([nAnon; nAnon],
    UnivConstraintSet.singleton (level_i, ConstraintType.Eq, level_j))).

Example common_result_sort_uses_local_constraints :
  common_fix_result_sort equated_levels
    [member 0 (product (Sort.sType level_i) (tRel 0));
     member 0 (product (Sort.sType level_j) (tRel 0))].
Proof.
  exists (Sort.sType level_j).
  constructor; [|constructor; [|constructor]].
  - exists (Sort.sType level_i). split; [reflexivity|].
    intros v sat.
    pose proof (sat (level_i, ConstraintType.Eq, level_j)) as allowed.
    specialize (allowed ltac:(apply UnivConstraintSet.union_spec; left;
      apply UnivConstraintSet.singleton_spec; reflexivity)).
    inversion allowed. assumption.
  - exists (Sort.sType level_j). split; [reflexivity|].
    intros v sat. reflexivity.
Qed.

End FixResultSorts.
