(* Distributed under the terms of the MIT license. *)

From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICTyping.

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
