(* Distributed under the terms of the MIT license. *)
(** Compiled specialization views meet the existing model's positivity and
    telescope interfaces. The remaining task is to derive these views and
    their typing from source declarations, not to posit semantic monotonicity. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelRecursive NestedMutualSyntax.
Module ModelNestedSyntax (Import Z : IZFU).
Module Import M := ModelRecursive.ModelRecursive Z.
Set Default Goal Selector "!".

Lemma specialized_field_model_positive source target md originals (Σ : global_env_ext) Γ view :
 nested_field_valid source target md originals Γ view ->
 mpos_arg target md Γ (nested_field_target target (abstract_ind_instance md) originals view).
Proof.
 intro valid. apply (mpos_of_positive (Σ := Σ)).
 - eapply nested_field_target_positive; exact valid.
 - eapply nested_field_target_plain; exact valid.
Qed.

Theorem specialized_field_interpretation_monotone source target md originals (Σ : global_env_ext) Γ view
 (valid : nested_field_valid source target md originals Γ view) g bound R R' :
 fam_le R R' -> forall v env,
 interp (gfam g target bound R) v env (nested_field_target target (abstract_ind_instance md) originals view) ⊂
 interp (gfam g target bound R') v env (nested_field_target target (abstract_ind_instance md) originals view).
Proof.
 intro included. eapply pos_arg_mono; [|exact included].
 exact (specialized_field_model_positive source target md originals Σ Γ view valid).
Qed.

Theorem specialized_constructor_model_telescope source target md originals (Σ : global_env_ext) Γ result view :
 nested_constructor_valid source target md originals Γ view ->
 postel target md result (nested_constructor_fields target (abstract_ind_instance md) originals view)
   (tInd (mkInd target result) (abstract_ind_instance md) (nested_constructor_result view)).
Proof.
 induction 1 as [Γ args retained | Γ na sA sB field rest field_ok rest_ok IH]; cbn.
 - eapply (pt_nil target md result Σ Γ).
   intros ind u actuals same. inversion same; subst.
   eapply All_impl; [eassumption|]. intros t ht. exact (nested_retained_target source target Γ t ht).
 - eapply pt_ass; [reflexivity| |exact IH].
   exact (specialized_field_model_positive source target md originals Σ Γ field field_ok).
Qed.
End ModelNestedSyntax.
