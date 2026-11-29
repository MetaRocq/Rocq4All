(* Distributed under the terms of the MIT license. *)
(** Small derivations for parameterized eliminator heads and applications. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PElim Require Import PElimTyping.
Import PElimEnvTyping PElimLookup.

Section Derivations.
  Context {cf : checker_flags}.
  Context (scheme : PElimEliminators.induction_hypothesis_scheme).

  (** Successful type generation types a bare head, without arguments. *)
  Example bare_eliminator Σ Γ ind u s mib idecl T q :
    All_local_env (lift_typing1 (typing scheme Σ)) Γ ->
    declared_inductive Σ ind mib idecl ->
    consistent_instance_ext Σ mib.(ind_universes) u ->
    wf_sort Σ s ->
    forallb (fun body => is_allowed_ind_elimination body.(ind_kelim) s) mib.(ind_bodies) = true ->
    PElimEliminators.generate_eliminator_type scheme Σ mib ind u s = Some T ->
    typing scheme Σ Γ T (tSort q) ->
    typing scheme Σ Γ (tElim ind u s) T.
  Proof. intros. eapply type_Elim; eassumption. Qed.

  (** One ordinary application is enough to express a partial eliminator. *)
  Example partially_applied_eliminator Σ Γ ind u s mib idecl na A B sA sB arg q :
    All_local_env (lift_typing1 (typing scheme Σ)) Γ ->
    declared_inductive Σ ind mib idecl ->
    consistent_instance_ext Σ mib.(ind_universes) u ->
    wf_sort Σ s ->
    forallb (fun body => is_allowed_ind_elimination body.(ind_kelim) s) mib.(ind_bodies) = true ->
    PElimEliminators.generate_eliminator_type scheme Σ mib ind u s = Some (tProd na sA sB A B) ->
    typing scheme Σ Γ (tProd na sA sB A B) (tSort q) ->
    lift_typing (typing scheme) Σ Γ (j_vass_s na A sA) ->
    typing scheme Σ (Γ ,, vass na sA A) B (tSort sB) ->
    typing scheme Σ Γ arg A ->
    typing scheme Σ Γ
      (tApp na sA sB A B (tElim ind u s) arg) (subst1 arg 0 B).
  Proof.
    intros formed declared instance target allowed generated sorted domain codomain argument.
    eapply type_App.
    - exact domain.
    - exact codomain.
    - eapply type_Elim; eassumption.
    - exact argument.
  Qed.

  (** A generated eliminator reduct gives a typed conversion. *)
  Example eliminator_constructor_conversion (Σ : global_env_ext) (Γ : context) ind u s prefix argument
      k ctor_u ctor_args mib idecl cdecl rhs T :
    declared_constructor Σ (ind, k) mib idecl cdecl ->
    argument.(aa_arg) = tConstruct ind k ctor_u ctor_args ->
    PElimEliminatorComputation.generate_eliminator_reduct scheme Σ ind u s (prefix ++ [argument]) = Some rhs ->
    typing scheme Σ Γ
      (mkApps (tElim ind u s) (prefix ++ [argument])) T ->
    typing scheme Σ Γ rhs T ->
    convSpec0 scheme (typing scheme) Σ Γ
      (mkApps (tElim ind u s) (prefix ++ [argument])) rhs T.
  Proof. intros. eapply conv_eliminator; eassumption. Qed.
  (** A function-valued constructor result can receive a further argument.
      The eliminator equation is reused as the head premise of ordinary
      application congruence; no additional eliminator computation is needed. *)
  Example eliminator_conversion_under_application (Σ : global_env_ext) (Γ : context) ind u s prefix argument
      k ctor_u ctor_args mib idecl cdecl rhs na A B sA sB a :
    declared_constructor Σ (ind, k) mib idecl cdecl ->
    argument.(aa_arg) = tConstruct ind k ctor_u ctor_args ->
    PElimEliminatorComputation.generate_eliminator_reduct scheme Σ ind u s (prefix ++ [argument]) = Some rhs ->
    typing scheme Σ Γ
      (mkApps (tElim ind u s) (prefix ++ [argument])) (tProd na sA sB A B) ->
    typing scheme Σ Γ rhs (tProd na sA sB A B) ->
    compare_sort Σ Conv sA sA -> wf_sort Σ sA ->
    compare_sort Σ Conv sB sB -> wf_sort Σ sB ->
    lift_typing (typing scheme) Σ Γ (j_vass_s na A sA) ->
    typing scheme Σ Γ A (tSort sA) ->
    typing scheme Σ (Γ ,, vass na sA A) B (tSort sB) ->
    typing scheme Σ Γ a A ->
    convSpec0 scheme (typing scheme) Σ Γ
      (tApp na sA sB A B (mkApps (tElim ind u s) (prefix ++ [argument])) a)
      (tApp na sA sB A B rhs a) (subst1 a 0 B).
  Proof.
    intros declared constructor computed redex_typed rhs_typed
      domain_sort domain_wf codomain_sort codomain_wf domain
      domain_typed codomain_typed argument_typed.
    eapply conv_App.
    - reflexivity.
    - exact domain_sort.
    - exact domain_wf.
    - exact codomain_sort.
    - exact codomain_wf.
    - exact domain.
    - apply conv_Refl. exact domain_typed.
    - apply conv_Refl. exact codomain_typed.
    - eapply eliminator_constructor_conversion; eassumption.
    - apply conv_Refl. exact argument_typed.
  Qed.
End Derivations.
