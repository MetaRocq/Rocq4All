(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICAst PCUICTyping PCUICWfUniverses PCUICPrimitiveFree.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelTelescope
  ModelInductive ModelQuot ModelPCUICLemmas ModelSound.
From MetaRocq.Recursion.Specification Require Import ModelPositivitySpecification
  ModelGuardSpecification.

(** Soundness over semantic contracts, independently of the implementations
    used to construct the carriers or to accept recursive definitions. *)
Module ModelSemanticSound (Import Z : IZFU) (C : ChoiceOp Z).
Module Guard := ModelGuardSpecification.GuardModelSpecification Z C.
Include ModelSound.ModelSound Z.
Module Positivity := Guard.Positivity.
Module Environment := Positivity.Environment.
Export Guard.
Import L.

Section Conditions.
Context {cf : checker_flags} {gc : GuardChecker}.
Context {pc : PositivityCriterion} {pst : @PositivityStable pc}.
Context (operations : InductiveModelOperations).
Context {guard_model : GuardModelSpecification gc pc operations}.

Definition genv_of := Environment.genv_of_with operations.

Record env_model (Σ : global_env) : Type := {
  em_wfm : forall c cb, declared_constant Σ c cb ->
    wfm (declared_name Σ) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name Σ) 0 b;
  em_type : forall φ c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext (Σ, φ) cb.(cst_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ∈
         interp (genv_of Σ.(declarations)) v γ (subst_instance u cb.(cst_type)));
  em_body : forall c cb b u v γ,
    declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ≡
         interp (genv_of Σ.(declarations)) v γ (subst_instance u b));
  em_quot : forall c cb k u v,
    declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ≡
         quot_val (genv_of Σ.(declarations)) (subst_instance_valuation u v) k cb.(cst_type));
  em_quot_ty : forall c cb k, declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    cb.(cst_body) = None /\ exists q m e, cb.(cst_type) = quot_type q m e k;
  em_quot_lift : forall c cb u v, declared_constant Σ c cb -> cb.(cst_quot) = Some QuotLift ->
    Box (lift_ok (genv_of Σ.(declarations)) (subst_instance_valuation u v) cb.(cst_type));
  em_inductives : Positivity.inductive_environment operations Σ (genv_of Σ.(declarations));
  em_udecl : forall kn mdecl, declared_minductive Σ kn mdecl ->
    on_udecl Σ.(universes) mdecl.(ind_universes);
  em_uniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m';
  em_prim_free : Σ.(retroknowledge) = Retroknowledge.empty
}.

Definition em_ok Σ (modeled : env_model Σ) : Box (genv_ok (genv_of Σ.(declarations))) :=
  Positivity.ind_env_ok operations Σ _ (em_inductives Σ modeled).

Definition em_ind Σ (modeled : env_model Σ) :
  forall φ ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ->
    Box ((genv_of Σ.(declarations)).(g_ind) ind u v args ≡
         ind_sem (genv_of Σ.(declarations)) mdecl idecl u v args) :=
  Positivity.ind_env_ind operations Σ _ (em_inductives Σ modeled).

Definition em_sub Σ (modeled : env_model Σ) :
  forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args ->
    Box (pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ∧
         x ∈ ind_sem (genv_of Σ.(declarations)) mdecl idecl u v args ∧ projs_ok idecl x) :=
  Positivity.ind_env_sub Σ _
    (Positivity.ind_env_guard_laws operations Σ _ (em_inductives Σ modeled)).

Definition em_empty Σ (modeled : env_model Σ) :
  forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl ->
    pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ->
    Box ((genv_of Σ.(declarations)).(g_ind) ind u v args ∈
         interp_sort v (subst_instance_sort u idecl.(ind_sort))) :=
  Positivity.ind_env_empty operations Σ _ (em_inductives Σ modeled).

Definition em_noctors Σ (modeled : env_model Σ) :
  forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args -> Box FalseS :=
  Positivity.ind_env_noctors operations Σ _ (em_inductives Σ modeled).

Definition em_ctor Σ (modeled : env_model Σ) :
  forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    Box ((genv_of Σ.(declarations)).(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args) :=
  Positivity.ind_env_ctor Σ _
    (Positivity.ind_env_guard_laws operations Σ _ (em_inductives Σ modeled)).

Definition em_branch Σ (modeled : env_model Σ) :
  forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    Box ((genv_of Σ.(declarations)).(g_branch) ind k u v pv cv ≡
         branch_sem (genv_of Σ.(declarations)) mdecl idecl k u v pv cv) :=
  Positivity.ind_env_branch Σ _
    (Positivity.ind_env_guard_laws operations Σ _ (em_inductives Σ modeled)).

Definition em_closed Σ (modeled : env_model Σ) :
  forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl :=
  Positivity.ind_env_closed Σ _
    (Positivity.ind_env_guard_laws operations Σ _ (em_inductives Σ modeled)).

Definition em_small Σ (modeled : env_model Σ) :
  forall ind mdecl idecl k cdecl v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    Box (tsmall (genv_of Σ.(declarations)) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (genv_of Σ.(declarations)) v mdecl pv)) :=
  Positivity.ind_env_small operations Σ _ (em_inductives Σ modeled).

Definition em_single_ctors Σ (modeled : env_model Σ) :
  forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0 :=
  Positivity.ind_env_single_ctors Σ _
    (Positivity.ind_env_guard_laws operations Σ _ (em_inductives Σ modeled)).

Definition em_single_args Σ (modeled : env_model Σ) :
  forall ind mdecl idecl (s : sort) cdecl v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (genv_of Σ.(declarations)) v (ctel cdecl) (penv (genv_of Σ.(declarations)) v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs) :=
  Positivity.ind_env_single_args Σ _
    (Positivity.ind_env_guard_laws operations Σ _ (em_inductives Σ modeled)).

Definition em_irr Σ (modeled : env_model Σ) :
  forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort) :=
  Positivity.ind_env_irr operations Σ _ (em_inductives Σ modeled).

Definition em_proj_rec Σ (modeled : env_model Σ) :
  forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl -> idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args))) :=
  Positivity.ind_env_proj_rec operations Σ _ (em_inductives Σ modeled).

Definition em_field_prop Σ (modeled : env_model Σ) :
  forall ind mdecl idecl cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (genv_of Σ.(declarations)) v (ctel cdecl) (penv (genv_of Σ.(declarations)) v mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    Box (nth j bs ∅ ≡ ∅) :=
  Positivity.ind_env_field_prop operations Σ _ (em_inductives Σ modeled).

Definition em_idxcl Σ (modeled : env_model Σ) :
  forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)) :=
  Positivity.ind_env_idxcl Σ _
    (Positivity.ind_env_guard_laws operations Σ _ (em_inductives Σ modeled)).

Definition em_cidx Σ (modeled : env_model Σ) :
  forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    tsat (genv_of Σ.(declarations)) v (ctel cdecl) (penv (genv_of Σ.(declarations)) v mdecl pv) bs ->
    Box (tsat (genv_of Σ.(declarations)) v (List.rev idecl.(ind_indices))
           (penv (genv_of Σ.(declarations)) v mdecl pv) (cindices (genv_of Σ.(declarations)) v mdecl cdecl pv bs)) :=
  Positivity.ind_env_cidx Σ _
    (Positivity.ind_env_guard_laws operations Σ _ (em_inductives Σ modeled)).

Lemma sound_in (Σ : global_env) φ :
  env_model Σ -> wf Σ -> model_inductive_restrictions Σ ->
  (forall Γ t T, (Σ, φ) ;;; Γ |- t : T -> Pty (Σ, φ) (genv_of Σ.(declarations)) Γ t T) ×
  (forall Γ pb t u A, cumulSpec0 typing (Σ, φ) Γ pb t u A ->
     Pcm (Σ, φ) (genv_of Σ.(declarations)) Γ pb t u A).
Proof.
  intros hm wf0 restricted. destruct (em_ok _ hm) as [coherent]. apply (model_sound_pty (@guard_model_cofix cf gc pc operations guard_model)).
  - exact coherent.
  - intros c cb u v γ hc hu hv. destruct (em_type _ hm φ c cb u v γ hc hu hv) as [h]. exact h.
  - intros c cb b u v γ hc hb. destruct (em_body _ hm c cb b u v γ hc hb) as [h]. exact h.
  - intros c cb k u v hc hk. destruct (em_quot _ hm c cb k u v hc hk) as [h]. exact h.
  - intros c cb k hc hk. exact (proj2 (em_quot_ty _ hm c cb k hc hk)).
  - intros c cb u v hc hk. destruct (em_quot_lift _ hm c cb u v hc hk) as [h]. exact h.
  - intros ind mdecl idecl u v args hd hinf hu hv hpf.
    destruct (em_ind _ hm φ ind mdecl idecl u v args hd hinf hu hv hpf) as [h]. exact h.
  - intros ind mdecl idecl u v args x hd hinf hx.
    destruct (em_sub _ hm ind mdecl idecl u v args x hd hinf hx) as [h]. exact h.
  - intros ind mdecl idecl u v args hd hni _ _ hpf.
    destruct (em_empty _ hm ind mdecl idecl u v args hd hni hpf) as [h]. exact h.
  - intros. destruct (em_ctor _ hm ind k mdecl idecl u v args ltac:(assumption)) as [h]. exact h.
  - intros. destruct (em_branch _ hm ind k mdecl idecl u v pv cv ltac:(assumption)) as [h]. exact h.
  - exact (em_closed _ hm).
  - intros ind mdecl idecl k cdecl u v pv hd hk hu hv hps hpv hf.
    have hv' := instance_valuation_satisfies (pst := pst) Σ Σ φ _ u v wf0 eq_refl (em_udecl _ hm _ _ (proj1 hd)) hu hv.
    destruct (em_small _ hm ind mdecl idecl k cdecl _ pv hd hk hv' hps hpv hf) as [h]. exact h.
  - exact (em_single_ctors _ hm).
  - intros ind mdecl idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
    have hv' := instance_valuation_satisfies (pst := pst) Σ Σ φ _ u v wf0 eq_refl (em_udecl _ hm _ _ (proj1 hd)) hu hv.
    destruct (em_single_args _ hm ind mdecl idecl s cdecl _ pv bs hd hip hs hel hk hv' hpv hf hbl hbs)
      as [h].
    exact h.
  - exact (em_irr _ hm).
  - exact (em_proj_rec _ hm).
  - intros ind mdecl idecl cdecl u v pv bs hd hne hk hu hv hpv hf hbl hbs j hj hjs.
    have hv' := instance_valuation_satisfies (pst := pst) Σ Σ φ _ u v wf0 eq_refl (em_udecl _ hm _ _ (proj1 hd)) hu hv.
    destruct (em_field_prop _ hm ind mdecl idecl cdecl _ pv bs hd hne hk hv' hpv hf hbl hbs j hj hjs) as [h].
    exact h.
  - intros Γ mfix hp.
    exact (@guard_model_solution cf gc pc operations guard_model pst
      (Σ, φ) (genv_of Σ.(declarations)) Γ mfix wf0 coherent
      (Positivity.inductive_guard_environment operations Σ _ (em_inductives Σ hm)) hp).
  - exact (em_uniq _ hm).
  - exact (em_prim_free _ hm).
Qed.



Definition declaration_model (Σr : global_env) (kn : kername) (d : global_decl) : Type :=
  match d with
  | ConstantDecl cb =>
    on_udecl Σr.(universes) cb.(cst_universes) ×
    wfm (declared_name Σr) 0 cb.(cst_type) ×
    (forall b, cb.(cst_body) = Some b -> wfm (declared_name Σr) 0 b) ×
    (forall k, cb.(cst_quot) = Some k -> cb.(cst_body) = None /\ exists q m e, cb.(cst_type) = quot_type q m e k) ×
    Box (cb.(cst_quot) = Some QuotLift -> forall u v, lift_ok (genv_of Σr.(declarations)) (subst_instance_valuation u v) cb.(cst_type)) ×
    Box (forall v, satisfies v (global_ext_constraints (Σr, cst_universes cb)) ->
           Environment.const_val (genv_of Σr.(declarations)) v cb ∈ interp (genv_of Σr.(declarations)) v (fun _ => ∅) cb.(cst_type))
  | InductiveDecl mdecl => on_udecl Σr.(universes) mdecl.(ind_universes)
  end.

(** Extend a model using semantic inductive laws for the enlarged environment.
    Constants are checked in the preceding environment. *)
Theorem env_model_cons univs retro kn d rest (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  declaration_model (mk_global_env univs rest retro) kn d ->
  Positivity.inductive_environment operations (mk_global_env univs ((kn, d) :: rest) retro)
    (genv_of ((kn, d) :: rest)) ->
  env_model (mk_global_env univs ((kn, d) :: rest) retro).
Proof.
  intros wf0 e0 hfresh IH hdecl inductives.
  destruct (Positivity.ind_env_ok operations _ _ inductives) as [coherent_new].
  destruct (em_ok _ IH) as [coherent_old].
  constructor.
  - intros c cb hc.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [hwb _]]].
      split; [exact (wfm_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _) hwty)|].
      intros b e. exact (wfm_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _) (hwb b e)).
    + destruct (em_wfm _ IH c cb hc') as [h1 h2]. split.
      * exact (wfm_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _) h1).
      * intros b hb. exact (wfm_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _) (h2 b hb)).
  - intros φ c cb u v γ hc hcu hv. constructor.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [hud [hwty [_ [_ [_ [hsem]]]]]].
      rw (Environment.genv_of_head operations).
      have hv' := instance_valuation_satisfies (pst := pst) (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro)
                    Σ0 φ (cst_universes cb) u v wf0 e0 hud hcu hv.
      refine (transpS (fun X => _ ∈ X) _ (hsem _ hv')).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ coherent_new))).
      refine (trans _ (sym (Environment.interp_genv_fresh operations univs retro kn _ rest _ γ 0 _ hfresh hwty))).
      apply (interp_closed _ _ 0 _ _ _ _ hwty). intros n hn. lia.
    + destruct (em_type _ IH φ c cb u v γ hc' hcu hv) as [h].
      rw (Environment.genv_of_fresh operations); [exact hne|].
      destruct (em_wfm _ IH c cb hc') as [hwty _].
      refine (transpS (fun X => _ ∈ X) _ h).
      refine (trans (interp_subst_instance _ _ _ _ _ coherent_old) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ coherent_new))).
      exact (sym (Environment.interp_genv_fresh operations univs retro kn d rest _ γ 0 _ hfresh hwty)).
  - intros c cb b u v γ hc hb. constructor.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [_ [hwb _]]]. have hwb' := hwb b hb.
      rw (Environment.genv_of_head operations). unfold Environment.const_val. rw hb.
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ coherent_new))).
      refine (trans _ (sym (Environment.interp_genv_fresh operations univs retro kn _ rest _ γ 0 _ hfresh hwb'))).
      apply (interp_closed _ _ 0 _ _ _ _ hwb'). intros n hn. lia.
    + destruct (em_body _ IH c cb b u v γ hc' hb) as [h].
      rw (Environment.genv_of_fresh operations); [exact hne|].
      destruct (em_wfm _ IH c cb hc') as [_ hwb].
      refine (trans h _).
      refine (trans (interp_subst_instance _ _ _ _ _ coherent_old) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ coherent_new))).
      exact (sym (Environment.interp_genv_fresh operations univs retro kn d rest _ γ 0 _ hfresh (hwb b hb))).
  - intros c cb k u v hc hk. constructor.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [_ [hq _]]]]. destruct (hq k hk) as [hb _].
      rw (Environment.genv_of_head operations). unfold Environment.const_val. rw hb hk.
      exact (sym (quot_val_ext _ _ _ _ _ (fun k t γ h => Environment.interp_genv_fresh operations univs retro kn _ rest _ γ k t hfresh h)
        (wfm_prod _) _ _ hwty)).
    + destruct (em_quot _ IH c cb k u v hc' hk) as [h].
      rw (Environment.genv_of_fresh operations); [exact hne|].
      destruct (em_wfm _ IH c cb hc') as [hwty _].
      refine (trans h _).
      exact (sym (quot_val_ext _ _ _ _ _ (fun k t γ h => Environment.interp_genv_fresh operations univs retro kn d rest _ γ k t hfresh h)
        (wfm_prod _) _ _ hwty)).
  - intros c cb k hc hk.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [_ [_ [hq _]]]]. exact (hq k hk).
    + exact (em_quot_ty _ IH c cb k hc' hk).
  - intros c cb u v hc hk. constructor.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [_ [_ [[hl] _]]]]].
      exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => Environment.interp_genv_fresh operations univs retro kn _ rest _ γ k t hfresh h)
        (wfm_prod _) _ hwty (hl hk u v)).
    + destruct (em_quot_lift _ IH c cb u v hc' hk) as [h].
      destruct (em_wfm _ IH c cb hc') as [hwty _].
      exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => Environment.interp_genv_fresh operations univs retro kn d rest _ γ k t hfresh h)
        (wfm_prod _) _ hwty h).
  - exact inductives.
  - intros kn' m hdm.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + exact hdecl.
    + exact (em_udecl _ IH _ _ hdm').
  - intros kn' m m' h1 h2.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh h1) as [[e1 hd1]|[ne1 h1']];
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh h2) as [[e2 hd2]|[ne2 h2']].
    + rw hd1 in hd2. now injection hd2.
    + contradiction.
    + contradiction.
    + exact (em_uniq _ IH _ _ _ h1' h2').
  - exact (em_prim_free _ IH).
Qed.

Context {positivity : Positivity.PositivityModelSpecification pc operations}.

(** The semantic positivity contract certifies every accepted environment.
    Constants are interpreted using soundness of the preceding environment. *)
Theorem env_model_wf (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  wf Σ -> model_inductive_restrictions Σ ->
  Environment.axioms_valid operations Σ -> env_model Σ.
Proof.
  destruct Σ as [univs decls retro]. cbn.
  intros hretro [[hu] hdecls].
  cbn in hu, hdecls.
  induction hdecls as [|rest kn d hrest IH hd]; intros restricted axioms.
  - have wellformed : wf (mk_global_env univs [] retro).
    { split; [exact (MRSquash.box hu)|constructor]. }
    have semantic := @Positivity.positivity_inductive_environment cf gc pc operations pst positivity
      (mk_global_env univs [] retro) hretro wellformed restricted axioms.
    constructor; try exact semantic; try exact hretro;
      intros *; intros declared; exfalso; first [exact declared|exact (proj1 declared)].
  - have wfr : wf (mk_global_env univs rest retro).
    { split; [exact (MRSquash.box hu)|exact hrest]. }
    have wfall : wf (mk_global_env univs ((kn, d) :: rest) retro).
    { split; [exact (MRSquash.box hu)|econstructor; eassumption]. }
    specialize (IH (model_inductive_restrictions_tail _ _ _ _ _ restricted)
      (Environment.axioms_valid_tail _ _ _ _ _ _ axioms)).
    have semantic := @Positivity.positivity_inductive_environment cf gc pc operations pst positivity
      (mk_global_env univs ((kn, d) :: rest) retro) hretro wfall restricted axioms.
    pose proof (kn_fresh _ _ _ _ _ _ hd) as fresh.
    pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as universes.
    pose proof (on_global_decl_d _ _ _ _ _ _ hd) as formed.
    cbn in universes, formed.
    refine (env_model_cons univs retro kn d rest _ wfr eq_refl fresh IH _ semantic).
    destruct d as [cb|mib]; cbn; [|exact universes].
    unfold on_constant_decl in formed.
    destruct formed as [[body_typed [s [type_typed _]]] [quotient]].
    have noquot : cb.(cst_quot) = None.
    { destruct cb.(cst_quot) as [k|] eqn:selected; [|reflexivity].
      unfold on_quot_decl in quotient. rewrite selected in quotient.
      destruct quotient as [_ [_ [schema _]]].
      change (quot_schema retro k = Some cb.(cst_type)) in schema.
      rewrite hretro in schema. destruct k; discriminate schema. }
    destruct (sound_in _ cb.(cst_universes) IH wfr (model_inductive_restrictions_tail _ _ _ _ _ restricted)) as [sound _].
    destruct (sound [] _ _ type_typed) as [type_closed _].
    split; [exact universes|]. split; [exact type_closed|].
    split.
    + intros b selected. rewrite selected in body_typed.
      exact (fst (sound [] _ _ body_typed)).
    + split.
      * intros k selected. rewrite noquot in selected. discriminate.
      * split.
        -- constructor. intros selected. rewrite noquot in selected. discriminate.
        -- constructor. intros v constraints.
           destruct cb.(cst_body) as [b|] eqn:selected.
           ++ destruct (sound [] _ _ body_typed) as [_ [semantic_body]].
              unfold Environment.const_val. rewrite selected.
              exact (semantic_body v (fun _ => ∅) constraints ttS).
           ++ exact (axioms [] kn cb rest eq_refl selected noquot v constraints).
Qed.

End Conditions.
End ModelSemanticSound.
