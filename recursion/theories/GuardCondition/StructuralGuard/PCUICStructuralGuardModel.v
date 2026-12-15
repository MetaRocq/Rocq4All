(* Distributed under the terms of the MIT license. *)
From MetaRocq.Recursion.GuardCondition.StructuralGuard Require Import
  PCUICStructuralGuardCertificates.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAstUtils PCUICWeakeningEnvTyp
  PCUICComparisonPositivity PCUICLiftSubst PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICStructuralGuardCorrect PCUICFixShapeInst.
From MetaRocq.Recursion.Specification Require Import ModelGuardSpecification
  ModelPositivitySpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas ModelSound.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
From MetaRocq.Recursion.GuardCondition.StructuralGuard Require Import ModelFixType.

Module PCUICStructuralGuardModel (Import Z : IZFU).
Include ModelFixType.ModelFixType Z.
Import L.

#[local] Existing Instance structural_guard_checker.
#[local] Existing Instance structural_guard_checker_correct.

Definition kernel_fix_checks (Σ : global_env) : Prop :=
  forall mfix obs shapes kn mdecl,
    FixShape.fix_obligations Σ mfix = Some obs ->
    map_option_out (map (FixShape.def_shape Σ) mfix) = Some shapes ->
    lookup_env Σ kn = Some (InductiveDecl mdecl) ->
    (forall k sh, nth_error shapes k = Some sh -> sh.(FixShape.fs_ind).(inductive_mind) = kn) ->
    fix_block_checks shapes kn mdecl.

(** The kernel checks them ([def_shape], [fix_obligations]). *)
Lemma kernel_fix_checks_ok (Σ : global_env) : kernel_fix_checks Σ.
Proof.
  intros mfix obs shapes kn mdecl ho hs hl hkn.
  destruct (PCUICFixShapeInst.fix_obligations_kernel_checks Σ mfix obs shapes kn mdecl ho hs hl hkn)
    as [_ [h7 h8]].
  exact {| fc_idx := h7; fc_recpars := h8 |}.
Qed.


Lemma structural_guard_unique_solution {cf : checker_flags} {pc : PositivityCriterion}
    {pst : @PositivityStable pc} (Σ : global_env_ext) (g : genv)
    (environment : structural_guard_environment Σ g) Γ mfix :
  fix_prems Σ g Γ mfix ->
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix)))).
Proof.
  intros hp.
  destruct environment as [hg hctor hclosed hbranch hsub hsingle_ctors hsingle_args huniq hrec
    hrecinst hidxsem hidxcl].
  apply (fix_ok_block Σ g hg hctor hclosed hbranch hsub hsingle_ctors hsingle_args huniq hrec Γ mfix hp).
  intros obs bf.
  apply (block_hyps_of Σ g hg hclosed huniq hrecinst hidxsem
    (fun ind mdecl idecl u v args x hd hinf hx => fstS (hsub ind mdecl idecl u v args x hd hinf hx))
    hidxcl Γ mfix obs bf hp).
  destruct (fix_prems_obligations_real Σ g Γ mfix hp) as [obs' ho].
  exact (kernel_fix_checks_ok Σ.1 mfix obs' _ _ _ ho
    (bf_map _ _ _ bf) (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf)).
Qed.

(** The final direct recursive head of a product spine has the block's instance.
    A let is not a direct field spine for the structural guard. *)
Fixpoint direct_recursive_instance kn u (t : term) : Prop :=
  match t with
  | tProd _ _ _ _ B => direct_recursive_instance kn u B
  | tInd ind ui _ => ind.(inductive_mind) = kn -> ui = u
  | _ => True
  end.

(** The block restriction also covers the product spines inspected by the guard. *)
Lemma direct_recursive_instance_of_restriction kn u t :
  recursive_head_instance kn u t -> direct_recursive_instance kn u t.
Proof.
  induction t; cbn; intros instance; try exact I.
  - exact (IHt2 instance).
  - intros same. apply instance. now rw same eqb_refl.
Qed.

Lemma direct_recursive_instance_decompose kn ui t s Δ ind u args s' :
  direct_recursive_instance kn ui t ->
  FixShape.decompose_prods t s = (Δ, tInd ind u args, s') ->
  ind.(inductive_mind) = kn -> u = ui.
Proof.
  induction t in s, Δ, s' |- *; cbn; intros valid shape; try discriminate.
  - destruct (FixShape.decompose_prods t2 sB) as [[Δ' T'] s''] eqn:tail.
    injection shape as <- -> _. exact (IHt2 _ _ _ valid tail).
  - injection shape as _ <- <- <- _. exact valid.
Qed.

Section DeclarationUniverses.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : @PositivityStable pc}.

Lemma declared_block_universes (Σ : global_env) kn mib :
  wf Σ -> declared_minductive Σ kn mib -> on_udecl Σ.(universes) mib.(ind_universes).
Proof.
  destruct Σ as [univs decls retro]. intros [_ formation] declared.
  change (In (kn, InductiveDecl mib) decls) in declared. cbn in formation.
  induction formation as [|rest name decl formation IH checked]; cbn in declared; [contradiction|].
  destruct declared as [same|previous].
  - inversion same; subst. exact (on_udecl_udecl _ _ _ _ _ _ checked).
  - exact (IH previous).
Qed.

Lemma declaration_instance_satisfies (Σ : global_env_ext) kn mib u v :
  wf Σ.1 -> declared_minductive Σ kn mib ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  satisfies v (global_ext_constraints Σ) ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ.1, mib.(ind_universes))).
Proof.
  intros wellformed declared instance valid.
  have declaration := declared_block_universes _ _ _ wellformed declared.
  eapply satisfies_subst_instance; [|exact valid].
  eapply (consistent_instance_valid_constraints (positivity_stable := pst) Σ.1); [|exact instance].
  split; [exact wellformed|].
  destruct mib.(ind_universes) as [|univs]; [intros x hx; cbn in hx; clear -hx; ucsets|].
  now apply on_udecl_on_udecl_prop.
Qed.
End DeclarationUniverses.

End PCUICStructuralGuardModel.

(** The structural implementation consumes a semantic induction principle;
    its concrete recursive-call traversal is confined to this adapter. *)
Module PCUICStructuralGuardSemanticModel (Import Z : IZFU) (C : ChoiceOp Z).
Module Legacy := PCUICStructuralGuardModel Z.
Module Guard := ModelGuardSpecification.GuardModelSpecification Z C.
Include ModelSound.ModelSound Z.
Module Positivity := Guard.Positivity.
Import L.

#[local] Existing Instance structural_guard_checker.
#[local] Existing Instance structural_guard_checker_correct.

Section Compatibility.
Context {cf : checker_flags} (pc : PositivityCriterion).
#[local] Existing Instance pc.
Context (operations : InductiveModelOperations).
(** The structural recursion proof needs the hypotheses for its product
    spines. The selected model may provide hypotheses for additional fields. *)
Context (lifting_legacy : forall g kn u v w P ctor E,
  inductive_hypotheses operations g kn u v w P ctor E ->
  Legacy.rec_ih g kn u v w P ctor E).

Lemma semantic_guard_indices {pst : @PositivityStable pc}
    (Σ : global_env_ext) (g : genv)
    (wellformed : wf Σ.1)
    (laws : Positivity.guard_inductive_laws Σ.1 g)
    ind mib component u v args x :
  declared_inductive Σ ind mib component -> ind_informative component ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  satisfies v (global_ext_constraints Σ) -> x ∈ g.(g_ind) ind u v args ->
  tsat g (subst_instance_valuation u v) (List.rev component.(ind_indices))
    (penv g (subst_instance_valuation u v) mib (firstn mib.(ind_npars) args))
    (skipn mib.(ind_npars) args).
Proof.
  intros declared informative instance valid member.
  destruct (Positivity.ind_env_sub _ _ laws ind mib component u v args x
    declared informative member) as [[[length params] [inhabits _]]].
  have valid' := @Legacy.declaration_instance_satisfies cf pc pst Σ _ _ u v wellformed
    (proj1 declared) instance valid.
  unfold Positivity.ind_sem in inhabits. apply ZFincomp in inhabits.
  destruct inhabits as [_ [k [fields [_ fits]]]].
  unfold Positivity.ctor_fits in fits.
  destruct (nth_error component.(ind_ctors) k) as [ctor|] eqn:chosen; [|destruct fits].
  destruct fits as [field_length [field_typed indices]].
  have npars := ic_npars _ _ _ (Positivity.ind_env_closed _ _ laws _ _ _ declared).
  destruct (Nat.leb_spec mib.(ind_npars) #|args|) as [enough|]; [|destruct length].
  have parameter_length : #|firstn mib.(ind_npars) args| = context_assumptions mib.(ind_params).
  { rw length_firstn. lia. }
  destruct (Positivity.ind_env_cidx _ _ laws ind mib component k ctor _ _ fields
    declared chosen valid' parameter_length params field_typed) as [typed].
  exact (transpS (fun values => tsat _ _ _ _ values) indices typed).
Qed.

Lemma semantic_guard_environment {pst : @PositivityStable pc}
    (Σ : global_env_ext) (g : genv) :
  wf Σ.1 -> genv_ok g ->
  (forall kn mib, declared_minductive Σ.1 kn mib -> recursive_instances_are_abstract kn mib) ->
  Positivity.guard_environment operations Σ.1 g ->
  Legacy.structural_guard_environment Σ g.
Proof.
  intros wellformed coherent instances environment.
  pose proof (Positivity.guard_env_laws operations _ _ environment) as laws.
  constructor.
  - exact coherent.
  - intros ind k mib component u v args declared.
    destruct (Positivity.ind_env_ctor _ _ laws ind k mib component u v args declared) as [same].
    exact same.
  - exact (Positivity.ind_env_closed _ _ laws).
  - intros ind k mib component u v params value declared.
    destruct (Positivity.ind_env_branch _ _ laws ind k mib component u v params value declared) as [same].
    exact same.
  - intros ind mib component u v args x declared informative member.
    destruct (Positivity.ind_env_sub _ _ laws ind mib component u v args x
      declared informative member) as [[params [inhabits _]]].
    split; assumption.
  - exact (Positivity.ind_env_single_ctors _ _ laws).
  - intros ind mib component s ctor u v params fields declared informative target allowed chosen instance valid
      parameter_length params_typed field_length fields_typed.
    have valid' := @Legacy.declaration_instance_satisfies cf pc pst Σ _ _ u v wellformed
      (proj1 declared) instance valid.
    destruct (Positivity.ind_env_single_args _ _ laws ind mib component s ctor
      (subst_instance_valuation u v) params fields declared informative target allowed chosen valid'
      parameter_length params_typed field_length fields_typed) as [empty].
    exact empty.
  - intros kn mib mib' declared declared'.
    pose proof (declared_minductive_to_gen (wfΣ := wellformed) declared) as lookup.
    pose proof (declared_minductive_to_gen (wfΣ := wellformed) declared') as lookup'.
    change (lookup_env Σ.1 kn = Some (InductiveDecl mib)) in lookup.
    change (lookup_env Σ.1 kn = Some (InductiveDecl mib')) in lookup'.
    rw lookup in lookup'. now injection lookup'.
  - intros kn mib u v P declared finite instance step j args x member.
    have completed : All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies).
    { pose proof (declared_minductive_to_gen (wfΣ := wellformed) declared) as found.
      change (lookup_env Σ.1 kn = Some (InductiveDecl mib)) in found.
      unfold check_recursivity_kind in finite.
      rw found in finite. apply andb_prop in finite as [_ eliminable].
      apply forallb_All in eliminable.
      eapply All_impl; [exact eliminable|].
      intros component allowed absent. now rw absent in allowed. }
    assert (step' : constructor_induction_step operations.(inductive_hypotheses) g kn mib u v P).
    { intros component_index component k ctor params indices fields selected chosen
        params_length fitted_params fields_fit hypotheses.
      apply (step component_index component k ctor params indices fields selected chosen
        params_length fitted_params fields_fit).
      now apply lifting_legacy. }
    destruct (Positivity.guard_env_rec operations _ _ environment kn mib u v P
      declared completed instance step' j args x member) as [induction].
    exact induction.
  - intros ind mib component k ctor q field Δ head u args s declared chosen selected assumption shape same.
    have block_instances := instances _ _ (proj1 declared).
    have component_instances := nth_error_all (proj2 declared) block_instances.
    have ctor_instances := nth_error_all chosen component_instances.
    have field_instance := nth_error_all selected ctor_instances.
    eapply Legacy.direct_recursive_instance_decompose; [|exact shape|exact same].
    exact (Legacy.direct_recursive_instance_of_restriction _ _ _ (field_instance assumption)).
  - intros ind mib component u v args x declared informative instance valid member.
    exact (semantic_guard_indices (pst := pst) Σ g wellformed laws ind mib component u v args x
      declared informative instance valid member).
  - exact (Positivity.ind_env_idxcl _ _ laws).
Qed.

#[export] Instance structural_semantic_guard_model :
    Guard.GuardModelSpecification structural_guard_checker pc operations.
Proof.
  refine {| Guard.guard_model_cofix := PCUICGuardCorrectProofs.structural_cofix_guard_false;
            Guard.guard_model_solution := _ |}.
  intros pst Σ g Γ mfix wellformed coherent environment premises.
  exact (Legacy.structural_guard_unique_solution (pc := pc) (pst := pst) Σ g
    (semantic_guard_environment (pst := pst) Σ g wellformed coherent
      (fun kn mib declared => on_inductive_recursive_instances (on_declared_minductive (positivity_stable := pst) wellformed declared))
      environment) Γ mfix premises).
Defined.
End Compatibility.
End PCUICStructuralGuardSemanticModel.
