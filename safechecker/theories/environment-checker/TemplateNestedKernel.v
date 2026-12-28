(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedKernel *)

(** The production environment checker with container-nested positivity.
    Recorded-prefix uniform parameters are checked on the completed block,
    through the same positivity link as nested positivity
    ([TemplateNestedUniformPositivity]); soundness concludes
    well-formedness for [uniform_comparison_positivity_criterion]. This
    module proves soundness of accepted partial executions; definedness of
    every execution is a separate termination obligation. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedInductive TemplatePositivitySpecification
  TemplateInductiveCheck TemplateNestedPositivityInstance TemplateDirectInductiveCorrectness
  TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck
  TemplateDirectCheckCompleteness TemplateDirectConversionModel TemplateStaged TemplateDirectCheckEliminations.
From MetaRocq.SafeChecker Require Import TemplateRecursiveInstances.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICUniformParameters PCUICGuardSpecification PCUICPrimitiveFree
  PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformityKernel
  TemplateDeclarationUniformity TemplateGuardSpecification TemplateDirectCheck
  TemplateDirectInductiveCorrectness TemplatePositivitySpecification TemplateInductiveCheck TemplateNestedPositivityInstance.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateKernelView TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectArityCheck TemplateStaged.
From MetaRocq.PCUIC Require PCUICEnvUniverses.
From MetaRocq.SafeChecker Require TemplateDirectKernelCompleteness TemplateDirectInductiveCorrectness TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateDirectConversionModel.
From MetaRocq.TemplatePCUIC Require TemplateEnvWalk.
From MetaRocq.PCUIC Require PCUICIndProjCheck.
From MetaRocq.SafeChecker Require TemplateNestedInductive TemplateNestedPositivitySoundness TemplateNestedPositivityChecker TemplateDirectKernelEnvironment.
From MetaRocq.SafeChecker Require TemplateGuardSpecificationCompleteness.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateVariance PCUICToTemplateRecArgs.
From Partial Require PFix.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker Require Import TemplateNestedUniformPositivity.
From MetaRocq.PCUIC Require Import PCUICUniformPositivity.
Set Default Goal Selector "!".
Local Open Scope type_scope.
(** Check a Template environment using the supplied guard and block positivity checker. *)
Definition nested_kernel_environment_with_flags flags guard positivity :=
  direct_global_environment_with_flags flags (direct_completed_guard guard)
    (check_inductive_with_flags flags guard positivity).

Definition nested_kernel_environment sprop :=
  nested_kernel_environment_with_flags (cumulative_checker_flags sprop).

Section Correctness.

Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
  (resources:direct_inductive_resources guard)
  positivity (psound : template_positivity_sound positivity) (univs : ContextSet.t) (retro : Retroknowledge.t)
  (hunivs:on_global_univs univs).

Lemma nested_kernel_declaration_sound_at (ds : global_declarations)
  (here : forall φ, prefix_resources guard (mk_global_env univs ds retro, φ)) check_ind
  (inductive_sound : forall (Σ : global_env_ext) decls (current : Σ.1 = mk_global_env univs ds retro) (formed : wf Σ)
   (translated : trans_global_decls Σ.1.(declarations) = Some decls)
   (hretroW : RetroknowledgeWellformed Σ) kn raw checked,
   direct_freshb kn decls = true ->
   raw.(Ast.Env.ind_universes) = Σ.2 ->
   check_ind (direct_raw_ext Σ decls) kn raw ↦ Some checked ->
   ∥ ∑ md, on_inductive (lift_typing typing) Σ kn md *
     (trans_minductive_body kn md = Some checked) * (md.(ind_universes) = Σ.2) *
     inductive_surface md ∥)
  decls
  (wfds:on_global_decls (lift_typing typing) univs retro ds)
  (translated:trans_global_decls ds=Some decls)
  (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro))
  (surface:surface_inductives (mk_global_env univs ds retro)) kn raw checked
  (execution:direct_global_declaration_with_flags cf (direct_completed_guard guard) check_ind
   univs retro decls kn raw ↦ Some checked) :
  ∥ ∑ d,on_global_decls_data (lift_typing typing) univs retro ds kn d *
   (trans_global_decl kn d=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) *
   surface_inductives (mk_global_env univs ((kn,d)::ds) retro) ∥.
Proof.
  destruct raw as [rawc|rawm].
  - destruct (here (raw_universes_decl (Ast.Env.ConstantDecl rawc))) as [inj norm cmp unused].
    assert (guarded : forall (Σ : global_env_ext) decls, Σ.1 = mk_global_env univs ds retro ->
      wf Σ -> trans_global_decls Σ.1.(declarations) = Some decls ->
      direct_recursive_guard_spec (Σ := Σ) (direct_completed_guard guard (direct_raw_ext Σ decls))).
    { intros [env φ] raws same well tr. cbn in same. subst env.
      destruct (here φ) as [_ _ _ ok].
      exact (ok _ _ (or_introl eq_refl) well (staged_translation_completed _ _ tr)). }
    destruct (direct_global_declaration_at (direct_completed_guard guard) direct_reject_inductive
      univs retro hunivs ds decls inj norm cmp guarded
      (fun Σ raws _ => direct_reject_inductive_correct Σ raws) wfds translated hretro surface kn
      (Ast.Env.ConstantDecl rawc)) as [result [computed sound]].
    assert (same : result = Some checked).
    { eapply direct_hasdef_unique; [exact computed|exact execution]. }
    subst result. destruct sound as [[d [[[[typed erased] _] ready] fields]]].
    apply sq. exists d. exact (((typed, erased), ready), fields).
  - unfold direct_global_declaration_with_flags in execution. try rw direct_declaration_universes_prepare in execution. fold (on_udecl_dec univs) in execution.
   destruct(direct_freshb kn decls) eqn:rawFresh.
   2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
   pose proof (proj1 (direct_freshb_spec _ _ _ translated) rawFresh) as fresh.
   destruct(on_udecl_dec univs(raw_universes_decl (Ast.Env.InductiveDecl rawm))) as [udecl|bad].
   2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
   pose(Σ:=(mk_global_env univs ds retro,raw_universes_decl (Ast.Env.InductiveDecl rawm)):global_env_ext).
   assert(wfΣ:wf Σ) by exact(box hunivs,wfds).
   apply nested_direct_bind_some_inv in execution as [result [computed returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct (inductive_sound Σ decls eq_refl wfΣ translated (retroknowledge_wellformed_of_env Σ hretro)
     kn rawm result rawFresh eq_refl computed)
     as [[md [[[typed erased] equal] surfaceM]]].
   apply sq. exists(InductiveDecl md). split; [split; [split|]|]; cycle 3.
   { apply surface_inductives_cons; [exact surface|now intros ? [= <-]]. }
   + refine {|kn_fresh:=fresh; on_udecl_udecl:=_; on_global_decl_d:=_|}.
     * cbn. rw equal. exact udecl.
     * cbn. rw equal. exact typed.
   + cbn. now rw erased.
   + apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro).
     intros tag cdecl _ e. discriminate e.
Qed.

Lemma nested_kernel_declaration_sound_with_inductive check_ind
  (inductive_sound : forall (Σ : global_env_ext) decls (formed : wf Σ)
   (translated : trans_global_decls Σ.1.(declarations) = Some decls)
   (hretroW : RetroknowledgeWellformed Σ) kn raw checked,
   direct_freshb kn decls = true ->
   raw.(Ast.Env.ind_universes) = Σ.2 ->
   check_ind (direct_raw_ext Σ decls) kn raw ↦ Some checked ->
   ∥ ∑ md, on_inductive (lift_typing typing) Σ kn md *
     (trans_minductive_body kn md = Some checked) * (md.(ind_universes) = Σ.2) *
     inductive_surface md ∥)
  ds decls
  (wfds:on_global_decls (lift_typing typing) univs retro ds)
  (translated:trans_global_decls ds=Some decls)
  (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro))
  (surface:surface_inductives (mk_global_env univs ds retro)) kn raw checked
  (execution:direct_global_declaration_with_flags cf (direct_completed_guard guard) check_ind
   univs retro decls kn raw ↦ Some checked) :
  ∥ ∑ d,on_global_decls_data (lift_typing typing) univs retro ds kn d *
   (trans_global_decl kn d=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) *
   surface_inductives (mk_global_env univs ((kn,d)::ds) retro) ∥.
Proof.
  exact (nested_kernel_declaration_sound_at ds (fun φ => resources_at guard resources _)
    check_ind (fun Σ raws _ => inductive_sound Σ raws) decls wfds translated hretro
    surface kn raw checked execution).
Qed.

Lemma nested_kernel_declaration_sound ds decls
  (wfds:on_global_decls (lift_typing typing) univs retro ds)
  (translated:trans_global_decls ds=Some decls)
  (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro))
  (surface:surface_inductives (mk_global_env univs ds retro)) kn raw checked
  (execution : direct_global_declaration_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard positivity)
    univs retro decls kn raw ↦ Some checked) :
  ∥ ∑ d,on_global_decls_data (lift_typing typing) univs retro ds kn d *
    (trans_global_decl kn d=Some checked) *
    retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) *
    surface_inductives (mk_global_env univs ((kn,d)::ds) retro) ∥.
Proof.
  refine (nested_kernel_declaration_sound_with_inductive (check_inductive_with_flags cf guard positivity)
    _ ds decls wfds translated hretro surface kn raw checked execution).
  intros Σ prefix formed erased retro_wf name block result _ own observed.
  exact (nested_inductive_sound guard resources positivity psound Σ prefix formed erased
    name block result own (hretroW := retro_wf) observed).
Qed.

Theorem nested_kernel_declarations_sound raws checked
  (execution : direct_global_declarations_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard positivity)
    univs retro raws ↦ Some checked) :
  ∥ ∑ ds,on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds=Some checked) *
    retroknowledge_wellformed_env (mk_global_env univs ds retro) *
    surface_inductives (mk_global_env univs ds retro) ∥.
Proof.
  induction raws as [|[kn raw] rest ih] in checked,execution |- *.
  - destruct execution as [domain finished]. specialize (finished domain). cbn in finished. injection finished as <-.
    apply sq. exists []; split; [split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil]|].
    intros kn' m. discriminate.
  - cbn[direct_global_declarations_with_flags] in execution.
    apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
    apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
    destruct returned as [domain finished]. specialize (finished domain). cbn in finished. injection finished as <-.
    destruct (ih decls computed) as [[ds [[[wfds translated] hretro] surface]]].
    destruct (nested_kernel_declaration_sound ds decls wfds translated hretro surface kn raw head accepted) as [[d [[[typed erased] hretro'] surface']]].
    apply sq. exists((kn,d)::ds). split; [split; [split; [constructor; assumption|now apply trans_global_declarations_cons]|exact hretro']|exact surface'].
Qed.
End Correctness.

Theorem nested_kernel_environment_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
  (resources : direct_inductive_resources guard) positivity (psound : template_positivity_sound positivity) raw checked
  (execution:nested_kernel_environment_with_flags cf guard positivity raw ↦ Some checked) :
  ∥ ∑ Σ,(wf Σ * Box (trans_global_env Σ=Some checked)) * Box (retroknowledge_wellformed_env Σ) ∥.
Proof.
  unfold nested_kernel_environment_with_flags,direct_global_environment_with_flags in execution.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
  2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
  apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
  destruct returned as [domain finished]. specialize (finished domain). cbn in finished. injection finished as <-.
  destruct (nested_kernel_declarations_sound guard resources positivity psound raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
    univs raw.(Ast.Env.declarations) decls computed) as [[sources [[[wfdecls translated] hretro] _]]].
  apply sq. exists(mk_global_env raw.(Ast.Env.universes) sources raw.(Ast.Env.retroknowledge)). split; [split|exact (box hretro)].
  - exact (box univs,wfdecls).
  - apply box. unfold trans_global_env. cbn[declarations universes retroknowledge]. now rw translated.
Qed.


(** ** Refinement of definedness

    [nested_run_refines fine coarse]: every completed run of [coarse] is
    matched by a completed run of [fine] that either rejects or returns the
    same answer. A positivity check refining the base check
    ([template_positivity_refines]) yields a kernel run refining the base
    kernel run; in particular the refined run is defined whenever the base
    run is. *)
From MetaRocq.SafeChecker Require Import TemplateUniformityPrimitives.
Import TemplateStaged TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck TemplateDirectArityCheck TemplateIndCheck TemplateConversionEnvironmentModel TemplateNestedPositivitySoundness TemplateDirectInductiveCorrectness TemplateDirectEnvCheck TemplateDirectCheckCompleteness TemplateDirectCheckEliminations TemplateDirectInductive.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction PCUICToTemplateVariance PCUICToTemplateRecArgs.

Definition nested_run_refines {A} (fine coarse:partial(option A)) : Prop :=
  forall result, coarse ↦ result -> exists result', fine ↦ result' /\ (result' = None \/ result' = result).

Lemma nested_run_refines_refl {A} (p:partial(option A)) : nested_run_refines p p.
Proof. intros result run. exists result. split; [exact run|now right]. Qed.

Lemma nested_run_refines_bind {A B} (p' p:partial(option A)) (k' k:A->partial(option B))
  (prior:nested_run_refines p' p)
  (later:forall x, p ↦ Some x -> nested_run_refines (k' x) (k x)) :
  nested_run_refines (direct_bind p' k') (direct_bind p k).
Proof.
  intros result execution. unfold direct_bind in execution.
  apply nested_partial_bind_inv in execution as [answer [computed continued]].
  destruct(prior answer computed) as [answer' [computed' related]].
  destruct related as [same|same]; subst answer'.
  - exists None. split; [unfold direct_bind; eapply hasdef_bind;[exact computed'|apply hasdef_ret]|now left].
  - destruct answer as [x|].
   + destruct(later x computed result continued) as [result' [continued' related]].
     exists result'. split; [unfold direct_bind; eapply hasdef_bind;[exact computed'|exact continued']|exact related].
   + exists None. split; [unfold direct_bind; eapply hasdef_bind;[exact computed'|apply hasdef_ret]|now left].
Qed.

Lemma nested_run_refines_defined {A} (fine coarse:partial(option A)) :
  nested_run_refines fine coarse -> defined coarse -> defined fine.
Proof.
  intros refines domain.
  destruct (refines _ (proj2(hasdef_equiv _ _ domain) eq_refl)) as [result [[fine_domain _] _]].
  exact fine_domain.
Qed.

(** Lift refinement of two positivity checks to refinement of the corresponding inductive
    declaration checks. *)
Theorem nested_inductive_refines {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) fine coarse (refines : template_positivity_refines
      fine coarse)
    (Σ : global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn raw (own : raw.(Ast.Env.ind_universes) = Σ.2) :
  nested_run_refines (check_inductive_with_flags cf guard fine (direct_raw_ext Σ decls) kn raw)
    (check_inductive_with_flags cf guard coarse (direct_raw_ext Σ decls) kn raw).
Proof.
  assert (kernel : direct_kernel_assumptions).
  { destruct resources as [injectivity normalization comparison guarded].
    exact {| kernel_injectivity := injectivity; kernel_normalization := normalization;
      kernel_comparison := comparison |}. }
  unfold check_inductive_with_flags, check_inductive_with_arities_and_flags, direct_raw_ext, direct_prefix. cbv zeta. cbn.
  unfold direct_prepared_arities_worker_with_cumulativity.
  rewrite direct_arities_with_prepared_universes own.
  apply nested_run_refines_bind; [apply nested_run_refines_refl|].
  intros signature arities.
  pose proof (formed_arities := nested_direct_prepared_arities_formation guard resources Σ decls
    wfΣ translated kn raw own signature
    ltac:(unfold direct_prepared_arities_worker_with_cumulativity; rw direct_arities_with_prepared_universes own;
      exact arities)).
  apply nested_run_refines_bind; [apply nested_run_refines_refl|].
  intros bodies checked.
  cbv beta.
  destruct (template_inductive_formation_okb kn (direct_finished_block signature bodies)) eqn:formation;
    [|apply nested_run_refines_refl].
  rewrite check_prepared_inductive_bodies_prepare in checked.
  destruct (nested_checked_bodies_formation guard resources Σ decls wfΣ translated kn raw signature bodies own formed_arities checked formation)
    as [[md [[[[[[wfAr fresh] erased] own_md] checked_bodies] _] _]]].
  intros result execution.
  apply nested_partial_bind_inv in execution as [answer [accepted returned]].
  destruct (refines Σ wfΣ hretroW kernel kn md wfAr fresh decls translated _
    erased own_md checked_bodies answer accepted) as [answer' [accepted' agrees]].
  destruct answer'.
  - specialize (agrees eq_refl). subst answer.
    exists result. split; [eapply hasdef_bind; eassumption | now right].
  - exists None. split; [eapply hasdef_bind; [exact accepted'|apply hasdef_ret]|now left].
Qed.

Section RefinedEnvironment.

Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
  (resources:direct_inductive_resources guard)
  fine coarse (refines : template_positivity_refines fine coarse) (psound : template_positivity_sound coarse)
  (univs:ContextSet.t) (retro:Retroknowledge.t) (hunivs:on_global_univs univs).

Lemma nested_declaration_refines ds decls
  (wfds:on_global_decls (lift_typing typing) univs retro ds)
  (translated:trans_global_decls ds=Some decls)
  (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw :
  nested_run_refines
  (direct_global_declaration_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard fine) univs retro decls kn raw)
  (direct_global_declaration_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard coarse) univs retro decls kn raw).
Proof.
  destruct raw as [rawc|rawm]; [apply nested_run_refines_refl|].
  unfold direct_global_declaration_with_flags. cbv zeta beta.
  destruct (direct_freshb kn decls); [|apply nested_run_refines_refl].
  match goal with |- nested_run_refines (if ?c then _ else _) _ => destruct c end; [|apply nested_run_refines_refl].
  apply nested_run_refines_bind; [|intros; apply nested_run_refines_refl].
  pose(Σ:=(mk_global_env univs ds retro,raw_universes_decl (Ast.Env.InductiveDecl rawm)):global_env_ext).
  assert(wfΣ:wf Σ) by exact (box hunivs,wfds).
  exact (nested_inductive_refines (hretroW:=retroknowledge_wellformed_of_env Σ hretro) guard resources fine coarse refines
    Σ decls wfΣ translated kn rawm eq_refl).
Qed.

Lemma nested_declarations_refines raws :
  nested_run_refines
  (direct_global_declarations_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard fine) univs retro raws)
  (direct_global_declarations_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard coarse) univs retro raws).
Proof.
  induction raws as [|[kn raw] rest ih]; [apply nested_run_refines_refl|].
  cbn[direct_global_declarations_with_flags]. apply nested_run_refines_bind; [exact ih|].
  intros decls computed.
  destruct (nested_kernel_declarations_sound guard resources coarse psound univs retro hunivs rest decls computed)
    as [[ds [[[wfds translated] hretro] _]]].
  apply nested_run_refines_bind; [exact (nested_declaration_refines ds decls wfds translated hretro kn raw)|].
  intros. apply nested_run_refines_refl.
Qed.
End RefinedEnvironment.

(** Lift positivity refinement from individual declaration checks to the environment
    checker. *)
Theorem nested_kernel_environment_refines {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
  (resources:direct_inductive_resources guard)
  fine coarse (refines : template_positivity_refines fine coarse) (psound : template_positivity_sound coarse) raw :
  nested_run_refines (nested_kernel_environment_with_flags cf guard fine raw) (nested_kernel_environment_with_flags cf guard coarse raw).
Proof.
  unfold nested_kernel_environment_with_flags, direct_global_environment_with_flags.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad]; [|apply nested_run_refines_refl].
  apply nested_run_refines_bind; [|intros; apply nested_run_refines_refl].
  exact (nested_declarations_refines guard resources fine coarse refines psound _ _ univs raw.(Ast.Env.declarations)).
Qed.

(** ** Uniform simulation

    An accepted run of the base check whose output passes the
    recorded-prefix uniform-parameter validation is also an accepted run of
    the uniform check, with the same output. The uniform check is applied to
    the completed block against the same prefix and universe constraints. *)
From MetaRocq.SafeChecker Require Import TemplateUniformityPrimitives.
Import PCUICToTemplateVariance PCUICToTemplateRecArgs TemplateDirectInductive TemplateDirectCheck TemplateDirectEnvCheck TemplateStaged
  TemplateDeclarationUniformity TemplateNestedUniformPositivity.

Section UniformSimulation.

Context (base : template_positivity_check).


Lemma nested_uniform_inductive_simulation (cf : checker_flags) guard (env:Ast.Env.global_env_ext) kn raw out
  (execution : check_inductive_with_flags cf guard base env kn raw ↦ Some out)
  (accepted:declaration_uniform_block env.1.(Ast.Env.declarations)
    {| positivity_use_cumulativity := @use_cumulativity cf; positivity_global_constraints := env.1.(Ast.Env.universes).2;
      positivity_retroknowledge := env.1.(Ast.Env.retroknowledge) |} kn out ↦ true) :
  check_inductive_with_flags cf guard (nested_uniform_positivity_check base) env kn raw ↦ Some out.
Proof.
  unfold check_inductive_with_flags, check_inductive_with_arities_and_flags
    in execution |- *. cbv zeta in execution |- *.
  apply nested_direct_bind_some_inv in execution as [signature [arity rest]].
  apply nested_direct_bind_some_inv in rest as [bodies [checked final]].
  cbv beta zeta in final.
  destruct (template_inductive_formation_okb kn (direct_finished_block signature bodies)) eqn:formation.
  2:{ apply uniform_return_observation in final. discriminate. }
  apply uniform_bind_observation in final as [[|] [positive returned]];
    apply uniform_return_observation in returned; [injection returned as <-|discriminate].
  eapply direct_bind_some; [exact arity|].
  eapply direct_bind_some; [exact checked|]. cbv beta. rewrite formation.
  eapply hasdef_bind with (w := true); [|apply hasdef_ret].
  unfold nested_uniform_positivity_check.
  eapply hasdef_bind; [exact positive|exact accepted].
Qed.

Lemma nested_uniform_declaration_simulation sprop guard iguard univs retro decls kn raw out
  (execution : direct_global_declaration sprop guard (check_inductive sprop iguard base) univs retro decls kn raw ↦ Some out)
  (accepted:match out with
    | Ast.Env.InductiveDecl md =>
      declaration_uniform_block decls {| positivity_use_cumulativity := true; positivity_global_constraints := univs.2; positivity_retroknowledge := retro |} kn md ↦ true
    | Ast.Env.ConstantDecl _ => True end) :
  direct_global_declaration sprop guard (check_inductive sprop iguard (nested_uniform_positivity_check base))
    univs retro decls kn raw ↦ Some out.
Proof.
  unfold direct_global_declaration, direct_global_declaration_with_flags in execution |- *. cbv zeta in execution |- *.
  revert execution. destruct (direct_freshb kn decls) eqn:fresh;
    [|intros [domain impossible]; discriminate (impossible domain)].
  match goal with |- context[if ?test then _ else _] => destruct test end;
    [|intros [domain impossible]; discriminate (impossible domain)].
  destruct raw as [rawc|rawm]; [exact id|]. intro execution.
  apply nested_direct_bind_some_inv in execution as [checked [computed returned]].
  apply uniform_return_observation in returned. injection returned as <-.
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (nested_uniform_inductive_simulation (cumulative_checker_flags sprop) _ (direct_prefix univs retro decls, raw_universes_decl (Ast.Env.InductiveDecl rawm)) _ _ _ computed accepted).
Qed.

Lemma nested_uniform_declarations_simulation sprop guard iguard univs retro raws outs
  (execution : direct_global_declarations sprop guard (check_inductive sprop iguard base) univs retro raws ↦ Some outs)
  (accepted:declaration_uniform_environment_observations
    {| positivity_use_cumulativity := true; positivity_global_constraints := univs.2; positivity_retroknowledge := retro |} outs) :
  direct_global_declarations sprop guard (check_inductive sprop iguard (nested_uniform_positivity_check base))
    univs retro raws ↦ Some outs.
Proof.
  induction raws as [|[kn raw] rest ih] in outs, execution, accepted |- *; [exact execution|].
  cbn [direct_global_declarations direct_global_declarations_with_flags] in execution |- *.
  apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
  apply nested_direct_bind_some_inv in remaining as [head [declared returned]].
  apply uniform_return_observation in returned. injection returned as <-.
  destruct accepted as [prefix current].
  eapply direct_bind_some; [exact (ih decls computed prefix)|].
  eapply direct_bind_some; [|apply hasdef_ret].
  apply (nested_uniform_declaration_simulation _ _ _ _ _ _ _ _ _ declared).
  destruct head; exact current.
Qed.

Theorem nested_uniform_environment_simulation sprop guard raw checked
  (execution:nested_kernel_environment sprop guard base raw ↦ Some checked)
  (validated:declaration_uniform_environment_observations
    {| positivity_use_cumulativity := true; positivity_global_constraints := checked.(Ast.Env.universes).2;
      positivity_retroknowledge := checked.(Ast.Env.retroknowledge) |} checked.(Ast.Env.declarations)) :
  nested_kernel_environment sprop guard (nested_uniform_positivity_check base) raw ↦ Some checked.
Proof.
  unfold nested_kernel_environment, nested_kernel_environment_with_flags,
    direct_global_environment_with_flags in execution |- *.
  revert execution. destruct (on_global_univs_dec _);
    [|intros [domain impossible]; discriminate (impossible domain)]. intro execution.
  apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
  apply uniform_return_observation in returned. injection returned as <-.
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (nested_uniform_declarations_simulation _ _ _ _ _ _ _ computed validated).
Qed.
End UniformSimulation.

(** ** Public partial API

    The production kernel checks nested positivity and recorded-prefix
    uniform parameters in one per-body positivity link
    ([template_uniform_positivity_check]). Running the checker does not
    require a kernel certificate or a proof that this input terminates.
    [None] is a completed refusal; absence of a result is not [None]. *)
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCorrectness.
(** A uniform-positive environment is also production-positive. Typing of
    terms is independent of the positivity criterion, so the remaining
    premises of typed guard correspondence are shared. *)
Lemma uniform_guard_blocks {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {tgc : TemplateGuardChecker}
    (blocks : @direct_kernel_blocks cf gc pcuic_positivity_criterion tgc) :
    @direct_kernel_blocks cf gc
      (uniform_comparison_positivity_criterion (convSpec0 typing)) tgc.
Proof.
  intros Σ ds well. exact (blocks Σ ds (wf_uniform_production _ well)).
Qed.

Definition uniform_guard_correspondence {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {tgc : TemplateGuardChecker}
    (tgco : @TemplateGuardCorrespondence cf gc pcuic_positivity_criterion _ tgc) :
  @TemplateGuardCorrespondence cf gc
    (uniform_comparison_positivity_criterion (convSpec0 typing))
    uniform_comparison_positivity_stable tgc.
Proof.
  destruct tgco as [sound complete]. constructor.
  - intros Σ ds is_cofix Γ mfix wfΣ.
    exact (sound Σ ds is_cofix Γ mfix (wf_uniform_production _ wfΣ)).
  - intros Σ ds is_cofix Γ mfix wfΣ.
    exact (complete Σ ds is_cofix Γ mfix (wf_uniform_production _ wfΣ)).
Defined.

Definition uniform_guard_obligations {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}{tgc:TemplateGuardChecker}
  (tgob:@TemplateGuardObligations cf gc pcuic_positivity_criterion _ tgc) :
  @TemplateGuardObligations cf gc (uniform_comparison_positivity_criterion (convSpec0 typing))
   uniform_comparison_positivity_stable tgc.
Proof. destruct tgob as [obligations]. constructor. exact obligations. Defined.

Definition run_template_nested_kernel_environment_with_flags {tgc:TemplateGuardChecker}
  flags raw : partial (option Ast.Env.global_env) :=
  nested_kernel_environment_with_flags flags template_recursive_guard template_uniform_positivity_check raw.

Definition run_template_nested_kernel_environment {tgc:TemplateGuardChecker} sprop :=
  run_template_nested_kernel_environment_with_flags (cumulative_checker_flags sprop).

Theorem run_template_nested_kernel_environment_with_flags_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
  cf raw (certificate : direct_kernel_environment_certificate_with_flags cf) checked :
  run_template_nested_kernel_environment_with_flags cf raw ↦ Some checked ->
  ∥ ∑ Σ,
  @wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
  Box (trans_global_env Σ=Some checked)∥.
Proof.
  intro computed. destruct certificate as [gcc blocks assumptions].
  destruct(nested_kernel_environment_sound (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) template_recursive_guard
   (block_guard_resources (pst := uniform_comparison_positivity_stable)
     (uniform_guard_blocks (gcc := gcc) blocks) (uniform_kernel_assumptions (gcc := gcc) assumptions))
   template_uniform_positivity_check template_uniform_positivity_sound raw checked computed)
   as [[Σ [[wellformed translated] _]]].
  apply sq. exists Σ. now split.
Qed.

Theorem run_template_nested_kernel_environment_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
  sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
  run_template_nested_kernel_environment sprop raw ↦ Some checked ->
  ∥∑ (cf:checker_flags)Σ,
  @wf (uniform_comparison_positivity_criterion(convSpec0 typing)) cf gc Σ *
  Box (trans_global_env Σ=Some checked)∥.
Proof.
  intro computed.
  destruct (run_template_nested_kernel_environment_with_flags_uniform_sound
    (cumulative_checker_flags sprop) raw certificate checked computed) as [[Σ sound]].
  apply sq. exists (cumulative_checker_flags sprop), Σ. exact sound.
Qed.

Theorem run_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
  sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
  run_template_nested_kernel_environment sprop raw ↦ Some checked ->
  ∥ ∑ (cf:checker_flags) Σ,wf Σ * Box (trans_global_env Σ=Some checked) ∥.
Proof.
  intro computed.
  destruct(run_template_nested_kernel_environment_uniform_sound sprop raw certificate checked computed)
   as [[cf [Σ [wellformed translated]]]].
  apply sq. exists cf,Σ. split; [exact (wf_uniform_production _ wellformed)|exact translated].
Qed.

(** Criterion-generic acceptance: see
    [check_template_kernel_environment_criterion_sound]. *)
Theorem run_template_nested_kernel_environment_criterion_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
  {pc:PositivityCriterion} (accepts:forall cf,@accepts_production_positivity cf gc pc)
  sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
  run_template_nested_kernel_environment sprop raw ↦ Some checked ->
  ∥ ∑ (cf:checker_flags) Σ,@wf pc cf gc Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
  intro computed.
  destruct(run_template_nested_kernel_environment_sound sprop raw certificate checked computed) as [[cf [Σ [wfΣ [translated]]]]].
  apply sq. exists cf,Σ. split;[exact(wf_production_transfer(accepts cf) Σ wfΣ)|exact translated].
Qed.

(** Compatibility value API for callers that already have definedness of
    this particular run. This is not the entry point for arbitrary inputs;
    erasing its proof arguments does not discharge their logical obligations. *)
Definition check_template_nested_kernel_environment_with_flags
    {gc : GuardChecker} {tgc : TemplateGuardChecker} cf raw
    (_ : direct_kernel_environment_certificate_with_flags cf)
    (terminates : defined (run_template_nested_kernel_environment_with_flags cf raw)) :
    option Ast.Env.global_env :=
  value (run_template_nested_kernel_environment_with_flags cf raw) terminates.

Definition check_template_nested_kernel_environment
    {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop :=
  @check_template_nested_kernel_environment_with_flags gc tgc (cumulative_checker_flags sprop).

Theorem check_template_nested_kernel_environment_with_flags_sound
    {gc : GuardChecker} {tgc : TemplateGuardChecker} cf raw certificate terminates checked :
  check_template_nested_kernel_environment_with_flags cf raw certificate terminates = Some checked ->
  ∥ ∑ Σ, @wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
    Box (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted.
  exact (run_template_nested_kernel_environment_with_flags_uniform_sound cf raw certificate checked
    (proj2 (hasdef_equiv _ _ terminates) accepted)).
Qed.

Theorem check_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
  sprop raw certificate terminates checked :
  check_template_nested_kernel_environment sprop raw certificate terminates=Some checked ->
  ∥ ∑ (cf:checker_flags) Σ,wf Σ * Box (trans_global_env Σ=Some checked) ∥.
Proof.
  intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ terminates) accepted).
  exact(run_template_nested_kernel_environment_sound sprop raw certificate checked computed).
Qed.

(** Acceptance of the production kernel, through its base check. *)
Theorem run_template_nested_kernel_environment_acceptance {tgc:TemplateGuardChecker} sprop raw checked:
  nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw ↦ Some checked ->
  declaration_uniform_environment_observations
    {| positivity_use_cumulativity := true; positivity_global_constraints := checked.(Ast.Env.universes).2;
      positivity_retroknowledge := checked.(Ast.Env.retroknowledge) |} checked.(Ast.Env.declarations) ->
  run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof. exact (nested_uniform_environment_simulation _ sprop _ raw checked). Qed.

(** * TemplateNestedKernelView *)

(** Successful nested checks have the same syntactic view as ordinary checks.
    Only the acceptance predicate for positivity changes. No termination
    hypothesis is needed to invert an accepted partial execution. *)
Import utils.
Import config BasicAst Universes.
Import TemplateKernelView TemplatePositivitySpecification TemplateInductiveCheck
  TemplateNestedPositivityInstance TemplateDirectInductive TemplateDirectEnvCheck
  TemplateDirectArityCheck TemplateDirectCheck TemplateStaged TemplateGuardSpecification
  PCUICEnvUniverses.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICToTemplateVariance PCUICToTemplateRecArgs.
Import TemplateDeclarationUniformity.
Set Default Goal Selector "!".


Lemma nested_kernel_inductive_bodies_inv ds prefix levels constraints valid_sort guard kn signature i
    bodies raws checked :
  check_inductive_bodies ds prefix levels constraints valid_sort guard kn signature i bodies raws ↦ Some checked ->
  checked = kernel_bodies_view ds (direct_instanceb levels constraints) kn
    #|signature.(signature_bodies)| #|signature.(signature_params)|
    (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
    signature.(signature_params) signature.(signature_npars) signature.(signature_finite) i bodies raws.
Proof.
  induction bodies as [|body bodies ih] in i, raws, checked |- *; destruct raws as [|raw raws];
    cbn [check_inductive_bodies kernel_bodies_view]; intros h;
    try kernel_none.
  - apply kernel_ret_inv in h. now injection h as <-.
  - apply kernel_direct_bind_inv in h as [one [hone h]].
    apply kernel_direct_bind_inv in h as [rest [hrest h]].
    apply kernel_ret_inv in h. injection h as <-. f_equal; [|exact (ih _ _ _ hrest)].
    unfold TemplateInductiveCheck.check_inductive_body in hone.
    apply kernel_direct_bind_inv in hone as [datas [hdatas hone]].
    unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in hone.
    destruct (_ && _ && _); [|kernel_none].
    apply kernel_ret_inv in hone. injection hone as <-.
    pose proof (samectors := kernel_staged_constructors_inv prefix.(positivity_use_cumulativity) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdatas).
    unfold direct_finished_body, kernel_body_view, direct_staged_projection_metadata.
    rw samectors.
    unfold TemplateDirectInductive.ninds, TemplateDirectInductive.params, TemplateDirectInductive.u.
    f_equal. unfold direct_projection_metadata.
    match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma nested_kernel_inductive_inv_with_flags (flags : checker_flags) guard positivity (env : Ast.Env.global_env_ext) kn raw checked :
  check_inductive_with_flags flags guard positivity env kn raw ↦ Some checked ->
  checked = kernel_inductive_view env.1.(Ast.Env.universes) env.1.(Ast.Env.declarations) kn raw /\
  kernel_decl_ok (Ast.Env.InductiveDecl raw).
Proof.
  unfold check_inductive_with_flags,check_inductive_with_arities_and_flags. cbv zeta.
  unfold direct_prepared_arities_worker_with_cumulativity. rw direct_arities_with_prepared_universes. intros h.
  apply kernel_direct_bind_inv in h as [signature [hsignature h]].
  apply kernel_arities_inv in hsignature as [-> hok].
  apply kernel_direct_bind_inv in h as [bodies [hbodies h]].
  rw check_prepared_inductive_bodies_prepare in hbodies.
  destruct (template_inductive_formation_okb _ _); [|kernel_none].
  apply kernel_bind_inv in h as [[|] [_ h]]; [|kernel_none].
  apply kernel_ret_inv in h. injection h as <-.
  apply nested_kernel_inductive_bodies_inv in hbodies as ->.
  split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_inductive_inv sprop guard positivity (env : Ast.Env.global_env_ext) kn raw checked :
  check_inductive sprop guard positivity env kn raw ↦ Some checked ->
  checked = kernel_inductive_view env.1.(Ast.Env.universes) env.1.(Ast.Env.declarations) kn raw /\
  kernel_decl_ok (Ast.Env.InductiveDecl raw).
Proof. exact (nested_kernel_inductive_inv_with_flags (cumulative_checker_flags sprop) guard positivity env kn raw checked). Qed.

Lemma nested_kernel_global_declaration_inv_with_flags (flags : checker_flags) guard iguard positivity univs retro decls kn raw d :
  direct_global_declaration_with_flags flags guard (check_inductive_with_flags flags iguard positivity) univs retro decls kn raw ↦ Some d ->
  d = kernel_decl_view univs retro decls kn raw /\ kernel_decl_ok raw.
Proof.
  unfold direct_global_declaration_with_flags. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs). intros h.
  destruct (direct_freshb _ _); [|kernel_none].
  destruct (on_udecl_dec _ _); [|kernel_none].
  destruct raw as [c|m].
  - cbn [kernel_decl_view]. destruct (direct_registered_tags retro kn).
    + apply kernel_direct_bind_inv in h as [? [_ h]].
      apply kernel_ret_inv in h. injection h as <-. split; [rw direct_constant_view_shared_eq; reflexivity|exact I].
    + destruct forallb; [|kernel_none].
      apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|exact I].
  - apply kernel_direct_bind_inv in h as [checked [hchecked h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_inductive_inv_with_flags in hchecked as [-> hok]. split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_global_declaration_inv sprop guard iguard positivity univs retro decls kn raw d :
  direct_global_declaration sprop guard (check_inductive sprop iguard positivity) univs retro decls kn raw ↦ Some d ->
  d = kernel_decl_view univs retro decls kn raw /\ kernel_decl_ok raw.
Proof.
  exact (nested_kernel_global_declaration_inv_with_flags (cumulative_checker_flags sprop)
    guard iguard positivity univs retro decls kn raw d).
Qed.

Lemma nested_kernel_global_declarations_inv_with_flags (flags : checker_flags) guard iguard positivity univs retro raws ds :
  direct_global_declarations_with_flags flags guard (check_inductive_with_flags flags iguard positivity) univs retro raws ↦ Some ds ->
  ds = kernel_decls_view univs retro raws /\ Forall (fun kd => kernel_decl_ok kd.2) raws.
Proof.
  induction raws as [|[kn raw] rest ih] in ds |- *; cbn [direct_global_declarations_with_flags kernel_decls_view].
  - intros h. apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|constructor].
  - intros h. apply kernel_direct_bind_inv in h as [decls [hdecls h]].
    apply ih in hdecls as [-> hok].
    apply kernel_direct_bind_inv in h as [d [hd h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_global_declaration_inv_with_flags in hd as [-> hd]. split; [reflexivity|now constructor].
Qed.

Lemma nested_kernel_global_declarations_inv sprop guard iguard positivity univs retro raws ds :
  direct_global_declarations sprop guard (check_inductive sprop iguard positivity) univs retro raws ↦ Some ds ->
  ds = kernel_decls_view univs retro raws /\ Forall (fun kd => kernel_decl_ok kd.2) raws.
Proof.
  exact (nested_kernel_global_declarations_inv_with_flags (cumulative_checker_flags sprop)
    guard iguard positivity univs retro raws ds).
Qed.

Lemma nested_kernel_environment_inv_with_flags (flags : checker_flags) guard positivity raw Σt :
  nested_kernel_environment_with_flags flags guard positivity raw ↦ Some Σt -> Σt = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
  unfold nested_kernel_environment_with_flags,
    direct_global_environment_with_flags. intros h.
  destruct (on_global_univs_dec _); [|kernel_none].
  apply kernel_direct_bind_inv in h as [ds [hds h]].
  apply kernel_ret_inv in h. injection h as <-.
  apply nested_kernel_global_declarations_inv_with_flags in hds as [-> hok]. split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_environment_inv sprop guard positivity raw Σt :
  nested_kernel_environment sprop guard positivity raw ↦ Some Σt -> Σt = kernel_env_view raw /\ kernel_env_ok raw.
Proof. exact (nested_kernel_environment_inv_with_flags (cumulative_checker_flags sprop) guard positivity raw Σt). Qed.


Theorem run_template_nested_kernel_environment_with_flags_view {tgc : TemplateGuardChecker}
    (flags : checker_flags) raw checked :
  run_template_nested_kernel_environment_with_flags flags raw ↦ Some checked ->
  checked = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
  intro computed. exact (nested_kernel_environment_inv_with_flags _ _ _ _ _ computed).
Qed.

Theorem run_template_nested_kernel_environment_view {tgc : TemplateGuardChecker}
    sprop raw checked :
  run_template_nested_kernel_environment sprop raw ↦ Some checked ->
  checked = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
  intro computed. exact (nested_kernel_environment_inv _ _ _ _ _ computed).
Qed.

(** * TemplateNestedKernelExecution *)

(** Completed checking of a well-formed nested environment returns its exact
    erasure. The public API also requires successful recorded-prefix validation.
    The core completeness result is retained separately. Definedness is supplied separately; all typing/normalization and guard
    resources are the existing kernel contract. *)
Import PCUICPrimitiveFree.
Import TemplateDirectKernelCompleteness.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICToTemplate.
Import TemplateGuardSpecification TemplateDirectInductiveCorrectness TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectCheckCompleteness TemplateDirectConversionModel TemplateStaged PCUICEnvUniverses TemplateEnvWalk PCUICIndProjCheck.
Import TemplateGuardSpecificationCompleteness.
Import Util Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateNestedInductive TemplatePositivitySpecification TemplateInductiveCheck
  TemplateNestedPositivityInstance TemplateNestedPositivitySoundness
  TemplateNestedPositivityChecker.
Import PCUICCumulativitySpec.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.

(** Completeness of a positivity check is relative to a condition on the
    inductive blocks, checked at their own prefix ([nested_env_condition]).
    For the production check the condition is fixpoint-freedom with
    decreasing openings ([nested_env_fixfree]). *)
Definition nested_decl_condition {cf : checker_flags} (condition : template_positivity_condition) univs retro ds kn d : Type :=
  match d with
  | InductiveDecl md =>
      match trans_global_decls ds with
      | Some decls => condition
          (mk_global_env univs ds retro, universes_decl_of_decl (InductiveDecl md))
          (nested_checked_declarations decls kn md) kn md
      | None => unit
      end
  | ConstantDecl _ => unit
  end.

Fixpoint nested_decls_condition {cf : checker_flags} condition univs retro (ds : global_declarations) : Type :=
  match ds with
  | [] => unit
  | (kn, d) :: ds => nested_decl_condition condition univs retro ds kn d * nested_decls_condition condition univs retro ds
  end.
Definition nested_env_condition {cf : checker_flags} condition (Σ : global_env) : Type :=
  nested_decls_condition condition Σ.(universes) Σ.(retroknowledge) Σ.(declarations).
Definition nested_env_fixfree {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env) : Type :=
  nested_env_condition nested_fixfree_condition Σ.

(** Well-formedness under the uniform criterion discharges the uniform part
    of the completeness condition: every constructor of a checked block has
    the recorded shape ([cstr_eq]) and a uniform type (the uniform half of
    its positivity). *)
Import TemplateNestedUniformPositivity.
From MetaRocq.PCUIC Require Import PCUICUniformDeclaration.

Lemma nested_wf_decls_condition {cf : checker_flags} {gc : GuardChecker} condition
    univs retro ds
    (wfds : on_global_decls (pc := uniform_comparison_positivity_criterion (convSpec0 typing))
      (lift_typing typing) univs retro ds)
    (fixfree : nested_decls_condition condition univs retro ds) :
  nested_decls_condition (nested_uniform_condition condition) univs retro ds.
Proof.
  induction ds as [|[kn d] ds ih] in wfds, fixfree |- *; [exact tt|].
  inversion wfds as [|? ? ? wftail data]; subst.
  destruct fixfree as [free frees]. split; [|exact (ih wftail frees)].
  destruct d as [c | md]; [exact tt|]. cbn [nested_decl_condition] in free |- *.
  destruct (trans_global_decls ds) as [decls|]; [|exact tt].
  split; [exact free|]. apply forall_nth_error_Alli. intros i body member.
  pose proof (on_global_decl_d _ _ _ _ _ _ data) as typed. cbn in typed.
  pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives typed) member) as typed_body. cbn in typed_body.
  pose proof (uniform_positivity_constructors _ _ _ typed) as positive.
  pose proof (Alli_nth_error _ _ _ _ _ _ positive member) as body_positive.
  unfold positive_inductive_body in body_positive |- *.
  pose proof (onConstructors typed_body) as constructors.
  revert body_positive.
  induction constructors as [|cd levels cds levelss head tail ih']; intro body_positive; [constructor|].
  constructor; [|exact (ih' (TemplateDirectInductive.All_tl body_positive))].
  split; [split; [constructor; reflexivity|]|].
  - exists body.(ind_sort). exact (cstr_eq head).
  - exact (snd (TemplateDirectInductive.All_hd body_positive)).
Qed.

Lemma nested_wf_uniform_condition {cf:checker_flags}{gc:GuardChecker} {condition} (Σ:global_env)
  (valid:wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ)
  (fixfree:nested_env_condition condition Σ) :
  nested_env_condition (nested_uniform_condition condition) Σ.
Proof. exact (nested_wf_decls_condition condition _ _ _ valid.2 fixfree). Qed.

Lemma nested_ordinary_decls_condition {cf : checker_flags} univs retro ds
    (ordinary : TemplateDirectKernelCompleteness.direct_declarations_ordinary_positivity univs retro ds) :
  nested_decls_condition nested_ordinary_condition univs retro ds.
Proof.
  induction ds as [|[kn d] ds ih]; [exact tt|]. destruct ordinary as [rest current].
  split; [|exact (ih rest)]. destruct d as [c | md]; [exact tt|]. cbn [nested_decl_condition].
  destruct (trans_global_decls ds); [|exact tt].
  exact current.
Qed.

Section Complete.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  positivity condition (pcomplete : template_positivity_complete positivity condition)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).


Lemma nested_kernel_declaration_execution_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (fixfree : nested_decl_condition condition univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hprefix : retroknowledge_wellformed_env (mk_global_env univs ds retro)) :
  forall result,direct_global_declaration_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard positivity)
    univs retro decls kn raw ↦ result -> result=Some raw.
Proof.
  intros result execution.
  destruct d as [cd|md].
  - pose proof (computed := direct_base_kernel_declaration_complete guard resources complete univs retro hunivs
      ds decls wfds translated kn (ConstantDecl cd) raw valid tt erased hinv hprefix).
    cbn in erased. injection erased as <-.
    eapply direct_hasdef_unique; [exact execution|exact computed].
  - rename md into d.
  destruct valid as [fresh own universesValid valid].
  assert (freshb : direct_freshb kn decls = true) by (now apply (direct_freshb_spec _ _ _ translated)).
  assert (universes : raw_universes_decl raw = universes_decl_of_decl (InductiveDecl d)).
  { cbn in erased.
    destruct (trans_minductive_body kn d) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. exact (f_equal signature_universes (completed_mutual_signature_trans _ _ _ body)). }
  unfold direct_global_declaration_with_flags in execution. try rw direct_declaration_universes_prepare in execution. fold (on_udecl_dec univs) in execution. rw freshb in execution.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exfalso. apply bad. now rw universes. }
  pose (Σ := (mk_global_env univs ds retro, universes_decl_of_decl (InductiveDecl d)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  cbn in erased. destruct (trans_minductive_body kn d) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. cbn[raw_universes_decl]in execution.
    unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[value[checked returned]].
    assert(value=Some rawmd).
    { eapply (nested_inductive_execution_complete guard resources complete positivity condition pcomplete (hretroW := retroknowledge_wellformed_of_env Σ hprefix) Σ decls wfΣ translated
        kn d rawmd value eq_refl fresh universesValid valid (ltac:(cbn in fixfree; rw translated in fixfree; exact fixfree)) body). exact checked. }
    subst value. symmetry. eapply direct_hasdef_unique; [apply hasdef_ret|exact returned].
Qed.

Theorem nested_kernel_declarations_execution_complete ds raws
  (valid:on_global_decls(lift_typing typing)univs retro ds)
  (erased:trans_global_decls ds=Some raws)
  (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
    d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
  (fixfree:nested_decls_condition condition univs retro ds):
  forall result,direct_global_declarations_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard positivity)
  univs retro raws ↦ result->result=Some raws.
Proof.
  induction valid as[|ds kn d formed ih valid]in raws,erased,hretro,fixfree|-*; intros result execution.
  - cbn in erased. injection erased as <-. symmetry. eapply direct_hasdef_unique; [apply hasdef_ret|exact execution].
  - destruct fixfree as [here there].
    change(match option_map(fun d=>(kn,d))(trans_global_decl kn d),trans_global_decls ds with
      Some kd,Some ds=>Some(kd::ds)|_,_=>None end=Some raws)in erased.
    destruct (trans_global_decl kn d)as[raw|]eqn:decl,(trans_global_decls ds)as[rest|]eqn:tail; try discriminate.
    injection erased as <-. cbn[direct_global_declarations_with_flags]in execution. unfold direct_bind at 1 in execution.
    apply nested_partial_bind_inv in execution as[prefix[checked_tail remaining]].
    assert(prefix=Some rest)by(exact (ih rest eq_refl (fun kn' d' hin => hretro kn' d' (or_intror hin)) there prefix checked_tail)). subst prefix.
    cbn in remaining. unfold direct_bind in remaining.
    apply nested_partial_bind_inv in remaining as[head[checked_head returned]].
    assert(head=Some raw).
    { eapply nested_kernel_declaration_execution_complete; try eassumption.
      - exact (hretro kn d (or_introl eq_refl)).
      - exact (retroknowledge_wellformed_env_of_decls _ _ _ (fun kn' d' hin => hretro kn' d' (or_intror hin))). }
    subst head.
    symmetry. eapply direct_hasdef_unique; [apply hasdef_ret|exact returned].
Qed.
End Complete.

Theorem nested_kernel_environment_execution_complete
  {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}guard
  (resources:direct_inductive_resources guard)(complete:direct_inductive_guard_complete guard)
  positivity condition (pcomplete : template_positivity_complete positivity condition)
  Σ raw result(valid:wf Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
  (fixfree:nested_env_condition condition Σ):
  nested_kernel_environment_with_flags cf guard positivity raw ↦ result->result=Some raw.
Proof.
  intro execution. pose proof (hdecls := retroknowledge_wellformed_decls Σ hretro). destruct Σ as[univs ds retro].
  change(option_map(fun decls=>{|Ast.Env.universes:=univs; Ast.Env.declarations:=decls; Ast.Env.retroknowledge:=retro|})
    (trans_global_decls ds)=Some raw)in erased.
  destruct (trans_global_decls ds)as[decls|]eqn:translated; [|discriminate]. cbn in erased. injection erased as <-.
  unfold nested_kernel_environment_with_flags,direct_global_environment_with_flags in execution. cbn in execution.
  destruct (on_global_univs_dec univs)as[universes|bad]; [|exact (False_rect _(bad (unbox valid.1)))].
  unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[checked[computed returned]].
  assert(checked=Some decls).
  { exact (nested_kernel_declarations_execution_complete guard resources complete positivity condition pcomplete univs retro (unbox valid.1)
      ds decls valid.2 translated hdecls fixfree checked computed). }
  subst checked. symmetry. eapply direct_hasdef_unique; [apply hasdef_ret|exact returned].
Qed.



Import TemplateDeclarationUniformity.

(** Termination: the uniform run is defined whenever the base run (the
    nested kernel with the production positivity check alone) is defined.
    The uniform check refines the base check and is total on the typed
    constructors the kernel hands it. *)
Theorem run_template_nested_kernel_environment_terminates
  {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
  {tgc:TemplateGuardChecker}{tgco:TemplateGuardCorrespondence}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
  raw (terminates:defined(nested_kernel_environment_with_flags cf template_recursive_guard template_nested_positivity_check raw)) :
  defined(run_template_nested_kernel_environment_with_flags cf raw).
Proof.
  exact(nested_run_refines_defined _ _
   (nested_kernel_environment_refines template_recursive_guard (template_guard_resources assumptions)
     template_uniform_positivity_check template_nested_positivity_check
     template_uniform_positivity_refines template_nested_positivity_sound raw) terminates).
Qed.

Theorem check_template_nested_kernel_environment_complete
  {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
  {tgc:TemplateGuardChecker}{tgco:TemplateGuardCorrespondence}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
  Σ raw(valid:wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
  (fixfree:nested_env_fixfree Σ)(certificate:direct_kernel_environment_certificate_with_flags cf)
  (terminates:defined(run_template_nested_kernel_environment_with_flags cf raw)):
  check_template_nested_kernel_environment_with_flags cf raw certificate terminates=Some raw.
Proof.
  eapply(nested_kernel_environment_execution_complete (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
  (pst:=uniform_comparison_positivity_stable) template_recursive_guard
  (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_correspondence tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
  (template_guard_resources_complete
    (pc := uniform_comparison_positivity_criterion (convSpec0 typing))
    (pst := uniform_comparison_positivity_stable) (gcc := gcc)
    (tgco := uniform_guard_correspondence tgco)
    (tgob := uniform_guard_obligations tgob)
    (uniform_kernel_assumptions (gcc := gcc) assumptions))
  template_uniform_positivity_check (nested_uniform_condition nested_fixfree_condition)
  (nested_uniform_positivity_complete _ _ template_nested_positivity_complete) Σ raw _ valid erased hretro
  (nested_wf_uniform_condition Σ valid fixfree)).
  exact(proj2(hasdef_equiv _ _ terminates)eq_refl).
Qed.

Theorem check_template_nested_kernel_environment_correct
  {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
  {tgc:TemplateGuardChecker}{tgco:TemplateGuardCorrespondence}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
  raw(certificate:direct_kernel_environment_certificate_with_flags cf)
  (terminates:defined(run_template_nested_kernel_environment_with_flags cf raw)):
  (check_template_nested_kernel_environment_with_flags cf raw certificate terminates=Some raw ->
  ∥ ∑ Σ,ProofProduct (trans_global_env Σ = Some raw /\ retroknowledge_wellformed_env Σ)
      (wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ) ∥) /\
  (∥ ∑ Σ,ProofProduct (trans_global_env Σ = Some raw /\ retroknowledge_wellformed_env Σ)
      (wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ * nested_env_fixfree Σ) ∥ ->
  check_template_nested_kernel_environment_with_flags cf raw certificate terminates=Some raw).
Proof.
  split.
  - intro accepted. pose proof(proj2(hasdef_equiv _ _ _)accepted)as computed.
   destruct(nested_kernel_environment_sound (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
     (pst:=uniform_comparison_positivity_stable) template_recursive_guard
     (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_correspondence tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
     template_uniform_positivity_check template_uniform_positivity_sound raw raw computed)
     as [[Σ [[wellformed [translated]] [hretro]]]].
   apply sq. exists Σ. constructor; [now split|exact wellformed].
  - intros [[Σ [[erased hretro] [valid fixfree]]]].
   exact(check_template_nested_kernel_environment_complete assumptions Σ raw valid erased hretro fixfree certificate terminates).
Qed.

Theorem check_template_nested_kernel_environment_rejects
  {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
  {tgc:TemplateGuardChecker}{tgco:TemplateGuardCorrespondence}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
  raw(certificate:direct_kernel_environment_certificate_with_flags cf)
  (terminates:defined(run_template_nested_kernel_environment_with_flags cf raw)):
  check_template_nested_kernel_environment_with_flags cf raw certificate terminates=None ->
  ~∥ ∑ Σ,ProofProduct (trans_global_env Σ = Some raw /\ retroknowledge_wellformed_env Σ)
      (wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ * nested_env_fixfree Σ) ∥.
Proof.
  intros rejected wellformed.
  pose proof (proj2(check_template_nested_kernel_environment_correct assumptions raw certificate terminates)wellformed)as accepted.
  congruence.
Qed.

(** * TemplateNestedKernelRefinement *)

(** The nested environment path preserves every successful ordinary execution,
    including its exact checked output. *)
Import PCUICPrimitiveFree.
Import TemplatePositivitySpecification TemplateInductiveCheck TemplateNestedPositivityInstance.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
Import PCUICToTemplate.
Import TemplateNestedInductive TemplatePositivitySpecification TemplateInductiveCheck
  TemplateNestedPositivityInstance TemplateDirectInductive TemplateDirectEnvCheck
  TemplateDirectCheck TemplateDirectCheckCompleteness TemplateStaged PCUICEnvUniverses
  TemplateEnvWalk TemplateGuardSpecification TemplateDirectKernelCompleteness
  TemplateDirectInductiveCorrectness.
Import TemplateGuardSpecificationCompleteness.
Import TemplateDirectKernelEnvironment TemplateDeclarationUniformity.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section BaseDeclarations.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
  (resources:direct_inductive_resources guard) (univs:ContextSet.t) (retro:Retroknowledge.t)
  (hunivs:on_global_univs univs).

Lemma nested_declaration_preserves_direct_base_acceptance ds decls
  (wfds:on_global_decls (lift_typing typing) univs retro ds)
  (translated:trans_global_decls ds=Some decls) (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw checked
  (execution:direct_global_declaration_with_flags cf (direct_completed_guard guard) (direct_inductive_with_flags cf guard)
    univs retro decls kn raw ↦ Some checked) :
  direct_global_declaration_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard template_nested_positivity_check)
    univs retro decls kn raw ↦ Some checked.
Proof.
  unfold direct_global_declaration_with_flags in execution |- *. try rw direct_declaration_universes_prepare in execution |- *. fold (on_udecl_dec univs) in execution |- *.
  destruct (direct_freshb kn decls).
  2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
  destruct (on_udecl_dec univs(raw_universes_decl raw)) as [udecl|bad].
  2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
  destruct raw as [rawc|rawm]; [exact execution|].
  apply nested_direct_bind_some_inv in execution as [result [computed returned]].
  pose(Σ:=(mk_global_env univs ds retro,rawm.(Ast.Env.ind_universes)):global_env_ext).
  assert(wfΣ:wf Σ) by exact (box hunivs,wfds).
  eapply direct_bind_some; [|exact returned].
  exact (nested_inductive_preserves_direct_acceptance guard resources (hretroW := retroknowledge_wellformed_of_env Σ hretro) Σ decls wfΣ translated
    kn rawm result eq_refl computed).
Qed.

Theorem nested_declarations_preserve_direct_base_acceptance raws checked
  (execution:direct_global_declarations_with_flags cf (direct_completed_guard guard) (direct_inductive_with_flags cf guard)
    univs retro raws ↦ Some checked) :
  direct_global_declarations_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard template_nested_positivity_check)
    univs retro raws ↦ Some checked.
Proof.
  induction raws as [|[kn raw] rest ih] in checked,execution |- *; [exact execution|].
  cbn[direct_global_declarations_with_flags] in execution |- *.
  apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
  apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
  pose proof (ih decls computed) as nested_tail.
  destruct (nested_kernel_declarations_sound guard resources template_nested_positivity_check template_nested_positivity_sound univs retro hunivs rest decls nested_tail)
    as [[ds [[[wfds translated] hretro] _]]].
  eapply direct_bind_some; [exact nested_tail|].
  eapply direct_bind_some; [|exact returned].
  exact (nested_declaration_preserves_direct_base_acceptance ds decls wfds translated hretro kn raw head accepted).
Qed.
End BaseDeclarations.
Theorem nested_kernel_preserves_direct_base_acceptance {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
  (resources:direct_inductive_resources guard) raw checked
  (execution:direct_base_kernel_environment_with_flags cf guard raw ↦ Some checked) :
  nested_kernel_environment_with_flags cf guard template_nested_positivity_check raw ↦ Some checked.
Proof.
  unfold direct_base_kernel_environment_with_flags,nested_kernel_environment_with_flags,direct_global_environment_with_flags in execution |- *.
  destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
  2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
  apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
  eapply direct_bind_some; [|exact returned].
  exact(nested_declarations_preserve_direct_base_acceptance guard resources raw.(Ast.Env.universes)
   raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations) decls computed).
Qed.
(** The direct kernel checks the recorded-prefix uniform parameters of each
    block right after its body checks; the nested kernel performs the same
    check through its completed-block positivity link. Each accepted direct
    declaration is therefore accepted by the production nested kernel with
    the same output. *)
Section Declarations.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
  (resources:direct_inductive_resources guard) (univs:ContextSet.t) (retro:Retroknowledge.t)
  (hunivs:on_global_univs univs).

Lemma nested_declaration_preserves_direct_acceptance ds decls
  (wfds:on_global_decls (lift_typing typing) univs retro ds)
  (translated:trans_global_decls ds=Some decls) (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw checked
  (execution:direct_global_declaration_with_flags cf (direct_completed_guard guard) (direct_uniform_inductive_with_flags cf guard)
    univs retro decls kn raw ↦ Some checked) :
  direct_global_declaration_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard template_uniform_positivity_check)
    univs retro decls kn raw ↦ Some checked.
Proof.
  unfold direct_global_declaration_with_flags in execution |- *. try rw direct_declaration_universes_prepare in execution |- *. fold (on_udecl_dec univs) in execution |- *.
  destruct (direct_freshb kn decls) eqn:fresh.
  2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
  destruct (on_udecl_dec univs(raw_universes_decl raw)) as [udecl|bad].
  2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
  destruct raw as [rawc|rawm]; [exact execution|].
  apply nested_direct_bind_some_inv in execution as [result [computed returned]].
  unfold direct_uniform_inductive_with_flags in computed.
  apply nested_direct_bind_some_inv in computed as [out [base_run block_run]].
  apply uniform_bind_observation in block_run as [accepted [block_run block_returned]].
  apply uniform_return_observation in block_returned.
  destruct accepted; [injection block_returned as <-|discriminate].
  pose(Σ:=(mk_global_env univs ds retro,rawm.(Ast.Env.ind_universes)):global_env_ext).
  assert(wfΣ:wf Σ) by exact (box hunivs,wfds).
  eapply direct_bind_some; [|exact returned].
  refine (nested_uniform_inductive_simulation template_nested_positivity_check cf _
    (direct_prefix univs retro decls, raw_universes_decl (Ast.Env.InductiveDecl rawm)) _ _ _ _ block_run).
  exact (nested_inductive_preserves_direct_acceptance guard resources (hretroW := retroknowledge_wellformed_of_env Σ hretro) Σ decls wfΣ translated
    kn rawm out eq_refl base_run).
Qed.

Theorem nested_declarations_preserve_direct_acceptance raws checked
  (execution:direct_global_declarations_with_flags cf (direct_completed_guard guard) (direct_uniform_inductive_with_flags cf guard)
    univs retro raws ↦ Some checked) :
  direct_global_declarations_with_flags cf (direct_completed_guard guard) (check_inductive_with_flags cf guard template_uniform_positivity_check)
    univs retro raws ↦ Some checked.
Proof.
  induction raws as [|[kn raw] rest ih] in checked,execution |- *; [exact execution|].
  cbn[direct_global_declarations_with_flags] in execution |- *.
  apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
  apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
  destruct (direct_kernel_declarations_correct guard resources univs retro hunivs rest)
    as [result [run sound]].
  rw (direct_hasdef_unique _ _ _ run computed) in sound.
  destruct sound as [[ds [[[wfds translated] hretro] _]]].
  eapply direct_bind_some; [exact (ih decls computed)|].
  eapply direct_bind_some; [|exact returned].
  exact (nested_declaration_preserves_direct_acceptance ds decls wfds translated hretro kn raw head accepted).
Qed.
End Declarations.
Theorem nested_kernel_preserves_direct_acceptance {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
  (resources:direct_inductive_resources guard) raw checked
  (execution:direct_kernel_environment_with_flags cf guard raw ↦ Some checked) :
  nested_kernel_environment_with_flags cf guard template_uniform_positivity_check raw ↦ Some checked.
Proof.
  unfold direct_kernel_environment_with_flags,nested_kernel_environment_with_flags,direct_global_environment_with_flags in execution |- *.
  destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
  2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
  apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
  eapply direct_bind_some; [|exact returned].
  exact(nested_declarations_preserve_direct_acceptance guard resources raw.(Ast.Env.universes)
   raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations) decls computed).
Qed.

(** Dropping the per-block uniform check keeps an accepted direct run
    accepted, with the same output. *)
Lemma direct_uniform_declarations_base sprop guard iguard univs retro raws checked
  (execution:direct_global_declarations sprop guard (direct_uniform_inductive sprop iguard) univs retro raws ↦ Some checked) :
  direct_global_declarations sprop guard (direct_inductive sprop iguard) univs retro raws ↦ Some checked.
Proof.
  induction raws as [|[kn raw] rest ih] in checked,execution |- *; [exact execution|].
  cbn[direct_global_declarations direct_global_declarations_with_flags] in execution |- *.
  apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
  apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
  eapply direct_bind_some; [exact (ih decls computed)|].
  eapply direct_bind_some; [|exact returned].
  revert accepted. unfold direct_global_declaration, direct_global_declaration_with_flags. cbv zeta.
  destruct(direct_freshb kn decls); [|intros [domain impossible]; discriminate(impossible domain)].
  match goal with |- context[if ?test then _ else _] => destruct test end;
   [|intros [domain impossible]; discriminate(impossible domain)].
  destruct raw as [rawc|rawm]; [exact id|]. intro accepted.
  apply nested_direct_bind_some_inv in accepted as [result [computed' returned']].
  unfold direct_uniform_inductive, direct_uniform_inductive_with_flags in computed'.
  apply nested_direct_bind_some_inv in computed' as [out [base_run block_run]].
  apply uniform_bind_observation in block_run as [[|] [_ block_returned]];
   apply uniform_return_observation in block_returned; [|discriminate].
  injection block_returned as <-.
  eapply direct_bind_some; [exact base_run|exact returned'].
Qed.
Lemma direct_kernel_environment_base sprop guard raw checked
  (execution:direct_kernel_environment sprop guard raw ↦ Some checked) :
  direct_base_kernel_environment sprop guard raw ↦ Some checked.
Proof.
  unfold direct_kernel_environment, direct_kernel_environment_with_flags,
    direct_base_kernel_environment, direct_base_kernel_environment_with_flags,
    direct_global_environment_with_flags in execution |- *.
  destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad]; [|exact execution].
  apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
  eapply direct_bind_some; [exact (direct_uniform_declarations_base _ _ _ _ _ _ _ computed)|exact returned].
Qed.

Theorem nested_kernel_executes_on_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
  sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate=Some checked ->
  nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw ↦ Some checked.
Proof.
  intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ _) accepted).
  destruct certificate as [gcc blocks assumptions].
  pose (cf := cumulative_checker_flags sprop).
  exact(nested_kernel_preserves_direct_base_acceptance template_recursive_guard (block_guard_resources blocks assumptions)
   raw checked (direct_kernel_environment_base _ _ _ _ computed)).
Qed.
Corollary nested_kernel_defined_on_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
  sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate=Some checked ->
  defined(nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw).
Proof.
  intro accepted. destruct(nested_kernel_executes_on_direct_acceptance sprop raw certificate checked accepted)
   as [domain computed]. exact domain.
Qed.
Theorem run_template_nested_preserves_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
  sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate=Some checked ->
  run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
  intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ _) accepted).
  destruct certificate as [gcc blocks assumptions].
  pose (cf := cumulative_checker_flags sprop).
  exact(nested_kernel_preserves_direct_acceptance template_recursive_guard (block_guard_resources blocks assumptions)
   raw checked computed).
Qed.
Theorem check_template_nested_preserves_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
  sprop raw certificate terminates checked :
  check_template_kernel_environment sprop raw certificate=Some checked ->
  check_template_nested_kernel_environment sprop raw certificate terminates=Some checked.
Proof.
  intro accepted. apply(proj1(hasdef_equiv _ _ _)).
  exact(run_template_nested_preserves_direct_acceptance sprop raw certificate checked accepted).
Qed.

(** Declarative completeness and termination for the ordinary fragment follow
    from the existing checker, without a nested-inspection premise. *)
Corollary nested_kernel_environment_ordinary_complete {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
  guard (resources:direct_inductive_resources guard) (complete:direct_inductive_guard_complete guard)
  Σ raw (valid:wf Σ) (ordinary:direct_environment_ordinary_positivity Σ)
  (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ) :
  nested_kernel_environment_with_flags cf guard template_nested_positivity_check raw ↦ Some raw.
Proof.
  apply(nested_kernel_preserves_direct_base_acceptance guard resources).
  exact(direct_base_kernel_environment_complete guard resources complete Σ raw valid ordinary erased hretro).
Qed.
Corollary nested_kernel_environment_ordinary_terminates {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
  guard (resources:direct_inductive_resources guard) (complete:direct_inductive_guard_complete guard)
  Σ raw (valid:wf Σ) (ordinary:direct_environment_ordinary_positivity Σ)
  (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ) :
  defined(nested_kernel_environment_with_flags cf guard template_nested_positivity_check raw).
Proof.
  destruct(nested_kernel_environment_ordinary_complete guard resources complete Σ raw valid ordinary erased hretro)
   as [domain computed]. exact domain.
Qed.
Theorem check_template_nested_kernel_environment_ordinary_complete {cf:checker_flags} {gc:GuardChecker}
  {gcc:GuardCheckerCorrect} {tgc:TemplateGuardChecker} {tgco:TemplateGuardCorrespondence}{tgob:TemplateGuardObligations}
  (assumptions:direct_kernel_assumptions) Σ raw (valid:wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ)
  (ordinary:direct_environment_ordinary_positivity Σ) (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ)
  (certificate:direct_kernel_environment_certificate_with_flags cf) terminates :
  check_template_nested_kernel_environment_with_flags cf raw certificate terminates=Some raw.
Proof.
  eapply(nested_kernel_environment_execution_complete (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
  (pst:=uniform_comparison_positivity_stable) template_recursive_guard
  (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_correspondence tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
  (template_guard_resources_complete
    (pc := uniform_comparison_positivity_criterion (convSpec0 typing))
    (pst := uniform_comparison_positivity_stable) (gcc := gcc)
    (tgco := uniform_guard_correspondence tgco)
    (tgob := uniform_guard_obligations tgob)
    (uniform_kernel_assumptions (gcc := gcc) assumptions))
  template_uniform_positivity_check (nested_uniform_condition nested_ordinary_condition)
  (nested_uniform_positivity_complete _ _ template_nested_positivity_ordinary_complete) Σ raw _ valid erased hretro
  (nested_wf_uniform_condition Σ valid (nested_ordinary_decls_condition _ _ _ ordinary))).
  exact(proj2(hasdef_equiv _ _ terminates)eq_refl).
Qed.

(** The ordinary fragment also discharges termination: the base run accepts
    it, and the uniform run refines the base run. *)
Corollary run_template_nested_kernel_environment_ordinary_terminates {cf:checker_flags} {gc:GuardChecker}
  {gcc:GuardCheckerCorrect} {tgc:TemplateGuardChecker} {tgco:TemplateGuardCorrespondence}{tgob:TemplateGuardObligations}
  (assumptions:direct_kernel_assumptions) Σ raw (valid:wf Σ)
  (ordinary:direct_environment_ordinary_positivity Σ) (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ) :
  defined(run_template_nested_kernel_environment_with_flags cf raw).
Proof.
  apply(run_template_nested_kernel_environment_terminates assumptions).
  exact(nested_kernel_environment_ordinary_terminates template_recursive_guard (template_guard_resources assumptions)
   (template_guard_resources_complete assumptions) Σ raw valid ordinary erased hretro).
Qed.
