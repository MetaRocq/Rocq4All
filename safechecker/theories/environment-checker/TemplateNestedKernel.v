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
  TemplateDirectCheckCompleteness TemplateDirectConversionModel TemplateStaged.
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
  destruct raw as [rawc|rawm].
  - destruct (direct_kernel_constant_correct_with guard resources check_ind univs retro hunivs
     ds decls wfds translated hretro surface kn rawc) as [result [computed sound]].
   assert (same : result = Some checked).
   { eapply direct_hasdef_unique; [exact computed|exact execution]. }
   now subst result.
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
   destruct (inductive_sound Σ decls wfΣ translated (retroknowledge_wellformed_of_env Σ hretro)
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
   (block_guard_resources (pst := uniform_comparison_positivity_stable) (uniform_guard_blocks (gcc := gcc) blocks) (uniform_kernel_assumptions (gcc := gcc) assumptions))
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
