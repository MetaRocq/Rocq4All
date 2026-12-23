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
  (execution:direct_global_declaration use_sprop (direct_completed_guard guard) check_ind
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
  - unfold direct_global_declaration in execution. try rw direct_declaration_universes_prepare in execution. fold (on_udecl_dec univs) in execution.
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
