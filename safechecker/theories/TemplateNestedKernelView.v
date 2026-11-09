(* Distributed under the terms of the MIT license. *)
(** Successful nested checks have the same syntactic view as ordinary checks.
    Only the acceptance predicate for positivity changes. No termination
    hypothesis is needed to invert an accepted partial execution. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateFenv TemplateDirectEnvCheck TemplateDirectConversionModel TemplateKernelView TemplateNestedKernelEnvironment
  TemplateNestedInductiveCheck TemplateDirectInductiveCheck TemplateDirectEnvCheck
  TemplateDirectArityCheck TemplateDirectCheck TemplateStagedEnvironment
  TemplateGuardSpecification TemplateEnvUniverses TemplateStagedFenv.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma nested_kernel_inductive_bodies_inv ds smodel signatures prefix levels constraints valid_sort guard kn signature rawmd i
    bodies raws checked (agree : staged_signatures_agree ds signatures) :
  nested_inductive_bodies ds smodel signatures prefix levels constraints valid_sort guard kn signature rawmd i bodies raws ↦ Some checked ->
  checked = kernel_bodies_view ds (direct_instanceb levels constraints) kn
    #|signature.(signature_bodies)| #|signature.(signature_params)|
    (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
    signature.(signature_npars) signature.(signature_params) i bodies raws.
Proof.
  induction bodies as [|body bodies ih] in i, raws, checked |- *; destruct raws as [|raw raws];
    cbn [nested_inductive_bodies kernel_bodies_view]; intros h;
    try kernel_none.
  - apply kernel_ret_inv in h. now injection h as <-.
  - apply kernel_direct_bind_inv in h as [one [hone h]].
    apply kernel_direct_bind_inv in h as [rest [hrest h]].
    apply kernel_ret_inv in h. injection h as <-. f_equal; [|exact (ih _ _ _ hrest)].
    unfold nested_inductive_body in hone.
    apply kernel_direct_bind_inv in hone as [datas [hdatas hone]].
    unfold nested_finish_constructor_checks in hone.
    apply kernel_bind_inv in hone as [positive [_ hone]].
    unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in hone.
    destruct (_ && _ && _); [|kernel_none].
    apply kernel_ret_inv in hone. injection hone as <-.
    exact (kernel_finished_body_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ agree hdatas).
Qed.

Lemma nested_kernel_inductive_inv sprop guard decls (env : Ast.Env.global_env_ext) kn raw checked
    (hdecls : env.1.(Ast.Env.declarations) = decls) :
  nested_inductive sprop guard (fenv_of decls) env kn raw ↦ Some checked ->
  checked = kernel_inductive_view env.1.(Ast.Env.universes) env.1.(Ast.Env.declarations) kn raw /\
  kernel_decl_ok (Ast.Env.InductiveDecl raw).
Proof.
  unfold nested_inductive, direct_arities_worker, direct_prepared_arities_worker. intros h.
  apply kernel_direct_bind_inv in h as [signature [hsignature h]].
  apply kernel_arities_inv in hsignature as [-> hok].
  apply kernel_direct_bind_inv in h as [bodies [hbodies h]].
  apply kernel_ret_inv in h. injection h as <-.
  apply (nested_kernel_inductive_bodies_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (se_signatures_push_agree decls kn _)) in hbodies as ->. split; [|exact hok].
  unfold kernel_inductive_view. cbv zeta. now rewrite se_list_push hdecls.
Qed.

Lemma nested_kernel_global_declaration_inv sprop guard iguard univs retro decls kn raw d :
  direct_global_declaration sprop guard (nested_inductive sprop iguard) univs retro (fenv_of decls) kn raw ↦ Some d ->
  d = kernel_decl_view univs retro decls kn raw /\ kernel_decl_ok raw.
Proof.
  fenv_decl_unfold. intros h.
  destruct (direct_freshb _ _); [|kernel_none].
  destruct (on_udecl_dec _ _); [|kernel_none].
  destruct raw as [c|m].
  - cbn [kernel_decl_view]. destruct (direct_registered_tags retro kn).
    + apply kernel_direct_bind_inv in h as [? [_ h]].
      apply kernel_ret_inv in h. injection h as <-. split; [|exact I].
      unfold kernel_constant_view. now rw fenv_constant_view.
    + destruct forallb; [|kernel_none].
      apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|exact I].
  - apply kernel_direct_bind_inv in h as [checked [hchecked h]].
    destruct (TemplateDirectNatLit.natlit_registered_shapeb _ _ _); [|kernel_none].
    apply kernel_ret_inv in h. injection h as <-.
    apply (nested_kernel_inductive_inv _ _ decls) in hchecked as [-> hok]; [|reflexivity]. split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_global_declarations_inv sprop guard iguard univs retro raws ds :
  direct_global_declarations sprop guard (nested_inductive sprop iguard) univs retro raws ↦ Some ds ->
  ds = kernel_decls_view univs retro raws /\ Forall (fun kd => kernel_decl_ok kd.2) raws.
Proof.
  induction raws as [|[kn raw] rest ih] in ds |- *; cbn [kernel_decls_view].
  - intros h. apply direct_global_declarations_nil in h. injection h as ->. split; [reflexivity|constructor].
  - intros h. apply direct_global_declarations_cons in h.
    apply kernel_direct_bind_inv in h as [decls [hdecls h]].
    apply ih in hdecls as [-> hok].
    apply kernel_direct_bind_inv in h as [d [hd h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_global_declaration_inv in hd as [-> hd]. split; [reflexivity|now constructor].
Qed.

Lemma nested_kernel_environment_inv sprop guard raw Σt :
  nested_kernel_environment sprop guard raw ↦ Some Σt -> Σt = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
  unfold nested_kernel_environment, direct_global_environment. intros h.
  destruct (on_global_univs_dec _); [|kernel_none].
  apply kernel_direct_bind_inv in h as [ds [hds h]].
  apply kernel_ret_inv in h. injection h as <-.
  apply nested_kernel_global_declarations_inv in hds as [-> hok]. split; [reflexivity|exact hok].
Qed.


Theorem run_template_nested_kernel_environment_view {tgc : TemplateGuardChecker}
    sprop raw checked :
  run_template_nested_kernel_environment sprop raw ↦ Some checked ->
  checked = kernel_env_view raw /\ kernel_env_ok raw.
Proof. apply nested_kernel_environment_inv. Qed.
