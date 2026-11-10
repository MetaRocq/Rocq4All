(* Distributed under the terms of the MIT license. *)
(** * A direct Template environment walk

    Prefixes and successful results contain only Template declarations.
    Annotated environments are existential witnesses in Prop. The inductive
    worker is an explicit parameter, with separate correctness and acceptance
    contracts; constants use the structural direct checker. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateEnvUniverses TemplateEnvWalk TemplateBidirectional TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts TemplateConversionFoundations.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.SafeChecker Require Import TemplateDirectEnvCheck TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness TemplateFenv TemplateDirectNatLit TemplateDirectConversionModel.

Definition direct_inductive_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (check_ind : direct_inductive_worker) : Prop :=
  forall (Σ : global_env_ext) decls,
    wf Σ -> trans_global_decls Σ.1.(declarations) = Some decls ->
    forall kn m raw, m.(ind_universes) = Σ.2 ->
    on_inductive (lift_typing typing) Σ kn m -> trans_minductive_body kn m = Some raw ->
    check_ind (fenv_of decls) (direct_raw_ext Σ decls) kn raw ↦ Some raw.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (resources : direct_environment_resources guard check_ind)
  (guard_complete : forall (Σ : global_env_ext) decls, wf Σ ->
    trans_global_decls Σ.1.(declarations) = Some decls ->
    direct_recursive_guard_complete (Σ := Σ) (guard (fenv_of decls) (direct_raw_ext Σ decls)))
  (ind_complete : direct_inductive_complete check_ind)
  (univs : ContextSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_global_constant_complete ds decls kn c
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (typed : on_global_decls_data (lift_typing typing) univs retro ds kn (ConstantDecl c))
    (hinv : forall tag, direct_primitive_constant retro tag = Some kn -> primitive_invariants tag c /\ c.(cst_quot) = None)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro)) :
  direct_global_declaration use_sprop guard check_ind univs retro (fenv_of decls) kn
    (Ast.Env.ConstantDecl (trans_constant_body c)) ↦ Some (Ast.Env.ConstantDecl (trans_constant_body c)).
Proof.
  destruct typed as [freshdata udecl udecl_valid typed].
  assert (fresh : direct_freshb kn decls = true).
  { apply (direct_freshb_spec _ _ _ translated). exact freshdata. }
  fenv_decl_unfold. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs). rw fresh.
  destruct (on_udecl_dec _ _) as [ok|bad]; [|exfalso; exact (bad udecl_valid)].
  pose (Σ := (mk_global_env univs ds retro, c.(cst_universes)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct (resources.(direct_env_injectivity) _ wfΣ) as [hInj].
  pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
  destruct (resources.(direct_env_normalization) _ wfΣ) as [hNorm].
  destruct (resources.(direct_env_comparison) _ wfΣ) as [hComparison].
  destruct (direct_registered_tags retro kn) as [|tag tags] eqn:registered.
  2: { assert (shapes : forallb (fun tag => direct_primitive_shape tag (trans_constant_body c)) (tag :: tags) = true).
       { apply forallb_forall. intros tag' hin. rw -registered in hin.
         apply (proj1 (direct_registered_tags_spec _ _ _)) in hin.
         exact (direct_primitive_shape_complete _ _ kn wfΣ hNorm hInj tag' (hinv tag' hin) typed). }
       rw shapes. apply hasdef_ret. }
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose (settings := {| direct_complete_model := fenv_direct_check_model wfΣ hInj hHeads hNorm hComparison decls translated;
    direct_complete_sort := direct_sortb use_sprop (global_ext_levels Σ);
    direct_complete_instance := direct_instanceb (global_ext_levels Σ) Σ;
    direct_complete_sorts := direct_sortb_spec Σ;
    direct_complete_instances := direct_instanceb_spec _ _;
    direct_complete_guard := guard (fenv_of decls) (direct_raw_ext Σ decls);
    direct_complete_guard_sound := resources.(direct_env_guard) _ _ wfΣ translated;
    direct_complete_guard_total := guard_complete _ _ wfΣ translated |}).
  have forward : direct_forward_translation settings.
  { intros kn' d' look.
    destruct (template_lookup_translated_some ds decls kn' d' translated look) as [rd [erased found]].
    exists rd. split; [exact erased|exact found]. }
  pose proof (computed := direct_constant_check_complete settings forward kn c typed).
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated); try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_nat_ops_translated _ _ translated). eapply direct_bind_some; [exact computed|].
  apply hasdef_ret.
Qed.

Lemma direct_global_declaration_complete ds decls kn d raw
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (typed : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro)) :
  direct_global_declaration use_sprop guard check_ind univs retro (fenv_of decls) kn raw ↦ Some raw.
Proof using resources guard_complete ind_complete hunivs.
Admitted. (* PROTO-ADMIT: S2.  The inductive branch now requires [natlit_registered_shapeb]; needs the head's [natlit_decl_wellformed]. *)

Theorem direct_global_declarations_complete ds decls
    (typed : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
      d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hnat : natlit_wellformed (mk_global_env univs ds retro))
  :
  direct_global_declarations use_sprop guard check_ind univs retro decls ↦ Some decls.
Proof using resources guard_complete ind_complete hunivs.
Admitted. (* PROTO-ADMIT: S2.  Step needs [natlit_wellformed] of the prefix from that of the environment (was [staged]). *)

(** Constant-only completeness needs no acceptance assumption on the
    inductive worker, so it also applies to [direct_reject_inductive]. *)
Theorem direct_constant_declarations_complete ds decls
    (typed : on_global_decls (lift_typing typing) univs retro ds)
    (constants : Forall (fun kd => match kd.2 with ConstantDecl _ => True | _ => False end) ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
      d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hnat : natlit_wellformed (mk_global_env univs ds retro))
  :
  direct_global_declarations use_sprop guard check_ind univs retro decls ↦ Some decls.
Proof using resources guard_complete hunivs.
Admitted. (* PROTO-ADMIT: S2.  As [direct_global_declarations_complete]. *)
End Completeness.

Section PublicCompleteness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (resources : direct_environment_resources guard check_ind)
  (guard_complete : forall (Σ : global_env_ext) decls, wf Σ ->
    trans_global_decls Σ.1.(declarations) = Some decls ->
    direct_recursive_guard_complete (Σ := Σ) (guard (fenv_of decls) (direct_raw_ext Σ decls)))
  (ind_complete : direct_inductive_complete check_ind).

Theorem direct_global_environment_complete Σ raw
    (typed : wf Σ) (translated : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) :
  direct_global_environment use_sprop guard check_ind raw ↦ Some raw.
Proof.
  unfold trans_global_env in translated.
  destruct (trans_global_decls Σ.(declarations)) as [decls|] eqn:ds; [|discriminate].
  injection translated as <-.
  unfold direct_global_environment. cbn [Ast.Env.universes Ast.Env.declarations Ast.Env.retroknowledge].
  destruct (on_global_univs_dec _) as [valid|invalid]; [|exfalso; exact (invalid (unbox typed.1))].
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (direct_global_declarations_complete guard check_ind resources guard_complete ind_complete
    Σ.(universes) Σ.(retroknowledge) (unbox typed.1) Σ.(declarations) decls typed.2 ds
    (retroknowledge_wellformed_decls Σ hretro) ltac:(destruct hretro as [_ hnat]; destruct Σ; exact hnat)).
Qed.

Theorem check_template_direct_environment_complete Σ raw certificate
    (typed : wf Σ) (translated : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) :
  check_template_direct_environment use_sprop guard check_ind raw certificate = Some raw.
Proof.
  exact (proj1 (hasdef_equiv _ _ _) (direct_global_environment_complete Σ raw typed translated hretro)).
Qed.

Theorem direct_constant_environment_complete Σ raw
    (typed : wf Σ)
    (constants : Forall (fun kd => match kd.2 with ConstantDecl _ => True | _ => False end) Σ.(declarations))
    (translated : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) :
  direct_global_environment use_sprop guard check_ind raw ↦ Some raw.
Proof.
  unfold trans_global_env in translated.
  destruct (trans_global_decls Σ.(declarations)) as [decls|] eqn:ds; [|discriminate].
  injection translated as <-.
  unfold direct_global_environment. cbn [Ast.Env.universes Ast.Env.declarations Ast.Env.retroknowledge].
  destruct (on_global_univs_dec _) as [valid|invalid]; [|exfalso; exact (invalid (unbox typed.1))].
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (direct_constant_declarations_complete guard check_ind resources guard_complete
    Σ.(universes) Σ.(retroknowledge) (unbox typed.1) Σ.(declarations) decls typed.2 constants ds
    (retroknowledge_wellformed_decls Σ hretro) ltac:(destruct hretro as [_ hnat]; destruct Σ; exact hnat)).
Qed.

Theorem check_template_direct_constant_environment_complete Σ raw certificate
    (typed : wf Σ)
    (constants : Forall (fun kd => match kd.2 with ConstantDecl _ => True | _ => False end) Σ.(declarations))
    (translated : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) :
  check_template_direct_environment use_sprop guard check_ind raw certificate = Some raw.
Proof.
  exact (proj1 (hasdef_equiv _ _ _) (direct_constant_environment_complete Σ raw typed constants translated hretro)).
Qed.
End PublicCompleteness.
