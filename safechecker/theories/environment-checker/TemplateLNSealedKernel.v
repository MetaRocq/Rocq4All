(* Distributed under the terms of the MIT license. *)
(** * TemplateLNSealedKernel

    The sealed environment walk of [TemplateSealedKernel] and the persistent
    checked prefix of [TemplateIncrementalSealedKernel], with the
    per-declaration check of the fuel-free LN environment checker
    ([TemplateLNEnvironment.check_declaration_using] at the encoded worker):
    untagged constants and inductive arity telescopes use the LN checker.
    Constructor and projection checking uses the staged signature and the
    selected nested positivity checker.  The soundness proofs are those of
    the sealed kernel, with [ln_kernel_declaration_sound] for the
    per-declaration step. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICCumulativitySpec PCUICPrimitiveFree PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICBodyWeakeningEnv PCUICBodyWeakeningWf.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateNestedInductive
  TemplatePositivitySpecification TemplateInductiveCheck TemplateDirectInductiveCorrectness
  TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectDeclarationCheck
  TemplateDirectCheck TemplateStaged TemplateNestedKernel TemplateSyntaxSharingScope
  TemplateGuardSpecification TemplateDirectCheckCompleteness TemplateDirectConversionModel
  TemplateNestedUniformPositivity TemplateDirectCheckEliminations
  TemplateDeclarationUniformityKernel TemplateDeclarationUniformity.
From MetaRocq.PCUIC Require Import PCUICUniformParameters PCUICComparisonPositivity PCUICUniformPositivity.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Import TemplateLNEnvironment TemplateLNConstantCheck TemplateLNInductiveArities
  TemplateIncrementalKernel TemplateSyntaxSharingScope TemplateDirectInductiveCorrectness
  TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectInductive TemplateDirectDeclarationCheck
  TemplateConversion TemplateConversionFoundations TemplateBidirectional TemplateDirectUniverseLevels
  TemplateConversionLazyDeltaCorrectness TemplateNestedKernel TemplateSealedKernel
  TemplateNestedUniformPositivity TemplatePositivitySpecification TemplateInductiveCheck TemplateGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction PCUICNormalInjectivity PCUICNormalCertificate.
From MetaRocq.Common Require Import Kernames Environment.
From MetaRocq.Template Require Ast.
Import ListNotations.
Import TemplateLazyDeltaCorrectness.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Run the shared inductive declaration checker with locally nameless arity checking. *)
Definition ln_nested_inductive_with_flags (flags : checker_flags) :=
  check_inductive_with_arities_and_flags
    (check_ln_prepared_arities_with_cumulativity (@use_cumulativity flags)) flags.

Definition ln_nested_inductive := check_inductive_with_arities check_ln_prepared_arities.

(** Recover a well-formed PCUIC inductive declaration from a successful locally nameless
    check. *)
Theorem ln_nested_inductive_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} guard
  (resources : direct_inductive_resources guard) positivity (psound : template_positivity_sound positivity) (Σ : global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls
  (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
  kn raw checked (own : raw.(Ast.Env.ind_universes) = Σ.2)
  (rawFresh : direct_freshb kn decls = true)
  (execution : ln_nested_inductive_with_flags cf guard positivity (direct_raw_ext Σ decls) kn raw ↦ Some checked) :
  ∥ ∑ source,on_inductive (lift_typing typing) Σ kn source *
    (trans_minductive_body kn source = Some checked) * (source.(ind_universes) = Σ.2) *
    inductive_surface source ∥.
Proof.
  refine (nested_inductive_with_arities_sound guard resources positivity psound Σ decls
    wfΣ translated kn raw checked own (check_ln_prepared_arities_with_cumulativity use_cumulativity) _ execution).
  intros signature arities. split; [exact rawFresh|].
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj],(normalization Σ wfΣ) as [hNorm],(comparison Σ wfΣ) as [hComparison].
  pose proof(prefix := staged_translation_completed _ _ translated).
  pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.
  refine (check_ln_prepared_arities_sound wfΣ hInj
    (comparison_neutral_injectivity hComparison) hNorm hComparison translated
    (direct_sortb use_sprop (direct_ext_levels Σ.1.(universes) raw.(Ast.Env.ind_universes))) _
    (guard Σ.1.(universes) raw.(Ast.Env.ind_universes) Σ.1.(retroknowledge) (stage_completed decls))
    _ kn raw signature own arities).
  - rewrite own. exact (direct_sortb_spec Σ).
  - rewrite own. exact guardPrefix.
Qed.

(** ** Sealing

    [enabled] switches sealing on; the Lean pipeline enables it once its
    retroknowledge is complete ([sealing_enabled]), so that a sealed body is
    never needed for a re-check under a different retroknowledge. *)

(** The per-declaration check of the LN environment checker
    ([TemplateLNEnvironment]): an untagged constant is checked by the encoded
    LN worker, every other declaration by [direct_global_declaration]. *)
Definition ln_declaration_with_flags flags guard check_ind univs retro :=
  MetaRocq.SafeChecker.TemplateLNEnvironment.TemplateLNEnvironment.check_declaration_using_with_flags
    MetaRocq.SafeChecker.TemplateLNEnvironment.TemplateLNEnvironment.encoded_worker flags guard check_ind univs retro.
Definition ln_direct_sealed_declarations_with_flags flags guard check_ind univs retro (enabled : bool) :
    Ast.Env.global_declarations -> partial (option Ast.Env.global_declarations) :=
  fix walk raws := match raws with
  | [] => p_ret (Some [])
  | (kn, raw) :: rest => direct_bind (walk rest) (fun decls =>
      direct_bind (template_syntax_scope
        (ln_declaration_with_flags flags guard check_ind univs retro decls kn raw))
        (fun d => p_ret (Some ((kn, template_seal_decl enabled d) :: decls))))
  end.

Definition ln_direct_sealed_environment_with_flags flags guard check_ind (raw : Ast.Env.global_env) :
    partial (option Ast.Env.global_env) :=
  if on_global_univs_dec raw.(Ast.Env.universes) then
    direct_bind (ln_direct_sealed_declarations_with_flags flags guard check_ind raw.(Ast.Env.universes)
      raw.(Ast.Env.retroknowledge) (sealing_enabled raw.(Ast.Env.retroknowledge)) raw.(Ast.Env.declarations))
      (fun ds => p_ret (Some (direct_prefix raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) ds)))
  else p_ret None.

Definition ln_nested_sealed_environment_with_flags flags guard positivity :=
  ln_direct_sealed_environment_with_flags flags (direct_completed_guard guard) (ln_nested_inductive_with_flags flags guard positivity).

Definition run_template_ln_sealed_kernel_environment_with_flags {tgc : TemplateGuardChecker} flags raw :=
  ln_nested_sealed_environment_with_flags flags template_recursive_guard template_uniform_positivity_check raw.

Definition ln_declaration sprop :=
  ln_declaration_with_flags (cumulative_checker_flags sprop).

Definition ln_direct_sealed_declarations sprop :=
  ln_direct_sealed_declarations_with_flags (cumulative_checker_flags sprop).

Definition ln_direct_sealed_environment sprop :=
  ln_direct_sealed_environment_with_flags (cumulative_checker_flags sprop).

Definition ln_nested_sealed_environment sprop :=
  ln_nested_sealed_environment_with_flags (cumulative_checker_flags sprop).

Definition run_template_ln_sealed_kernel_environment {tgc : TemplateGuardChecker} sprop :=
  run_template_ln_sealed_kernel_environment_with_flags (cumulative_checker_flags sprop).

(** Environments in stored form: every opaque constant is sealed. *)
Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc:GuardCheckerCorrect} {gbs : GuardBodyStable} guard
  (resources:direct_inductive_resources guard)
  positivity (psound : template_positivity_sound positivity) (univs : ContextSet.t) (retro : Retroknowledge.t)
  (hunivs:on_global_univs univs) (enabled : bool).

Lemma ln_kernel_declaration_sound ds decls
  (wfds:on_global_decls (lift_typing typing) univs retro ds)
  (translated:trans_global_decls ds=Some decls)
  (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro))
  (surface:surface_inductives (mk_global_env univs ds retro)) kn raw checked
  (execution:ln_declaration_with_flags cf (direct_completed_guard guard) (ln_nested_inductive_with_flags cf guard positivity)
   univs retro decls kn raw ↦ Some checked) :
  ∥ ∑ d,on_global_decls_data (lift_typing typing) univs retro ds kn d *
   (trans_global_decl kn d=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) *
   surface_inductives (mk_global_env univs ((kn,d)::ds) retro) ∥.
Proof.
  pose proof (reference := nested_kernel_declaration_sound_with_inductive guard resources univs retro hunivs
   (ln_nested_inductive_with_flags cf guard positivity)
   (fun Σ prefix formed erased hretroW name block result fresh own observed =>
      ln_nested_inductive_sound guard resources positivity psound Σ prefix formed erased
        name block result own (hretroW := hretroW) fresh observed)
   ds decls wfds translated hretro surface kn raw checked).
  unfold ln_declaration_with_flags, MetaRocq.SafeChecker.TemplateLNEnvironment.TemplateLNEnvironment.check_declaration_using_with_flags in execution. cbv zeta in execution.
  destruct raw as [rawc|rawm]; [|exact (reference execution)].
  destruct (direct_registered_tags retro kn) as [|tag tags] eqn:registered; [|exact (reference execution)].
  clear reference.
  try rw direct_declaration_universes_prepare in execution. fold (on_udecl_dec univs) in execution.
  destruct (direct_freshb kn decls) eqn:fresh.
  2: { apply hasdef_ret_inv in execution. discriminate. }
  apply (direct_freshb_spec _ _ _ translated) in fresh.
  destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.ConstantDecl rawc))) as [udecl|bad].
  2: { apply hasdef_ret_inv in execution. discriminate. }
  try rw (TemplateConversionEnvironment.template_summary_translated _ _ translated) in execution.
  destruct (MetaRocq.SafeChecker.TemplateLNEnvironment.TemplateLNEnvironment.direct_bind_accepts _ _ _ execution) as [accepted [computed returned]].
  apply hasdef_ret_inv in returned. injection returned as <-.
  unfold MetaRocq.SafeChecker.TemplateLNEnvironment.TemplateLNEnvironment.encoded_worker in computed.
  pose (Σ := (mk_global_env univs ds retro, raw_universes_decl (Ast.Env.ConstantDecl rawc)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct resources as [injectivity normalization comparison guardCorrect].
  destruct (injectivity Σ wfΣ) as [hInj].
  pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
  destruct (normalization Σ wfΣ) as [hNorm].
  destruct (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (guarded := guardCorrect Σ _ wfΣ (staged_translation_completed _ _ translated)).
  pose proof (eq_surface := surface_inductives_quot_eq _ (Retroknowledge.retro_eq retro) surface).
  destruct (TemplateLNConstantCheck.check_encoded_view_sound wfΣ hInj hHeads hNorm hComparison
   decls translated
   (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
   (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ guarded eq_surface kn rawc accepted computed)
   as [[[d [typed erased]]] ->].
  apply sq. exists (ConstantDecl d).
  assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
  { exact (f_equal Ast.Env.cst_universes erased). }
  split; [split; [split|]|].
  - refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
   + cbn. now rw equal.
   + cbn. rw equal. exact typed.
  - cbn. now rw erased.
  - apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc _. exfalso.
   rw direct_primitive_constant_env in hc.
   apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc. exact hc.
  - apply surface_inductives_cons; [exact surface|discriminate].
Qed.

Theorem ln_nested_sealed_declarations_sound raws checked
  (execution:ln_direct_sealed_declarations_with_flags cf (direct_completed_guard guard) (ln_nested_inductive_with_flags cf guard positivity)
   univs retro enabled raws ↦ Some checked) :
  ∥ ∑ ds full, on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ds retro) *
   surface_inductives (mk_global_env univs ds retro) *
   strip_rel retro (body_typed univs retro) ds full ∥.
Proof.
  induction raws as [|[kn raw] rest ih] in checked,execution |- *.
  - destruct execution as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   apply sq. exists [], []. split; [split; [split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil]|]|constructor].
   intros kn' m. discriminate.
  - cbn[ln_direct_sealed_declarations_with_flags] in execution.
   apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
   apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct(ih decls computed) as [[ds [full [[[[wfds translated] hretro] surface] rel]]]].
   destruct(ln_kernel_declaration_sound
     ds decls wfds translated hretro surface kn raw head accepted) as [[d [[[typed erased] hretro'] surface']]].
   have nd : NoDup (map fst ds) by (eapply NoDup_on_global_decls; exact wfds).
   apply sq. exists ((kn, seal_decl enabled d) :: ds).
   assert (rel' : strip_rel retro (body_typed univs retro) ((kn, seal_decl enabled d) :: ds)
     ((kn, d) :: full)).
   { destruct d as [c|m]; [|exact (strip_keep _ _ _ _ kn _ rel)].
     cbn. unfold seal_constant. destruct (opaque_constant enabled c) eqn:op; [|exact (strip_keep _ _ _ _ kn _ rel)].
     destruct (opaque_constant_body enabled c op) as [hq _].
     apply strip_drop; [exact rel|exact hq|exact (opaque_not_primitive _ _ _ _ _ _ hretro' op)|].
     pose proof (on_global_decl_d _ _ _ _ _ _ typed) as hd. cbn in hd. destruct hd as [ct _].
     exact (body_typed_of_stripped univs retro _ _ kn c rel nd ct). }
   exists ((kn, d) :: full). split; [split; [split; [split|]|]|exact rel'].
   + constructor; [exact wfds|exact (seal_on_global_decls_data _ _ _ _ _ _ typed)].
   + apply trans_global_declarations_cons; [exact (trans_seal_decl _ _ _ _ erased)|exact translated].
   + exact (seal_retroknowledge _ _ _ _ _ _ hretro hretro').
   + exact (seal_surface _ _ _ _ _ _ surface').
Qed.
End Correctness.

Theorem ln_nested_sealed_environment_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc:GuardCheckerCorrect} {gbs : GuardBodyStable} guard
  (resources : direct_inductive_resources guard) positivity (psound : template_positivity_sound positivity) raw checked
  (execution:ln_nested_sealed_environment_with_flags cf guard positivity raw ↦ Some checked) :
  ∥ ∑ Σ full,(wf Σ * Box (trans_global_env Σ=Some checked)) * Box (retroknowledge_wellformed_env Σ) *
   strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full ∥.
Proof.
  unfold ln_nested_sealed_environment_with_flags,ln_direct_sealed_environment_with_flags in execution.
  destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
  2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
  apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
  destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
  destruct(ln_nested_sealed_declarations_sound guard resources positivity psound raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
   univs (sealing_enabled raw.(Ast.Env.retroknowledge)) raw.(Ast.Env.declarations) decls computed) as [[sources [full [[[[wfdecls translated] hretro] _] rel]]]].
  apply sq. exists(mk_global_env raw.(Ast.Env.universes) sources raw.(Ast.Env.retroknowledge)), full.
  split; [split; [split|exact (box hretro)]|exact rel].
  - exact(box univs,wfdecls).
  - apply box. unfold trans_global_env. cbn[declarations universes retroknowledge]. now rw translated.
Qed.

(** ** The production sealed checker

    [run_template_ln_sealed_kernel_environment_sound] is the statement of
    [run_template_nested_kernel_environment_sound] for the sealed checker:
    the returned (sealed) environment is the translation of a well-formed
    one.  [run_template_ln_sealed_kernel_environment_full_sound] adds that the
    same environment with every sealed body given back is well formed; it
    needs the guard to ignore constant bodies ([GuardBodyStable], proved for
    the structural guard in [PCUICStructuralGuardBodyStable]). *)
Theorem run_template_ln_sealed_kernel_environment_with_flags_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
  (gbs : forall cf, @GuardBodyStable cf gc)
  cf raw (certificate : direct_kernel_environment_certificate_with_flags cf) checked:
  run_template_ln_sealed_kernel_environment_with_flags cf raw ↦ Some checked ->
  ∥ ∑ Σ full,
  (@wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
  Box (trans_global_env Σ=Some checked)) *
  strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full∥.
Proof.
  intro computed. destruct certificate as [gcc blocks assumptions].
  destruct(ln_nested_sealed_environment_sound (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) (gbs:=gbs cf) template_recursive_guard
   (block_guard_resources (pst := uniform_comparison_positivity_stable) (uniform_guard_blocks (gcc := gcc) blocks) (uniform_kernel_assumptions (gcc := gcc) assumptions))
   template_uniform_positivity_check template_uniform_positivity_sound raw checked computed)
   as [[Σ [full [[[wellformed translated] _] rel]]]].
  apply sq. exists Σ, full. split; [now split|exact rel].
Qed.

Theorem run_template_ln_sealed_kernel_environment_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
  (gbs : forall cf, @GuardBodyStable cf gc)
  sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
  run_template_ln_sealed_kernel_environment sprop raw ↦ Some checked ->
  ∥∑ (cf:checker_flags) Σ full,
  (@wf (uniform_comparison_positivity_criterion(convSpec0 typing)) cf gc Σ *
  Box (trans_global_env Σ=Some checked)) *
  strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full∥.
Proof.
  intro computed.
  destruct (run_template_ln_sealed_kernel_environment_with_flags_uniform_sound
    gbs (cumulative_checker_flags sprop) raw certificate checked computed) as [[Σ [full sound]]].
  apply sq. exists (cumulative_checker_flags sprop), Σ, full. exact sound.
