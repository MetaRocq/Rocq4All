From MetaRocq.SafeChecker Require Import TemplateLNDeclarationSoundness.
From MetaRocq.SafeChecker Require Import TemplateGuardSoundness TemplateLNKernelTyping TemplateDirectViewTyping.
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
Theorem ln_nested_inductive_sound_using {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} guard
  (kernel : direct_kernel_assumptions) (guarded : staged_terms_soundness_for guard)
  (declaration_sound : ln_cast_declarations_soundness (direct_completed_guard guard)) positivity (psound : template_positivity_sound positivity) (Σ : global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls
  (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
  kn raw checked (own : raw.(Ast.Env.ind_universes) = Σ.2)
  (rawFresh : direct_freshb kn decls = true)
  (execution : ln_nested_inductive_with_flags cf guard positivity (direct_raw_ext Σ decls) kn raw ↦ Some checked) :
  ∥ ∑ source,on_inductive (lift_typing typing) Σ kn source *
    (trans_minductive_body kn source = Some checked) * (source.(ind_universes) = Σ.2) *
    inductive_surface source ∥.
Proof.
  refine (nested_inductive_with_arities_sound_using guard kernel guarded positivity psound Σ decls
    wfΣ translated kn raw checked own (check_ln_prepared_arities_with_cumulativity use_cumulativity) _ execution).
  intros signature arities. split; [exact rawFresh|].
  destruct (kernel.(kernel_injectivity) Σ wfΣ) as [hInj], (kernel.(kernel_normalization) Σ wfΣ) as [hNorm].
  refine (check_ln_prepared_arities_sound_using wfΣ hInj hNorm translated
    (direct_sortb use_sprop (direct_ext_levels Σ.1.(universes) raw.(Ast.Env.ind_universes))) _
    (guard Σ.1.(universes) raw.(Ast.Env.ind_universes) Σ.1.(retroknowledge) (stage_completed decls))
    _ kn raw signature own arities).
  - rewrite own. exact (direct_sortb_spec Σ).
  - rewrite own. exact (declaration_sound Σ decls wfΣ translated hretroW).
Qed.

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
  exact (ln_nested_inductive_sound_using guard
    (kernel_assumptions_of_inductive_resources guard resources)
    (staged_terms_soundness_for_legacy guard resources)
    (ln_cast_declarations_soundness_of_guard guard resources) positivity psound
    Σ decls wfΣ translated kn raw checked own rawFresh execution).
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
Section CheckerSoundness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc:GuardCheckerCorrect} {gbs : GuardBodyStable} guard
  (declaration_sound : ln_cast_declarations_soundness (direct_completed_guard guard))
  positivity (univs : ContextSet.t) (retro : Retroknowledge.t)
  (hunivs:on_global_univs univs) (enabled : bool)
  (reference_sound : kernel_declaration_soundness (direct_completed_guard guard)
    (ln_nested_inductive_with_flags cf guard positivity) univs retro).

Lemma ln_kernel_declaration_sound_using ds decls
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
  exact (TemplateLNEnvironment.TemplateLNEnvironment.ln_encoded_declaration_sound_using
    (direct_completed_guard guard) (ln_nested_inductive_with_flags cf guard positivity)
    univs retro hunivs declaration_sound reference_sound
    ds decls wfds translated hretro surface kn raw checked execution).
Qed.

Theorem ln_nested_sealed_declarations_sound_using raws checked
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
   destruct(ln_kernel_declaration_sound_using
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
End CheckerSoundness.

Theorem ln_nested_sealed_environment_sound_using {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc:GuardCheckerCorrect} {gbs : GuardBodyStable} guard
  (declaration_sound : ln_cast_declarations_soundness (direct_completed_guard guard)) positivity raw checked
  (reference_sound : on_global_univs raw.(Ast.Env.universes) ->
    kernel_declaration_soundness (direct_completed_guard guard)
    (ln_nested_inductive_with_flags cf guard positivity) raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge))
  (execution:ln_nested_sealed_environment_with_flags cf guard positivity raw ↦ Some checked) :
  ∥ ∑ Σ full,(wf Σ * Box (trans_global_env Σ=Some checked)) * Box (retroknowledge_wellformed_env Σ) *
   strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full ∥.
Proof.
  unfold ln_nested_sealed_environment_with_flags,ln_direct_sealed_environment_with_flags in execution.
  destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
  2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
  apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
  destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
  destruct(ln_nested_sealed_declarations_sound_using guard declaration_sound positivity raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
   univs (sealing_enabled raw.(Ast.Env.retroknowledge)) (reference_sound univs) raw.(Ast.Env.declarations) decls computed) as [[sources [full [[[[wfdecls translated] hretro] _] rel]]]].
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
Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc:GuardCheckerCorrect} {gbs : GuardBodyStable} guard
  (resources:direct_inductive_resources guard)
  positivity (psound : template_positivity_sound positivity) (univs : ContextSet.t) (retro : Retroknowledge.t)
  (hunivs:on_global_univs univs) (enabled : bool).

Local Lemma kernel_declaration_soundness_of_guard :
  kernel_declaration_soundness (direct_completed_guard guard)
    (ln_nested_inductive_with_flags cf guard positivity) univs retro.
Proof.
  refine (nested_kernel_declaration_sound_with_inductive guard resources univs retro hunivs
    (ln_nested_inductive_with_flags cf guard positivity) _).
  intros Σ prefix formed erased hretroW name block result fresh own observed.
  exact (ln_nested_inductive_sound guard resources positivity psound Σ prefix formed erased
    name block result own (hretroW := hretroW) fresh observed).
Qed.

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
  exact (ln_kernel_declaration_sound_using guard (ln_cast_declarations_soundness_of_guard guard resources) positivity univs retro hunivs kernel_declaration_soundness_of_guard ds decls wfds translated hretro surface kn raw checked execution).
Qed.

Theorem ln_nested_sealed_declarations_sound raws checked
  (execution:ln_direct_sealed_declarations_with_flags cf (direct_completed_guard guard) (ln_nested_inductive_with_flags cf guard positivity)
   univs retro enabled raws ↦ Some checked) :
  ∥ ∑ ds full, on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ds retro) *
   surface_inductives (mk_global_env univs ds retro) *
   strip_rel retro (body_typed univs retro) ds full ∥.
Proof.
  exact (ln_nested_sealed_declarations_sound_using guard (ln_cast_declarations_soundness_of_guard guard resources) positivity univs retro hunivs enabled kernel_declaration_soundness_of_guard raws checked execution).
Qed.

End Correctness.

Theorem ln_nested_sealed_environment_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc:GuardCheckerCorrect} {gbs : GuardBodyStable} guard
  (resources : direct_inductive_resources guard) positivity (psound : template_positivity_sound positivity) raw checked
  (execution:ln_nested_sealed_environment_with_flags cf guard positivity raw ↦ Some checked) :
  ∥ ∑ Σ full,(wf Σ * Box (trans_global_env Σ=Some checked)) * Box (retroknowledge_wellformed_env Σ) *
   strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full ∥.
Proof.
  refine (ln_nested_sealed_environment_sound_using guard
    (ln_cast_declarations_soundness_of_guard guard resources) positivity raw checked
    _ execution).
  intro hunivs.
  exact (kernel_declaration_soundness_of_guard guard resources positivity psound
    raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) hunivs).
Qed.

Theorem run_template_ln_sealed_kernel_environment_with_flags_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
  (gbs : forall cf, @GuardBodyStable cf gc)
  cf raw (certificate : direct_kernel_environment_certificate_with_flags cf) checked:
  run_template_ln_sealed_kernel_environment_with_flags cf raw ↦ Some checked ->
  ∥ ∑ Σ full,
  (@wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
  Box (trans_global_env Σ=Some checked)) *
  strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full∥.
Proof.
  intro computed. destruct certificate as [gcc tgco tgob assumptions].
  destruct(ln_nested_sealed_environment_sound (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) (gbs:=gbs cf) template_recursive_guard
   (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_correspondence tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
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
Qed.

Theorem run_template_ln_sealed_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
  (gbs : forall cf, @GuardBodyStable cf gc)
  sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
  run_template_ln_sealed_kernel_environment sprop raw ↦ Some checked ->
  ∥ ∑ (cf:checker_flags) Σ,wf Σ * Box (trans_global_env Σ=Some checked) ∥.
Proof.
  intro computed.
  destruct(run_template_ln_sealed_kernel_environment_uniform_sound gbs sprop raw certificate checked computed)
   as [[cf [Σ [full [[wellformed translated] _]]]]].
  apply sq. exists cf,Σ. split; [exact (wf_uniform_production _ wellformed)|exact translated].
Qed.

Theorem run_template_ln_sealed_kernel_environment_full_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
  (gbs : forall cf, @GuardBodyStable cf gc)
  sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
  run_template_ln_sealed_kernel_environment sprop raw ↦ Some checked ->
  ∥ ∑ (cf:checker_flags) Σ full, (wf Σ * Box (trans_global_env Σ=Some checked)) *
   strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full *
   wf (strip_env Σ.(universes) Σ.(retroknowledge) full) ∥.
Proof.
  intro computed. destruct certificate as [gcc tgco tgob assumptions].
  pose (cf := cumulative_checker_flags sprop).
  destruct(ln_nested_sealed_environment_sound (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) (gbs:=gbs cf) template_recursive_guard
   (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_correspondence tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
   template_uniform_positivity_check template_uniform_positivity_sound raw checked computed)
   as [[Σ [full [[[wellformed translated] _] rel]]]].
  have production := wf_uniform_production _ wellformed.
  apply sq. exists cf,Σ,full. split; [split; [split; [exact production|exact translated]|exact rel]|].
  destruct Σ as [univs ds retro]. cbn in rel |- *.
  exact (strip_on_global_env (gcc:=gcc) (gbs:=gbs cf) univs retro ds full rel production).
Qed.

(** ** The incremental prefix checked by the locally nameless walk *)

Section LNPrefix.
Context {tgc : TemplateGuardChecker} (sprop : bool).
Definition ln_sealed_declarations retro :=
  ln_direct_sealed_declarations sprop (direct_completed_guard template_recursive_guard)
    (ln_nested_inductive sprop template_recursive_guard template_uniform_positivity_check)
    ContextSet.empty retro (sealing_enabled retro).

Fixpoint ln_extend_declarations retro checked (delta : Ast.Env.global_declarations) :=
  match delta with
  | [] => p_ret (Some checked)
  | (kn,raw)::rest =>
   direct_bind (ln_extend_declarations retro checked rest) (fun prefix =>
     incremental_declaration_progress kn prefix (direct_bind (template_syntax_scope (ln_declaration sprop
       (direct_completed_guard template_recursive_guard)
       (ln_nested_inductive sprop template_recursive_guard template_uniform_positivity_check)
       ContextSet.empty retro prefix kn raw))
       (fun body => p_ret (Some ((kn,template_seal_decl (sealing_enabled retro) body)::prefix)))))
  end.

Lemma ln_extend_reference retro raws checked delta answer :
  ln_sealed_declarations retro raws ↦ Some checked ->
  ln_extend_declarations retro checked delta ↦ answer ->
  ln_sealed_declarations retro (delta ++ raws) ↦ answer.
Proof.
  induction delta as [|[kn raw] delta IH] in answer |- *; intros previous extended.
  - cbn in extended. apply hasdef_ret_inv in extended. now subst answer.
  - cbn [ln_extend_declarations] in extended.
   unfold direct_bind in extended.
   apply hasdef_bind_inv in extended as [[prefix|] [first rest]].
   + cbn [app ln_sealed_declarations ln_direct_sealed_declarations ln_direct_sealed_declarations_with_flags].
     unfold direct_bind. eapply hasdef_bind; [exact (IH _ previous first)|exact rest].
   + cbn [app ln_sealed_declarations ln_direct_sealed_declarations ln_direct_sealed_declarations_with_flags].
     unfold direct_bind. eapply hasdef_bind; [exact (IH _ previous first)|exact rest].
Qed.

(** The stored prefix. The raw declarations are kept ([ln_raw = Some _])
    only while sealing is disabled, i.e. until the retroknowledge is
    complete; afterwards they exist only in the proof [ln_execution].
    A retroknowledge change after that point is refused (fail closed). *)
Record ln_kernel_prefix := {
  ln_retro : Retroknowledge.t;
  ln_raw : option Ast.Env.global_declarations;
  ln_checked : Ast.Env.global_declarations;
  ln_execution : exists raws, ln_sealed_declarations ln_retro raws ↦ Some ln_checked /\
   (forall kept, ln_raw = Some kept -> raws = kept)
}.

Definition ln_keep retro (raws : Ast.Env.global_declarations) :=
  if sealing_enabled retro then None else Some raws.

Lemma ln_keep_spec retro raws kept : ln_keep retro raws = Some kept -> raws = kept.
Proof. unfold ln_keep. destruct (sealing_enabled retro); [discriminate|now intros [= ->]]. Qed.

Lemma ln_empty_execution :
  exists raws, ln_sealed_declarations Retroknowledge.empty raws ↦ Some [] /\
   (forall kept, Some [] = Some kept -> raws = kept).
Proof. exists []. split; [apply hasdef_ret|now intros kept [= ->]]. Qed.

Definition ln_empty : ln_kernel_prefix :=
  {| ln_retro := Retroknowledge.empty;
    ln_raw := Some []; ln_checked := [];
    ln_execution := ln_empty_execution |}.

Definition ln_extend (retro : Retroknowledge.t)
  (delta : Ast.Env.global_declarations) (prefix : ln_kernel_prefix) :
  partial (option ln_kernel_prefix).
Proof.
  destruct (incremental_retro_eq retro prefix.(ln_retro)) as [same|different].
  - subst retro.
   refine (p_bind (incremental_observe
     (ln_extend_declarations prefix.(ln_retro) prefix.(ln_checked) delta))
     (fun observed => _)).
   destruct observed as [result run]. destruct result as [checked|].
   + refine (p_ret (Some {| ln_retro := prefix.(ln_retro);
       ln_raw := match prefix.(ln_raw) with
         | Some kept => ln_keep prefix.(ln_retro) (delta ++ kept) | None => None end;
       ln_checked := checked; ln_execution := _ |})).
     destruct prefix.(ln_execution) as [raws [previous kept]].
     exists (delta ++ raws). split; [eapply ln_extend_reference; [exact previous|exact run]|].
     intros kept' hk. destruct prefix.(ln_raw) as [k|]; [|discriminate].
     rw (kept k eq_refl). exact (ln_keep_spec _ _ _ hk).
   + exact (p_ret None).
  - destruct prefix.(ln_raw) as [kept|] eqn:hraw.
   2: exact (p_ret None).
   refine (p_bind (incremental_observe
     (ln_extend_declarations retro [] (delta ++ kept)))
     (fun observed => _)).
   destruct observed as [result run]. destruct result as [checked|].
   + refine (p_ret (Some {| ln_retro := retro;
       ln_raw := ln_keep retro (delta ++ kept);
       ln_checked := checked; ln_execution := _ |})).
     exists (delta ++ kept). split; [|exact (ln_keep_spec _ _)].
     assert (empty : ln_sealed_declarations retro [] ↦ Some []).
     { cbn [ln_sealed_declarations ln_direct_sealed_declarations ln_direct_sealed_declarations_with_flags]. apply hasdef_ret. }
     assert (all_checked : ln_sealed_declarations retro
       ((delta ++ kept) ++ []) ↦ Some checked).
     { eapply ln_extend_reference; [exact empty|exact run]. }
     now rw app_nil_r in all_checked.
   + exact (p_ret None).
Defined.

Definition ln_checked_environment (prefix : ln_kernel_prefix) : Ast.Env.global_env :=
  {| Ast.Env.universes := ContextSet.empty;
    Ast.Env.declarations := prefix.(ln_checked);
    Ast.Env.retroknowledge := prefix.(ln_retro) |}.

Theorem ln_kernel_reference prefix :
  exists raw, Ast.Env.retroknowledge raw = prefix.(ln_retro) /\
  Ast.Env.universes raw = ContextSet.empty /\
  run_template_ln_sealed_kernel_environment sprop raw ↦ Some (ln_checked_environment prefix).
Proof.
  destruct prefix.(ln_execution) as [raws [execution _]].
  exists {| Ast.Env.universes := ContextSet.empty; Ast.Env.declarations := raws;
   Ast.Env.retroknowledge := prefix.(ln_retro) |}.
  split; [reflexivity|split; [reflexivity|]].
  unfold run_template_ln_sealed_kernel_environment, run_template_ln_sealed_kernel_environment_with_flags,
    ln_nested_sealed_environment_with_flags, ln_direct_sealed_environment_with_flags.
  cbn [Ast.Env.universes Ast.Env.retroknowledge Ast.Env.declarations].
  destruct (on_global_univs_dec ContextSet.empty) as [valid|invalid].
  - unfold direct_bind. eapply hasdef_bind; [exact execution|apply hasdef_ret].
  - exfalso. apply invalid. repeat split.
   + intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
   + intros x member. unfold global_levels in member. cbn in member.
     apply LevelSet.singleton_spec in member. subst x. reflexivity.
   + exists {| valuation_mono := fun _ => xH; valuation_poly := fun _ => 0 |}.
     intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
Qed.
End LNPrefix.
