(* Distributed under the terms of the MIT license. *)
(** Exact acceptance on the ordinary-positivity fragment supported by the checker. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateFenv TemplateConversion TemplateDirectKernelEnvironment TemplateDirectInductiveCompleteness
  TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck TemplateDirectEnvCheck
  TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateConversionFoundations
  TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel
  TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk PCUICEqualityDec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_declaration_ordinary_positivity univs retro ds kn d : Type :=
  match d with
  | ConstantDecl _ => unit
  | InductiveDecl md => direct_ordinary_positivity
      (mk_global_env univs ds retro, md.(ind_universes)) kn md
  end.

Fixpoint direct_declarations_ordinary_positivity univs retro ds : Type :=
  match ds with
  | [] => unit
  | (kn, d) :: ds =>
      direct_declarations_ordinary_positivity univs retro ds *
      direct_declaration_ordinary_positivity univs retro ds kn d
  end.

Definition direct_environment_ordinary_positivity (Σ : global_env) :=
  direct_declarations_ordinary_positivity Σ.(universes) Σ.(retroknowledge) Σ.(declarations).

Section Complete.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_kernel_declaration_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (ordinary : direct_declaration_ordinary_positivity univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hprefix : retroknowledge_wellformed_env (mk_global_env univs ds retro)) :
  direct_global_declaration use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
    univs retro (fenv_of decls) kn raw ↦ Some raw.
Proof using resources complete hunivs.
Admitted. (* PROTO-ADMIT: S2.  As [direct_global_declaration_complete]. *)

Theorem direct_kernel_declarations_complete ds raws
    (valid : on_global_decls (lift_typing typing) univs retro ds)
    (ordinary : direct_declarations_ordinary_positivity univs retro ds)
    (erased : trans_global_decls ds = Some raws)
    (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
      d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hnat : natlit_wellformed (mk_global_env univs ds retro))
  :
  direct_global_declarations use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
    univs retro raws ↦ Some raws.
Proof using resources complete hunivs.
Admitted. (* PROTO-ADMIT: S2.  As [direct_global_declarations_complete]. *)
End Complete.

Theorem direct_kernel_environment_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (erased : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) :
  direct_kernel_environment use_sprop guard raw ↦ Some raw.
Proof.
  pose proof (hdecls := retroknowledge_wellformed_decls Σ hretro).
  pose proof (hnat := proj2 hretro). clear hretro.
  destruct Σ as [univs ds retro]. cbn [declarations retroknowledge] in hdecls.
  change (option_map (fun decls => {| Ast.Env.universes := univs; Ast.Env.declarations := decls;
    Ast.Env.retroknowledge := retro |}) (trans_global_decls ds) = Some raw) in erased.
  destruct (trans_global_decls ds) as [decls|] eqn:translated; [|discriminate].
  cbn in erased. injection erased as <-.
  unfold direct_kernel_environment, direct_global_environment. cbn.
  destruct (on_global_univs_dec univs) as [universes|bad]; [|exact (False_rect _ (bad valid.1))].
  eapply direct_bind_some.
  - exact (direct_kernel_declarations_complete guard resources complete univs retro valid.1 ds decls valid.2 ordinary translated hdecls hnat).
  - apply hasdef_ret.
Qed.

Theorem check_template_kernel_environment_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide}
    {tgob : TemplateGuardObligations} (assumptions : direct_kernel_assumptions)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (erased : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ)
    (certificate : direct_kernel_environment_certificate use_sprop) :
  check_template_kernel_environment use_sprop raw certificate = Some raw.
Proof.
  unfold check_template_kernel_environment.
  apply (proj1 (hasdef_equiv _ _ _)).
  exact (direct_kernel_environment_complete template_recursive_guard (template_guard_resources assumptions)
    (fun Σ se wfΣ built translated => sq (template_guard_complete Σ se built translated wfΣ)) Σ raw valid ordinary erased hretro).
Qed.
