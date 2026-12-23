(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICWeakeningEnv PCUICPrimitiveFree PCUICWfUniverses PCUICGuard PCUICGlobalEnv PCUICEnvUniverses
  PCUICPositivityDefault PCUICComparisonPositivity PCUICUniformPositivity PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateDirectCheck
  TemplateDirectInductive TemplateDirectInductiveCorrectness TemplateDirectDeclarationCheck
  TemplateDirectEnvCheck TemplateNestedInductive TemplateNestedKernel TemplateInductiveCheck
  TemplateRecursiveInstances TemplatePositivitySpecification TemplateNestedUniformPositivity
  TemplateGuardSpecification TemplateSyntaxSharingScope TemplateRecursiveWellformed
  TemplateDirectKernelEnvironment TemplateKernelView.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckEliminations.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateLeanGuard.
From MetaRocq.SetModel Require Import NestedCertificate StagedReadback ReadbackCache
  NestedReadback ReadbackContext.
From Partial Require Import Util Partial.
Set Default Goal Selector "!".

Module ReadbackEnvironment.
Module E := Ast.Env.
Module S := StagedReadback.
Module C := ReadbackCache.

(** The Template checker sees every declaration. Only successfully validated
    readbacks enter the PCUIC cache. Nothing is reconstructed from a future
    declaration or from an arbitrary preimage of the whole environment. *)
Section Run.
Context {cf : checker_flags} {gc : GuardChecker}.
Variable decide : global_env_ext -> context -> mfixpoint -> bool.
Variable positivity : template_positivity_check.
Variable univs : ContextSet.t.
Variable retro : Retroknowledge.t.

(** Try the empty context first. This also handles a closed block inside
    an enclosing binder whose type the reader does not support. *)
Definition with_context cache : TemplateGuardChecker :=
  {| template_guard := fun u decl r ds co ctx raw =>
       if co then false else
       let Σ := (mk_global_env u cache r, decl) in
       @template_guard lean_template_guard u decl r ds false ctx raw &&
       (NestedReadback.validate Σ (decide Σ) [] raw ||
        match ctx with
        | [] => false
        | _ => ReadbackContext.validate decide Σ ctx raw
        end) |}.

Definition guard cache : direct_staged_guard :=
  @template_recursive_guard (with_context cache).

Definition declaration cache :=
  direct_global_declaration use_sprop (direct_completed_guard (guard cache))
    (check_inductive use_sprop (guard cache) positivity) univs retro.

Definition extend cache kn (checked : E.global_decl) :=
  match checked with
  | E.InductiveDecl m =>
    match C.select (mk_global_env univs cache retro) kn m with
    | Some a => (kn,InductiveDecl a) :: cache
    | None => cache
    end
  | _ => cache
  end.

Fixpoint declarations (raws : E.global_declarations) :
    partial (option (E.global_declarations * global_declarations)) :=
  match raws with
  | [] => p_ret (Some ([], []))
  | (kn,raw)::rest =>
    direct_bind (declarations rest) (fun state =>
      direct_bind (template_syntax_scope (declaration state.2 state.1 kn raw))
        (fun head => p_ret (Some ((kn,head)::state.1, extend state.2 kn head))))
  end.

(** Changing the guard with each prefix does not change the view used
    by the kernel's import and export correctness proofs. *)
Lemma declarations_view raws decls cache :
  declarations raws ↦ Some (decls,cache) ->
  decls = kernel_decls_view univs retro raws /\
  Forall (fun kd => kernel_decl_ok kd.2) raws.
Proof.
  induction raws as [|[kn raw] rest ih] in decls,cache |- *; intro exec.
  - apply kernel_ret_inv in exec. injection exec as <- <-. split; constructor.
  - cbn [declarations] in exec.
    apply kernel_direct_bind_inv in exec as [[prefix prior] [tail exec]].
    apply kernel_direct_bind_inv in exec as [head [accepted ret]].
    apply kernel_ret_inv in ret. injection ret as <- <-.
    destruct (ih _ _ tail) as [-> rest_ok].
    destruct (nested_kernel_global_declaration_inv _ _ _ _ _ _ _ _ _ _ accepted)
      as [-> head_ok]. split; [reflexivity|now constructor].
Qed.

Section Correctness.
Local Arguments kn_fresh {_ _ _ _ _ _ _} _.
Local Arguments on_udecl_udecl {_ _ _ _ _ _ _} _.
Local Arguments on_global_decl_d {_ _ _ _ _ _ _} _.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Hypothesis sound : forall Σ Γ mf, decide Σ Γ mf = true -> fix_guard Σ Γ mf.
Hypothesis psound : template_positivity_sound positivity.
Hypothesis kernel : direct_kernel_assumptions.
Hypothesis hunivs : on_global_univs univs.

Definition agrees cache ds :=
  lookup_agree (mk_global_env univs cache retro) (mk_global_env univs ds retro).

Lemma skip cache ds kn d :
  agrees cache ds -> fresh_global kn ds -> agrees cache ((kn,d)::ds).
Proof.
  intros [u found incl r] fresh. split; [exact u| | |exact r].
  - intros c decl h. specialize (found _ _ h). cbn.
    destruct (eqb_spec c kn) as [->|]; [|exact found].
    apply fresh_global_iff_lookup_global_None in fresh. cbn in found. congruence.
  - intros x member. right. exact (incl _ member).
Qed.

Lemma guard_spec (Σ : global_env_ext) cache stage :
  lookup_agree (mk_global_env Σ.1.(universes) cache Σ.1.(retroknowledge)) Σ.1 ->
  wf Σ ->
  direct_recursive_guard_spec (Σ := Σ)
    (guard cache Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) stage).
Proof.
  intros agree well. apply direct_recursive_guard_blocks.
  intros Γ co raw initial erased local _ _ ok.
  destruct co; [discriminate|]. unfold direct_recursive_representative.
  rewrite erased.
  apply andb_prop in ok as [checked shape].
  apply andb_prop in checked as [lean valid].
  apply orb_prop in valid as [closed|captured].
  - refine (S.prefix_sound_agree decide sound Σ cache stage Γ raw agree well local _).
    apply andb_true_intro. split; [|exact shape].
    apply andb_true_intro. exact (conj lean closed).
  - destruct Γ; [discriminate|].
    exact (ReadbackContext.validate_sound decide sound kernel Σ _ _ raw agree well local captured).
Qed.

Lemma resources cache ds φ :
  agrees cache ds ->
  prefix_resources (guard cache) (mk_global_env univs ds retro,φ).
Proof.
  intro agree. destruct kernel as [inj norm cmp].
  constructor; [exact inj|exact norm|exact cmp|].
  intros Σ stage current well _.
  refine (guard_spec Σ cache stage _ well).
  destruct current as [->|[kn [md ->]]]; [exact agree|].
  apply skip; [exact agree|]. destruct well as [_ valid].
  inversion valid as [|? ? ? _ data]. exact data.(kn_fresh).
Qed.

Lemma accepted_formation cache decls kn raw m :
  declaration cache decls kn raw ↦ Some (E.InductiveDecl m) ->
  template_inductive_formation_okb kn m = true /\
  positivity decls (template_positivity_environment_of (mk_global_env univs [] retro)) kn m ↦ true.
Proof.
  intro exec.
  destruct (nested_kernel_global_declaration_inv _ _ _ _ _ _ _ _ _ _ exec) as [shape _].
  destruct raw as [c|b]; [cbn [kernel_decl_view] in shape; destruct (direct_registered_tags retro kn); discriminate|].
  unfold declaration, direct_global_declaration in exec.
  destruct (direct_freshb kn decls); [|kernel_none].
  match type of exec with context [if ?c then _ else _] => destruct c end; [|kernel_none].
  apply nested_direct_bind_some_inv in exec as [checked [run ret]].
  apply kernel_ret_inv in ret. injection ret as ->.
  unfold check_inductive, check_inductive_with_arities in run. cbv zeta in run.
  apply nested_direct_bind_some_inv in run as [sig [_ run]].
  apply nested_direct_bind_some_inv in run as [bs [_ run]].
  destruct (template_inductive_formation_okb _ _) eqn:ok; [|kernel_none].
  apply kernel_bind_inv in run as [[|] [pos run]]; [|kernel_none].
  apply kernel_ret_inv in run. injection run as <-. split; [exact ok|exact pos].
Qed.

(** A successful cache entry chooses the source declaration for this step.
    Otherwise retain the ordinary source witness and weaken cache agreement. *)
Lemma step cache ds decls kn raw head :
  agrees cache ds ->
  on_global_decls (lift_typing typing) univs retro ds ->
  trans_global_decls ds = Some decls ->
  retroknowledge_wellformed_env (mk_global_env univs ds retro) ->
  surface_inductives (mk_global_env univs ds retro) ->
  declaration cache decls kn raw ↦ Some head ->
  ∥ ∑ d, on_global_decls_data (lift_typing typing) univs retro ds kn d *
    (trans_global_decl kn d = Some head) *
    retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) *
    surface_inductives (mk_global_env univs ((kn,d)::ds) retro) *
    agrees (extend cache kn head) ((kn,d)::ds) ∥.
Proof.
  intros agree wfds tr ready fields exec.
  assert (normal : ∥ ∑ d, on_global_decls_data (lift_typing typing) univs retro ds kn d *
    (trans_global_decl kn d = Some head) *
    retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) *
    surface_inductives (mk_global_env univs ((kn,d)::ds) retro) ∥).
  { refine (nested_kernel_declaration_sound_at (guard cache) univs retro hunivs ds
      (fun φ => resources cache ds φ agree) (check_inductive use_sprop (guard cache) positivity)
      _ decls wfds tr ready fields kn raw head exec).
    intros [env φ] prefix same well erased retroW name block result _ own run.
    cbn in same. subst env.
    exact (nested_inductive_sound_at _ _ psound _ (resources cache ds φ agree)
      (hretroW := retroW) prefix well erased name block result own run). }
  destruct normal as [[d [[[typed back] ready'] fields']]].
  assert (fallback : ∥ ∑ d, on_global_decls_data (lift_typing typing) univs retro ds kn d *
    (trans_global_decl kn d = Some head) *
    retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) *
    surface_inductives (mk_global_env univs ((kn,d)::ds) retro) *
    agrees cache ((kn,d)::ds) ∥).
  { constructor. exists d. exact ((((typed,back),ready'),fields'),skip _ _ _ _ agree typed.(kn_fresh)). }
  destruct head as [c|m]; [exact fallback|]. unfold extend.
  destruct (C.select _ _ _) as [a|] eqn:selected; [|exact fallback].
  destruct d as [c|md]; [discriminate|].
  cbn [trans_global_decl] in back.
  destruct (trans_minductive_body kn md) as [b|] eqn:body; [|discriminate].
  injection back as ->.
  destruct (accepted_formation cache decls kn raw m exec) as [tests pos].
  pose (Σ := (mk_global_env univs ds retro,md.(ind_universes)) : global_env_ext).
  assert (fresh : lookup_env Σ kn = None).
  { apply fresh_global_iff_lookup_global_None. exact typed.(kn_fresh). }
  assert (well : wf Σ) by exact (box hunivs,wfds).
  pose proof (wf_arities_env (mdecl := md) hunivs wfds typed.(kn_fresh)
    typed.(on_udecl_udecl) typed.(on_global_decl_d)) as ar.
  destruct (C.select_sound _ Σ kn md m a positivity psound kernel decls agree eq_refl
    well (retroknowledge_wellformed_of_env Σ ready) tr fresh eq_refl ar
    typed.(on_global_decl_d) body tests pos selected) as [[[[valid erased] own] surface]].
  constructor. exists (InductiveDecl a). split; [|exact (lookup_agree_add _ _ _ agree)].
  split; [split; [split|]|].
  - refine {| kn_fresh := typed.(kn_fresh); on_udecl_udecl := _; on_global_decl_d := _ |}.
    + cbn. rewrite own. exact typed.(on_udecl_udecl).
    + cbn. rewrite own. exact valid.
  - cbn. now rewrite erased.
  - apply (retroknowledge_wellformed_cons _ _ _ _ _ ready). intros tag c _ e. discriminate e.
  - apply surface_inductives_cons; [exact fields|now intros ? [= <-]].
Qed.

Lemma declarations_sound raws decls cache :
  declarations raws ↦ Some (decls,cache) ->
  ∥ ∑ ds, on_global_decls (lift_typing typing) univs retro ds *
    (trans_global_decls ds = Some decls) *
    retroknowledge_wellformed_env (mk_global_env univs ds retro) *
    surface_inductives (mk_global_env univs ds retro) *
    agrees cache ds ∥.
Proof.
  induction raws as [|[kn raw] rest ih] in decls,cache |- *; intro exec.
  - apply kernel_ret_inv in exec. injection exec as <- <-.
    constructor. exists []. split; [split; [split; [split|]|]|].
    + constructor.
    + reflexivity.
    + apply retroknowledge_wellformed_nil.
    + intros name md. discriminate.
    + split; cbn; [apply incl_cs_refl|auto|auto|apply Retroknowledge.extends_refl].
  - cbn [declarations] in exec.
    apply nested_direct_bind_some_inv in exec as [[prefix prior] [tail exec]].
    apply nested_direct_bind_some_inv in exec as [head [accepted ret]].
    apply kernel_ret_inv in ret. injection ret as <- <-.
    destruct (ih _ _ tail) as [[ds [[[[well tr] ready] fields] agree]]].
    destruct (step prior ds prefix kn raw head agree well tr ready fields accepted)
      as [[d [[[[typed back] ready'] fields'] agree']]].
    constructor. exists ((kn,d)::ds). refine ((((_, _),ready'),fields'),agree').
    + constructor; assumption.
    + now apply trans_global_declarations_cons.
Qed.

End Correctness.
End Run.

Section Nested.
Context {cf : checker_flags} (evidence : global_env -> mfixpoint -> Prop).
Local Instance policy : GuardChecker := NestedCertificate.policy evidence.
Local Instance laws : GuardCheckerCorrect := NestedCertificate.C.correct evidence cf.

Definition run (raw : E.global_env) : partial (option E.global_env) :=
  let u := raw.(E.universes) in
  let r := raw.(E.retroknowledge) in
  if on_global_univs_dec u then
    direct_bind (declarations S.decision template_uniform_positivity_check
      u r raw.(E.declarations))
      (fun state => p_ret (Some (direct_prefix u r state.1)))
  else p_ret None.

Theorem run_view raw checked :
  run raw ↦ Some checked ->
  checked = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
  unfold run. destruct (on_global_univs_dec raw.(E.universes)); intro exec; [|kernel_none].
  apply kernel_direct_bind_inv in exec as [[decls cache] [walk ret]].
  apply kernel_ret_inv in ret. injection ret as <-.
  destruct (declarations_view _ _ _ _ _ _ _ walk) as [-> ok]. split; [reflexivity|exact ok].
Qed.

Theorem run_sound (kernel : direct_kernel_assumptions) raw checked :
  run raw ↦ Some checked ->
  ∥ ∑ Σ, wf Σ * Box (trans_global_env Σ = Some checked) *
    Box (retroknowledge_wellformed_env Σ) ∥.
Proof.
  unfold run. destruct (on_global_univs_dec raw.(E.universes)) as [u|bad];
    intro exec; [|kernel_none].
  apply nested_direct_bind_some_inv in exec as [[decls cache] [walk ret]].
  apply kernel_ret_inv in ret. injection ret as <-.
  destruct (declarations_sound
    (pc := uniform_comparison_positivity_criterion (convSpec0 typing))
    (pst := uniform_comparison_positivity_stable)
    S.decision template_uniform_positivity_check _ _
    (S.decision_sound evidence) template_uniform_positivity_sound
    (uniform_kernel_assumptions kernel) u _ _ _ walk)
    as [[ds [[[[valid tr] ready] _] _]]].
  constructor. exists (mk_global_env raw.(E.universes) ds raw.(E.retroknowledge)).
  split; [split|exact (box ready)].
  - apply wf_uniform_production. exact (box u,valid).
  - constructor. unfold trans_global_env. cbn [PE.declarations]. now rewrite tr.
Qed.

Definition check raw (terminates : defined (run raw)) := value (run raw) terminates.

Corollary check_sound (kernel : direct_kernel_assumptions) raw terminates checked :
  check raw terminates = Some checked ->
  ∥ ∑ Σ, wf Σ * Box (trans_global_env Σ = Some checked) *
    Box (retroknowledge_wellformed_env Σ) ∥.
Proof.
  intro ok. exact (run_sound kernel _ _ (proj2 (hasdef_equiv _ _ terminates) ok)).
Qed.
End Nested.
End ReadbackEnvironment.
