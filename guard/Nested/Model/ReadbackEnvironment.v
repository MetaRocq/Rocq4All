(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSize PCUICTyping PCUICGuardSpecification
  PCUICWeakeningEnv PCUICPrimitiveFree PCUICWfUniverses PCUICGuard PCUICGlobalEnv PCUICEnvUniverses
  PCUICPositivityDefault PCUICComparisonPositivity PCUICUniformPositivity PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateDirectCheck
  TemplateDirectInductive TemplateDirectInductiveCorrectness TemplateDirectDeclarationCheck
  TemplateDirectEnvCheck TemplateNestedInductive TemplateNestedKernel TemplateInductiveCheck
  TemplateRecursiveInstances TemplatePositivitySpecification TemplateNestedUniformPositivity
  TemplateGuardSpecification TemplateSyntaxSharingScope TemplateRecursiveWellformed
  TemplateDirectKernelEnvironment TemplateKernelView.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckEliminations.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateLeanGuard TemplateStructuralGuard.
From MetaRocq.SetModel Require Import NestedCertificate StagedReadback ReadbackCache
  NestedReadback ReadbackContext CandidateTyping ReplayObligations Nonrecursive.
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
    an enclosing binder whose type the reader does not support. The
    preliminary filter also admits blocks with no calls. Both routes
    require the same annotated typing and obligation checks. *)
Definition with_context cache : TemplateGuardChecker :=
  {| template_guard := fun u decl r ds co ctx raw =>
       if co then false else
       let Σ := (mk_global_env u cache r, decl) in
       (@template_guard lean_template_guard u decl r ds false ctx raw ||
        Nonrecursive.free (map template_guard_definition raw)) &&
       (NestedReadback.validate Σ (decide Σ) [] raw ||
        match ctx with
        | [] => false
        | _ => ReadbackContext.validate decide Σ ctx raw
        end) |}.

Definition guard cache : direct_staged_guard :=
  @template_recursive_guard (with_context cache).

Definition declaration cache :=
  direct_global_declaration_with_flags cf (direct_completed_guard (guard cache))
    (check_inductive_with_flags cf (guard cache) positivity) univs retro.

(** A constant enters the cache only with a checked type and, for
    definitions, a checked body. The body may contain fixpoints. *)
Definition value_check Σ b A :=
  let fuel := size b in
  CandidateTyping.body_with Σ (CandidateTyping.certificate Σ (decide Σ) fuel)
    fuel [] b A.

Definition constant (cache : global_env) (raw : E.constant_body) :=
  let Σ := (cache,raw.(E.cst_universes)) in
  let build A b :=
    Some {| cst_type := A; cst_body := b; cst_universes := raw.(E.cst_universes);
      cst_relevance := raw.(E.cst_relevance); cst_quot := None;
      cst_height := raw.(E.cst_height); cst_abbrev := raw.(E.cst_abbrev);
      cst_opaque := raw.(E.cst_opaque) |} in
  match raw.(E.cst_quot), C.read Σ [] raw.(E.cst_type) with
  | None, Some (A,tSort s) =>
    if (relevance_of_sort s == raw.(E.cst_relevance)) &&
       eqb_template_term (trans A) raw.(E.cst_type) &&
       ReplayObligations.exactb Σ [] A (tSort s) then
      match raw.(E.cst_body) with
      | None => build A None
      | Some b =>
        match NestedReadback.read Σ (size (template_guard_skeleton b)) [] b (Some A) with
        | Some (a,_) => if eqb_template_term (trans a) b && value_check Σ a A
                        then build A (Some a) else None
        | None => None end
      end
    else None
  | _, _ => None end.

Definition extend cache kn (checked : E.global_decl) :=
  match checked with
  | E.InductiveDecl m =>
    match C.select (mk_global_env univs cache retro) kn m with
    | Some a => (kn,InductiveDecl a) :: cache
    | None => cache
    end
  | E.ConstantDecl c =>
    match direct_registered_tags retro kn with
    | [] =>
      match constant (mk_global_env univs cache retro) c with
      | Some a => (kn,ConstantDecl a) :: cache
      | None => cache end
    | _ => cache end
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
    destruct (nested_kernel_global_declaration_inv_with_flags _ _ _ _ _ _ _ _ _ _ accepted)
      as [-> head_ok]. split; [reflexivity|now constructor].
Qed.

(** Run 341: the cache built by [declarations] is a function of the
    accepted declarations alone ([extend] reads no raw input). *)
Fixpoint replay (decls : E.global_declarations) : global_declarations :=
  match decls with
  | [] => []
  | (kn,head)::rest => extend (replay rest) kn head
  end.

Lemma declarations_cache raws decls cache :
  declarations raws ↦ Some (decls,cache) -> cache = replay decls.
Proof.
  induction raws as [|[kn raw] rest ih] in decls,cache |- *; intro exec.
  - apply kernel_ret_inv in exec. injection exec as <- <-. reflexivity.
  - cbn [declarations] in exec.
    apply kernel_direct_bind_inv in exec as [[prefix prior] [tail exec]].
    apply kernel_direct_bind_inv in exec as [head [accepted ret]].
    apply kernel_ret_inv in ret. injection ret as <- <-.
    cbn [replay]. now rewrite (ih _ _ tail).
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

Lemma constant_sound cache env kn c a :
  lookup_agree cache env -> constant cache c = Some a ->
  on_constant_decl (lift_typing typing) (env,c.(E.cst_universes)) kn a *
  (trans_constant_body a = c) * (a.(cst_universes) = c.(E.cst_universes)).
Proof.
  intros agree. destruct c as [T b u rel q h ab op]. unfold constant. cbn [E.cst_universes E.cst_type E.cst_body E.cst_relevance E.cst_quot E.cst_height E.cst_abbrev E.cst_opaque].
  destruct q; [discriminate|].
  destruct (C.read (cache,u) [] T) as [[A U]|]; [|discriminate].
  destruct U; try discriminate.
  match goal with |- context [if ?test then _ else _] =>
    destruct test eqn:ok; [|discriminate] end.
  apply andb_prop in ok as [[relevant erased]%andb_prop sorted].
  apply eqb_eq in relevant.
  assert (trans A = T) by (destruct (eqb_template_term_spec (trans A) T); congruence). subst T.
  pose proof (C.transfer (cache,u) (env,u) [] A _ agree eq_refl
    (ReplayObligations.exactb_sound _ _ _ _ ltac:(constructor) sorted)) as ty.
  destruct b as [b|].
  - destruct (NestedReadback.read (cache,u) (size (template_guard_skeleton b)) [] b (Some A)) as [[a' _]|]; [|discriminate].
    destruct (eqb_template_term (trans a') b && value_check (cache,u) a' A) eqn:body; [|discriminate].
    apply andb_prop in body as [same valid].
    assert (back : trans a' = b) by (destruct (eqb_template_term_spec (trans a') b); congruence).
    intro e. injection e as <-.
    split; [split|reflexivity].
    + split; [split|constructor; exact I].
      * refine (C.transfer (cache,u) (env,u) [] a' A agree eq_refl _).
        exact (CandidateTyping.body_with_sound _ _
          (CandidateTyping.certificate_sound _ _ (sound _) (size a')) _ _ _ _ ltac:(constructor) valid).
      * eexists. split; [exact ty|constructor; split; [exact I|exact relevant]].
    + unfold trans_constant_body. cbn. now rewrite back.
  - intro e. injection e as <-. split; [split|reflexivity].
    + split; [split; [exact tt|]|constructor; exact I].
      eexists. split; [exact ty|constructor; split; [exact I|exact relevant]].
    + reflexivity.
Qed.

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
  apply andb_prop in ok as [checked _].
  apply andb_prop in checked as [_ valid].
  apply orb_prop in valid as [closed|captured].
  - destruct Σ as [[u decls rk] φ].
    destruct (NestedReadback.validate_sound _ _ (sound _) [] _ ltac:(constructor) closed)
      as [out [same ready]].
    constructor. exists out. split; [exact same|].
    intros i member sel. apply (S.closed_member _ Γ _ _ well local).
    exact (weakening_env_typing_lookup _ _ _ _ (ready i member sel) _ agree).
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
  destruct (nested_kernel_global_declaration_inv_with_flags _ _ _ _ _ _ _ _ _ _ exec) as [shape _].
  destruct raw as [c|b]; [cbn [kernel_decl_view] in shape; destruct (direct_registered_tags retro kn); discriminate|].
  unfold declaration, direct_global_declaration_with_flags in exec.
  destruct (direct_freshb kn decls); [|kernel_none].
  match type of exec with context [if ?c then _ else _] => destruct c end; [|kernel_none].
  apply nested_direct_bind_some_inv in exec as [checked [run ret]].
  apply kernel_ret_inv in ret. injection ret as ->.
  unfold check_inductive_with_flags, check_inductive_with_arities_and_flags in run. cbv zeta in run.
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
      (fun φ => resources cache ds φ agree) (check_inductive_with_flags cf (guard cache) positivity)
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
  destruct head as [c|m]; unfold extend.
  { destruct (direct_registered_tags retro kn) eqn:tags; [|exact fallback].
    destruct (constant (mk_global_env univs cache retro) c) as [a|] eqn:selected; [|exact fallback].
    destruct d as [old|]; [|cbn in back; destruct (trans_minductive_body _ _); discriminate].
    injection back as <-.
    destruct (constant_sound (mk_global_env univs cache retro) (mk_global_env univs ds retro) kn _ _ agree selected) as [[valid erased] own].
    constructor. exists (ConstantDecl a). split; [|exact (lookup_agree_add _ _ _ agree)].
    split; [split; [split|]|].
    - refine {| kn_fresh := typed.(kn_fresh); on_udecl_udecl := _; on_global_decl_d := _ |}.
      + cbn. rewrite own. exact typed.(on_udecl_udecl).
      + cbn. rewrite own. exact valid.
    - cbn. now rewrite erased.
    - apply (retroknowledge_wellformed_cons _ _ _ _ _ ready). intros tag cd hc _. exfalso.
      rewrite direct_primitive_constant_env in hc.
      apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. now rewrite tags in hc.
    - apply surface_inductives_cons; [exact fields|discriminate]. }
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
  destruct (C.select_sound _ Σ kn md m a positivity psound kernel decls agree eq_refl
    well (retroknowledge_wellformed_of_env Σ ready) tr fresh eq_refl
    typed.(on_udecl_udecl) body tests pos selected) as [[[[valid erased] own] surface]].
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

Section WithDecision.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Variable decide : global_env_ext -> context -> mfixpoint -> bool.
Hypothesis sound : forall Σ Γ mf, decide Σ Γ mf = true -> fix_guard Σ Γ mf.

Definition run_with (raw : E.global_env) : partial (option E.global_env) :=
  let u := raw.(E.universes) in
  let r := raw.(E.retroknowledge) in
  if on_global_univs_dec u then
    direct_bind (declarations decide template_uniform_positivity_check
      u r raw.(E.declarations))
      (fun state => p_ret (Some (direct_prefix u r state.1)))
  else p_ret None.

Theorem run_with_view raw checked :
  run_with raw ↦ Some checked ->
  checked = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
  unfold run_with. destruct (on_global_univs_dec raw.(E.universes)); intro exec; [|kernel_none].
  apply kernel_direct_bind_inv in exec as [[decls cache] [walk ret]].
  apply kernel_ret_inv in ret. injection ret as <-.
  destruct (declarations_view _ _ _ _ _ _ _ walk) as [-> ok]. split; [reflexivity|exact ok].
Qed.

Theorem run_with_sound (kernel : direct_kernel_assumptions) raw checked :
  run_with raw ↦ Some checked ->
  ∥ ∑ Σ, wf Σ * Box (trans_global_env Σ = Some checked) *
    Box (retroknowledge_wellformed_env Σ) ∥.
Proof.
  unfold run_with. destruct (on_global_univs_dec raw.(E.universes)) as [u|bad];
    intro exec; [|kernel_none].
  apply nested_direct_bind_some_inv in exec as [[decls cache] [walk ret]].
  apply kernel_ret_inv in ret. injection ret as <-.
  destruct (declarations_sound
    (pc := uniform_comparison_positivity_criterion (convSpec0 typing))
    (pst := uniform_comparison_positivity_stable)
    decide template_uniform_positivity_check _ _
    (sound) template_uniform_positivity_sound
    (uniform_kernel_assumptions kernel) u _ _ _ walk)
    as [[ds [[[[valid tr] ready] _] _]]].
  constructor. exists (mk_global_env raw.(E.universes) ds raw.(E.retroknowledge)).
  split; [split|exact (box ready)].
  - apply wf_uniform_production. exact (box u,valid).
  - constructor. unfold trans_global_env. cbn [PE.declarations]. now rewrite tr.
Qed.

(** Run 341: the witness contains the readback's own declarations verbatim.
    On blocks the readback cache holds, the witness is the reconstructed
    candidate; elsewhere it is an existential preimage. *)
Definition fields_canonical (cache : global_declarations) (Σ : global_env) : Prop :=
  forall kn d, lookup_global cache kn = Some d -> lookup_env Σ kn = Some d.

Definition readback_cache (checked : E.global_env) : global_declarations :=
  replay decide checked.(E.universes) checked.(E.retroknowledge) checked.(E.declarations).

Theorem run_with_sound_canonical (kernel : direct_kernel_assumptions) raw checked :
  run_with raw ↦ Some checked ->
  ∥ ∑ Σ, wf Σ * Box (trans_global_env Σ = Some checked) *
    Box (retroknowledge_wellformed_env Σ) * Box (fields_canonical (readback_cache checked) Σ) ∥.
Proof.
  unfold run_with. destruct (on_global_univs_dec raw.(E.universes)) as [u|bad];
    intro exec; [|kernel_none].
  apply nested_direct_bind_some_inv in exec as [[decls cache] [walk ret]].
  apply kernel_ret_inv in ret. injection ret as <-.
  pose proof (declarations_cache _ _ _ _ _ _ _ walk) as cached.
  destruct (declarations_sound
    (pc := uniform_comparison_positivity_criterion (convSpec0 typing))
    (pst := uniform_comparison_positivity_stable)
    decide template_uniform_positivity_check _ _
    (sound) template_uniform_positivity_sound
    (uniform_kernel_assumptions kernel) u _ _ _ walk)
    as [[ds [[[[valid tr] ready] _] agree]]].
  constructor. exists (mk_global_env raw.(E.universes) ds raw.(E.retroknowledge)).
  split; [split; [split|exact (box ready)]|].
  - apply wf_uniform_production. exact (box u,valid).
  - constructor. unfold trans_global_env. cbn [PE.declarations]. now rewrite tr.
  - constructor. unfold readback_cache, direct_prefix. cbn. rewrite <- cached.
    unfold agrees, lookup_agree, positivity_lookup_agree in agree.
    destruct agree as [_ look _ _]. intros kn d h. exact (look kn d h).
Qed.

End WithDecision.

Section Nested.
Context {cf : checker_flags} (evidence : global_env -> mfixpoint -> Prop).
Local Instance policy : GuardChecker := NestedCertificate.policy evidence.
Local Instance laws : GuardCheckerCorrect := NestedCertificate.C.correct evidence cf.

Definition run := run_with S.decision.
Definition run_view := run_with_view S.decision.
Definition run_sound := run_with_sound S.decision (S.decision_sound evidence).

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
