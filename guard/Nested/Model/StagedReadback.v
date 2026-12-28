(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard
  PCUICLiftSubst PCUICFixObligation PCUICReflect PCUICUnivSubst PCUICCases
  PCUICSize PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateDirectCheckEliminations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SetModel Require Import CandidateTyping NestedCertificate NestedReadback.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

From MetaRocq.Common Require Import Kernames.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv PCUICWeakeningEnvTyp
  PCUICGuardSpecification PCUICPositivityDefault PCUICGlobalEnv.
From MetaRocq.SafeChecker Require Import TemplateRecursiveWellformed.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateDirectInductiveCorrectness PCUICNestedPositivityNormalization.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateLeanGuard.

From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICClosedTyp.

From MetaRocq.SafeChecker Require Import TemplateConversion TemplateNatStagedContext TemplateDirectCheck
  TemplateDirectDeclarationCheck TemplateDirectUniverseLevels TemplateDirectEnvCheck.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICWfUniverses PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From Partial Require Import Util Partial.

Module StagedReadback.
Module E := Ast.Env.
Module N := NestedReadback.

(** The erased interface hides binder sorts and universe lifts. For an
    enumeration the arity and constructor equations determine the missing
    annotations. Only the declaration named by the major is needed. *)
Definition nullary (c : E.constructor_body) :=
  match c.(E.cstr_args), c.(E.cstr_indices) with [],[] => true | _,_ => false end.

Definition simple (b : E.one_inductive_body) :=
  match b.(E.ind_indices), b.(E.ind_projs) with
  | [],[] => forallb nullary b.(E.ind_ctors)
  | _,_ => false end.

Definition constructor_at kn u i (c : E.constructor_body) :=
  {| cstr_name := c.(E.cstr_name); cstr_arity := c.(E.cstr_arity);
     cstr_type := tInd (mkInd kn i) u []; cstr_args := []; cstr_indices := [] |}.

Definition body_at kn u i (b : E.one_inductive_body) :=
  {| ind_name := b.(E.ind_name); ind_indices := []; ind_sort := b.(E.ind_sort);
     ind_type := tSort b.(E.ind_sort); ind_type_sort := Sort.super b.(E.ind_sort);
     ind_kelim := Some b.(E.ind_kelim);
     ind_ctors := map (constructor_at kn u i) b.(E.ind_ctors); ind_projs := [];
     ind_relevance := b.(E.ind_relevance) |}.

Definition recover kn (m : E.mutual_inductive_body) :=
  match m.(E.ind_params) with
  | [] =>
    let u := Instance.of_level_instance (abstract_instance m.(E.ind_universes)) in
    if forallb simple m.(E.ind_bodies)
    then Some {| ind_finite := m.(E.ind_finite); ind_npars := m.(E.ind_npars);
      ind_npars_rec := m.(E.ind_npars_rec); ind_params := [];
      ind_bodies := mapi (body_at kn u) m.(E.ind_bodies); ind_universes := m.(E.ind_universes);
      ind_variance := m.(E.ind_variance) |}
    else None
  | _ => None end.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.

Lemma recover_exact (Σ : global_env) kn md raw out :
  wf Σ -> lookup_env Σ kn = Some (InductiveDecl md) ->
  trans_minductive_body kn md = Some raw -> recover kn raw = Some out ->
  out = md.
Proof.
  intros well found tr.
  destruct (nested_lookup_checking_prefix _ _ _ well found)
    as [prefix [valid [fresh [_ formed]]]].
  change (on_inductive (lift_typing typing) (prefix, md.(ind_universes)) kn md) in formed.
  unfold trans_minductive_body in tr.
  destruct (map_option_out _) as [bodies|] eqn:trans; [|discriminate].
  injection tr as <-. unfold recover.
  cbn [E.ind_params E.ind_bodies E.ind_finite E.ind_npars E.ind_npars_rec E.ind_universes E.ind_variance].
  destruct md.(ind_params) as [|p ps] eqn:params; [|discriminate].
  destruct (forallb simple bodies) eqn:idx; [|discriminate]. intros [= <-].
  assert (same : mapi (body_at kn (abstract_ind_instance md)) bodies = md.(ind_bodies)).
  { pose proof formed.(onInductives) as checks.
    remember #|md.(ind_bodies)| as n in trans. clear Heqn.
    unfold mapi. revert bodies trans idx. remember 0 as i in checks |- *. clear Heqi.
    induction checks as [i|i d rest checked more ih]; intros bodies trans idx;
      cbn [map map_option_out] in trans.
    - now injection trans as <-.
    - unfold trans_one_ind_body in trans.
      destruct d.(ind_kelim) as [kel|] eqn:el; [|discriminate].
      destruct (map_option_out _) as [tail|] eqn:tl; [|discriminate].
      injection trans as <-. apply andb_prop in idx as [fst others].
      cbn [mapi_rec]. f_equal; [|eapply ih; eauto].
      unfold simple in fst. cbn [E.ind_indices E.ind_projs E.ind_ctors] in fst.
      destruct d.(ind_indices) eqn:indices; [|discriminate].
      destruct d.(ind_projs) eqn:proj; [|discriminate].
      assert (ctors : map (constructor_at kn (abstract_ind_instance md) i)
        (map (trans_constructor_body kn n 0 (abstract_ind_instance md)) d.(ind_ctors)) = d.(ind_ctors)).
      { pose proof checked.(onConstructors) as all.
        unfold on_constructors in all. revert fst.
        induction all as [|c cs us uss ok all ihc]; [reflexivity|].
        intros [good tailok]%andb_prop. cbn [map]. f_equal; [|now apply ihc].
        unfold nullary, trans_constructor_body in good. cbn [E.cstr_args E.cstr_indices] in good.
        destruct c.(cstr_args) eqn:args; [|discriminate good].
        destruct c.(cstr_indices) eqn:ix; [|discriminate].
        unfold constructor_at. cbn [E.cstr_name E.cstr_arity].
        pose proof ok.(cstr_eq) as eq. unfold cstr_concl in eq.
        rewrite params, args, ix in eq. destruct c; cbn in args, ix, eq. subst. reflexivity. }
      unfold body_at. cbn [E.ind_name E.ind_sort E.ind_kelim E.ind_ctors E.ind_relevance].
      pose proof checked.(ind_arity_eq) as ty. pose proof checked.(ind_type_sort_eq) as sorteq.
      rewrite params, indices in ty, sorteq.
      destruct d; cbn in indices,proj,ty,sorteq,el. subst. f_equal; exact ctors. }
  destruct md; cbn in params. subst. f_equal; exact same.
Qed.
End Sound.

Definition single u decl retro kn md : global_env_ext :=
  (add_global_decl {| universes := u; declarations := []; retroknowledge := retro |}
    (kn, InductiveDecl md), decl).

Section Kernel.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}.
Variable decide : global_env_ext -> context -> mfixpoint -> bool.
Hypothesis sound : forall Σ Γ mf, decide Σ Γ mf = true -> fix_guard Σ Γ mf.

Definition validate_at u decl retro ds raw kn :=
  match staged_completed_lookup ds kn with
  | Some (E.InductiveDecl md) =>
    match recover kn md with
    | Some a =>
      let Σ := single u decl retro kn a in
      N.validate Σ (decide Σ) [] raw
    | None => false end
  | _ => false end.

Local Lemma transfer_member (Σ : global_env_ext) kn md t T :
  lookup_env Σ.1 kn = Some (InductiveDecl md) ->
  single Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) kn md ⨾ [] ⊢ t : T ->
  Σ ⨾ [] ⊢ t : T.
Proof.
  intros found typed.
  destruct Σ as [env φ].
  refine (weakening_env_typing_lookup _ _ _ _ typed env _).
  split; cbn.
  - apply incl_cs_refl.
  - intros c decl. destruct (eqb_spec c kn) as [->|]; [now intros [= <-]|discriminate].
  - intros x [<-|bad]; [now apply lookup_global_Some_if_In|contradiction].
  - apply Retroknowledge.extends_refl.
Qed.

Local Lemma closed_member (Σ : global_env_ext) Γ t T :
  wf Σ -> wf_local Σ Γ -> Σ ⨾ [] ⊢ t : T -> Σ ⨾ Γ ⊢ t : T.
Proof.
  intros well local typed.
  assert (wf_local Σ ([] ,,, Γ)) as ctx by (now rewrite app_context_nil_l).
  pose proof (weakening Σ [] Γ _ _ well ctx typed) as lifted.
  rewrite app_context_nil_l, (lift_closed _ _ _ (subject_closed (wfΣ := well) typed)),
    (lift_closed _ _ _ (type_closed (wfΣ := well) typed)) in lifted. exact lifted.
Qed.

Lemma validate_at_sound (Σ : global_env_ext) ds raw kn :
  wf Σ -> staged_declarations_translation Σ.1.(declarations) ds ->
  validate_at Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds raw kn = true ->
  ∥ ∑ chosen : mfixpoint, ProofProduct
    (map template_erased_definition chosen = raw)
    (forall n d, nth_error chosen n = Some d -> Σ ⨾ [] ⊢ tFix chosen n : d.(dtype)) ∥.
Proof.
  intros well tr. unfold validate_at.
  destruct (staged_completed_lookup ds kn) as [[|m]|] eqn:lookup; try discriminate.
  destruct (recover kn m) as [a|] eqn:recovered; [|discriminate].
  destruct (staged_completed_lookup_translation _ _ _ _ tr lookup) as [[|md] [found translated]];
    [discriminate|].
  cbn [trans_global_decl] in translated.
  destruct (trans_minductive_body kn md) as [r|] eqn:erased; [|discriminate].
  injection translated as ->.
  rewrite (recover_exact Σ.1 kn md _ _ well found erased recovered).
  intro ok. set (small := single _ _ _ _ _) in ok.
  destruct (N.validate_sound small _ (sound small) [] raw ltac:(constructor) ok)
    as [out [same ready]].
  constructor. exists out. split; [exact same|]. intros i d sel.
  exact (transfer_member Σ kn md _ _ found (ready i d sel)).
Qed.

Definition template : TemplateGuardChecker :=
  {| template_guard := fun u decl retro ds co ctx raw =>
       match co,raw with
       | false,d :: _ =>
         @template_guard lean_template_guard u decl retro ds false ctx raw &&
         match direct_check_one_fix d with
         | Some kn => validate_at u decl retro ds raw kn
         | None => false end
       | _,_ => false end |}.

Theorem blocks : @direct_kernel_blocks cf gc pc template.
Proof.
  intros Σ ds well tr Γ co raw initial erased local sigs defs ok.
  destruct co, raw as [|d rest]; try discriminate.
  apply andb_prop in ok as [guard _]. apply andb_prop in guard as [_ valid].
  destruct (direct_check_one_fix d) as [kn|] eqn:key; [|discriminate].
  destruct (validate_at_sound Σ ds _ kn well tr valid) as [[out [same ready]]].
  constructor. exists out. split; [now rewrite erased|].
  intros i member sel. pose proof (ready i member sel) as typed.
  exact (closed_member Σ Γ _ _ well local typed).
Qed.

(** The checker retains the annotated declarations for readback. The
    original decision still runs on the staged input. [prefix_sound]
    checks the generated block in the same environment as its uses. *)
Definition with_prefix (prefix : global_declarations) : TemplateGuardChecker :=
  {| template_guard := fun u decl retro ds co ctx raw =>
       match co with
       | true => false
       | false =>
         let Σ := (mk_global_env u prefix retro, decl) in
         @template_guard lean_template_guard u decl retro ds false ctx raw &&
         N.validate Σ (decide Σ) [] raw
       end |}.

Theorem prefix_sound_agree (Σ : global_env_ext) prefix ds Γ raw :
  lookup_agree (mk_global_env Σ.1.(universes) prefix Σ.1.(retroknowledge)) Σ.1 ->
  wf Σ -> wf_local Σ Γ ->
  @template_recursive_guard (with_prefix prefix)
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false (trans_local Γ) raw = true ->
  ∥ ∑ out : mfixpoint, ProofProduct
    (map template_erased_definition out = raw)
    (forall n d, nth_error out n = Some d -> Σ ⨾ Γ ⊢ tFix out n : d.(dtype)) ∥.
Proof.
  intros agree well local ok.
  apply andb_prop in ok as [guard _]. apply andb_prop in guard as [_ valid].
  destruct Σ as [[u decls retro] φ].
  destruct (N.validate_sound _ _ (sound _) [] _ ltac:(constructor) valid)
    as [out [same ready]].
  constructor. exists out. split; [exact same|].
  intros i member sel. apply (closed_member _ Γ _ _ well local).
  exact (weakening_env_typing_lookup _ _ _ _ (ready i member sel) _ agree).
Qed.

Theorem prefix_spec_agree (Σ : global_env_ext) prefix ds :
  lookup_agree (mk_global_env Σ.1.(universes) prefix Σ.1.(retroknowledge)) Σ.1 ->
  wf Σ ->
  direct_recursive_guard_spec (Σ := Σ)
    (@template_recursive_guard (with_prefix prefix)
      Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intros agree well. apply direct_recursive_guard_blocks.
  intros Γ co raw initial erased local _ _ ok.
  destruct co; [discriminate|]. unfold direct_recursive_representative.
  rewrite erased. exact (prefix_sound_agree Σ prefix ds Γ raw agree well local ok).
Qed.

Theorem prefix_sound (Σ : global_env_ext) ds Γ raw :
  wf Σ -> wf_local Σ Γ ->
  @template_recursive_guard (with_prefix Σ.1.(declarations))
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false (trans_local Γ) raw = true ->
  ∥ ∑ out : mfixpoint, ProofProduct
    (map template_erased_definition out = raw)
    (forall n d, nth_error out n = Some d -> Σ ⨾ Γ ⊢ tFix out n : d.(dtype)) ∥.
Proof.
  intro well. apply prefix_sound_agree; [|exact well].
  split; cbn; [apply incl_cs_refl|auto|auto|apply Retroknowledge.extends_refl].
Qed.

Theorem prefix_spec (Σ : global_env_ext) ds :
  wf Σ ->
  direct_recursive_guard_spec (Σ := Σ)
    (@template_recursive_guard (with_prefix Σ.1.(declarations))
      Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intro well. apply direct_recursive_guard_blocks.
  intros Γ co raw initial erased local _ _ ok.
  destruct co; [discriminate|]. unfold direct_recursive_representative.
  rewrite erased. exact (prefix_sound Σ ds Γ raw well local ok).
Qed.

Theorem prefix_blocks (Σ : global_env_ext) ds :
  wf Σ ->
  forall Γ co raw, direct_recursive_witness_at (Σ:=Σ)
    (@template_recursive_guard (with_prefix Σ.1.(declarations))
      Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds) Γ co raw.
Proof.
  intro well. apply direct_recursive_guard_blocks.
  exact (prefix_spec Σ ds well).
Qed.
End Kernel.

Section Environment.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Variable decide : global_env_ext -> context -> mfixpoint -> bool.
Hypothesis sound : forall Σ Γ mf, decide Σ Γ mf = true -> fix_guard Σ Γ mf.

Theorem environment_with_flags :
  direct_kernel_assumptions ->
  @direct_kernel_environment_certificate_with_flags gc (template decide) cf.
Proof.
  intros kernel.
  exact (certify_direct_blocks_with_flags _ (blocks decide sound) kernel).
Qed.

Theorem environment sprop :
  sprop = use_sprop -> use_cumulativity = true -> direct_kernel_assumptions ->
  @direct_kernel_environment_certificate gc (template decide) sprop.
Proof.
  intros flags cumulative kernel.
  exact (certify_direct_blocks sprop (blocks decide sound) flags cumulative kernel).
Qed.
End Environment.

(** Instantiate the two checker interfaces with the same stable policy.
    Registered callbacks are optional. The executable uses only routes
    that can be decided without a registration proof. *)
Section Nested.
Context {cf : checker_flags} (evidence : global_env -> mfixpoint -> Prop).
Local Instance policy : GuardChecker := NestedCertificate.policy evidence.
Local Instance laws : GuardCheckerCorrect := NestedCertificate.C.correct evidence cf.

Definition decision (Σ : global_env_ext) (_ : context) := NestedCertificate.Base.accepts Σ.1.
Lemma decision_sound Σ Γ mf : decision Σ Γ mf = true -> fix_guard Σ Γ mf.
Proof. intro ok. left. exact ok. Qed.

Definition annotated := with_prefix decision.
Theorem annotated_blocks (Σ : global_env_ext) ds :
  wf Σ ->
  forall Γ co raw, direct_recursive_witness_at (Σ:=Σ)
    (@template_recursive_guard (annotated Σ.1.(declarations))
      Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds) Γ co raw.
Proof. exact (prefix_blocks decision decision_sound Σ ds). Qed.

Definition nested := template decision.
Theorem nested_blocks : @direct_kernel_blocks cf policy _ nested.
Proof. exact (blocks decision decision_sound). Qed.

Theorem nested_environment_with_flags :
  direct_kernel_assumptions ->
  @direct_kernel_environment_certificate_with_flags policy nested cf.
Proof. exact (environment_with_flags decision decision_sound). Qed.

Theorem nested_environment sprop :
  sprop = use_sprop -> use_cumulativity = true -> direct_kernel_assumptions ->
  @direct_kernel_environment_certificate policy nested sprop.
Proof. exact (environment decision decision_sound sprop). Qed.

End Nested.

Section Constant.
Context {cf : checker_flags} (evidence : global_env -> mfixpoint -> Prop).
Local Instance nested_policy : GuardChecker := NestedCertificate.policy evidence.
Local Instance nested_laws : GuardCheckerCorrect := NestedCertificate.C.correct evidence cf.

Definition prefix_guard (Σ : global_env_ext) decls :=
  @template_recursive_guard (annotated evidence Σ.1.(declarations))
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls).

Definition check_constant (Σ : global_env_ext) decls :=
  direct_arithmetic_constant_check decls (template_universes Σ)
    (direct_sortb use_sprop (global_ext_levels Σ))
    (direct_instanceb (global_ext_levels Σ) Σ) (prefix_guard Σ decls)
    Σ.1.(retroknowledge).

Theorem check_constant_sound (kernel : direct_kernel_assumptions)
    (Σ : global_env_ext) decls (well : wf Σ)
    (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    {retro : RetroknowledgeWellformed Σ}
    (surface : quot_eq_surface Σ.1 Σ.1.(retroknowledge).(Retroknowledge.retro_eq)) kn raw :
  exists result, check_constant Σ decls kn raw ↦ result /\
    match result with
    | None => True
    | Some c => ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d *
        (trans_constant_body d = c) ∥ /\
        c = direct_constant_view decls (direct_instanceb (global_ext_levels Σ) Σ) raw
    end.
Proof.
  destruct (kernel_injectivity kernel Σ well) as [inj].
  destruct (kernel_normalization kernel Σ well) as [norm].
  destruct (kernel_comparison kernel Σ well) as [cmp].
  refine (direct_arithmetic_constant_check_correct well inj
    (comparison_neutral_injectivity cmp) norm cmp decls translated
    _ _ (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
    (prefix_guard Σ decls) _ surface kn raw).
  apply direct_recursive_guard_blocks. apply annotated_blocks. exact well.
Qed.
End Constant.

End StagedReadback.
