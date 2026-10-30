(* Distributed under the terms of the MIT license. *)
(** * The type and sort readers' level facts, for arbitrary operations

    [TemplateConversionSimulations.TemplateConversionSimulation.template_reader_origin_step] and
    [template_sort_origin_step] with the operations at the smaller budget
    abstracted: the reader at budget [S n] is
    [template_infer_step declarations head sort_of infer], the sort reader
    [template_sort_step head infer], for ANY [head], [infer], [sort_of]
    satisfying the level clauses ([TemplateConversionLevelSpec]).

    Two differences with the old proofs:
    - the old readers of saturated inductive and constructor nodes compute
      the exact result of reading the declared telescope, which relies on
      [template_whnf]'s own equations on products and lets
      ([TemplateConversionSimulations.TemplateConversionTelescope.template_source_telescope_result]).  An
      arbitrary [head] gives only an origin, so the telescope is read here by
      origin reasoning: each exposed product is the erasure of a product
      convertible to the declared one, whose codomain is then convertible to
      the declared codomain by product injectivity ([Property1]) and
      substitution ([template_apply_type_telescope_origin]);
    - reading the spine of an inductive or constructor node reads its BARE
      head at the smaller budget, which is not the erasure of a typed term.
      The one extra hypothesis, [level_bare_readers], says that the smaller
      reader reads bare inductive and constructor heads as the block does (or
      fails).  Every block at every budget satisfies it
      ([engine_infer_bare_readers] for the engine-driven block). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICSubstitution PCUICSubslet
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICClosedTyp PCUICAnnotatedProjection PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations TemplateMetadataCompleteness.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateMetadataCompletenessFuel TemplateConversionLevel
  TemplateConversionLevelSpec TemplateConversionEngine.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateMetadataCompletenessFuel TemplateConversionFoundations.TemplateConversionVariables
  TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation TemplateConversionLevel
  TemplateConversionLevelSpec TemplateConversionEngine.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The smaller reader reads bare inductive and constructor heads as the
    block's reader step does, or fails. *)
Definition level_bare_readers (declarations : Ast.Env.global_declarations)
 (infer : Ast.Env.context -> Ast.term -> option Ast.term) : Prop :=
 forall Γ t raw, match t with Ast.tInd _ _ | Ast.tConstruct _ _ _ => True | _ => False end ->
 infer Γ t = Some raw ->
 template_infer_step declarations (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) Γ t = Some raw.

Lemma template_infer_bare_readers declarations universes fuel :
 level_bare_readers declarations (template_infer declarations universes fuel).
Proof.
 intros Γ t raw bare read. destruct fuel as [|n]; [discriminate read|].
 destruct t; try contradiction; exact read.
Qed.

Lemma engine_infer_bare_readers reduce declarations universes fuel :
 level_bare_readers declarations (engine_infer reduce declarations universes fuel).
Proof.
 intros Γ t raw bare read. destruct fuel as [|n]; [discriminate read|].
 destruct t; try contradiction; exact read.
Qed.

(** ** The sort reader *)
Theorem template_sort_level_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 head infer : level_heads Σ head -> level_readers Σ infer ->
 level_sorts Σ (template_sort_step head infer).
Proof.
 intros heads readers Γ t A s typed read.
 unfold template_sort_step in read.
 destruct (infer (trans_local Γ) (trans t)) as [rawtype|] eqn:read_type; [|discriminate].
 destruct (head (trans_local Γ) rawtype) as [raw|] eqn:exposed; [|discriminate].
 destruct raw; try discriminate.
 injection read as <-.
 destruct (readers _ _ _ _ typed read_type) as [[C [erased inferred]]].
 rw -erased in exposed.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s' sorted].
 destruct (heads _ _ _ _ sorted exposed) as [[H [erasedH converted]]].
 apply template_trans_sort_inv in erasedH. subst H.
 sq. eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

(** ** Reading a declared telescope, by origins *)
Section TelescopeOrigin.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Hypothesis heads : level_heads Σ head.

Lemma template_apply_type_telescope_origin tel : forall s T σ args τ D Γ raw,
  ctx_inst (typing Σ) Γ args (subst_telescope σ 0 tel) ->
  make_context_subst tel args σ = Some τ ->
  typing Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))
    (tSort (it_sort_of_prod (List.rev tel) s)) ->
  cumulSpec0 typing Σ Γ Conv (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) D
    (tSort (it_sort_of_prod (List.rev tel) s)) ->
  template_apply_type head (trans_local Γ) (trans D) (map trans args) = Some raw ->
  ∥ ∑ C, (trans C = raw) * cumulSpec0 typing Σ Γ Conv C (subst0 τ T) (tSort s) ∥.
Proof.
  induction tel as [|[na [body|] A sd] tel ih];
    intros s T σ args τ D Γ raw instances complete sorted converted read;
    destruct args as [|a args].
  all: try solve [
    cbn [map template_apply_type] in read; injection read as <-;
    rw (template_telescope_empty_sort _ _ _ _ complete) in sorted converted;
    pose proof (to_result := template_telescope_empty_conversion wfΣ _ _ _ _ _ _ complete sorted);
    sq; exists D; split; [reflexivity|];
    eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) sorted)|apply cumul_Sym; exact converted|exact to_result]].
  all: try discriminate complete.
  - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
    rw template_telescope_product_cons in sorted converted. cbn [mkProd_or_LetIn subst decl_body decl_type decl_name decl_sort] in sorted; cbn [mkProd_or_LetIn subst decl_body decl_type decl_name decl_sort] in converted.
    pose proof (step := ComputationalSoundness.let_step_comparison_sound wfΣ sorted).
    destruct (annotated_let_body sorted) as [judge body_sorted].
    pose proof (residual := substitution_let body_sorted).
    rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0) in residual step.
    rw -(subst_app_telescope [subst0 σ body] σ 0 tel) in instances.
    cbn [List.rev] in step. cbn [List.rev] in converted. rw it_sort_of_prod_app in step. rw it_sort_of_prod_app in converted.
    cbn [it_sort_of_prod decl_body decl_type decl_name decl_sort] in step. cbn [it_sort_of_prod decl_body decl_type decl_name decl_sort] in converted.
    assert (converted' : cumulSpec0 typing Σ Γ Conv
      (subst0 (subst0 σ body :: σ) (it_mkProd_or_LetIn (List.rev tel) s T)) D
      (tSort (it_sort_of_prod (List.rev tel) s))).
    { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) sorted)|apply cumul_Sym; exact step|exact converted]. }
    exact (ih s T (subst0 σ body :: σ) (a :: args) τ D Γ raw instances complete residual converted' read).
  - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
    rw template_telescope_product_cons in sorted converted. cbn [mkProd_or_LetIn subst decl_body decl_type decl_name decl_sort] in sorted; cbn [mkProd_or_LetIn subst decl_body decl_type decl_name decl_sort] in converted.
    cbn [map template_apply_type] in read.
    pose proof (Dtyped := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
    destruct (head (trans_local Γ) (trans D)) as [exposed|] eqn:found; [|discriminate].
    destruct exposed; try discriminate.
    destruct (heads _ _ _ _ Dtyped found) as [[P [erasedP DP]]].
    destruct (template_trans_product_inv _ _ _ _ erasedP) as [sa [sb [A0 [B0 [[shape dom] codom]]]]].
    subst P.
    pose proof (Ptyped := (cumul_typing wfΣ _ Conv _ _ _ DP).2).
    assert (targetP : cumulSpec0 typing Σ Γ Conv
      (tProd na sd (it_sort_of_prod (List.rev tel) s) (subst σ 0 A) (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)))
      (tProd na0 sa sb A0 B0) (tSort (it_sort_of_prod (List.rev (vass na sd A :: tel)) s))).
    { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) sorted)|exact converted|exact DP]. }
    destruct (property1_product_injective hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ sorted Ptyped targetP)
      as [names [sorts [wf_sorts [codom_sorts [wf_codom [domains codomains]]]]]].
    pose proof (wf_ext := typing_wf_local (cumul_typing wfΣ _ Conv _ _ _ codomains).1).
    pose proof (substituted := substitution_cumulSpec0_0 (wfΣ := wfΣ) (subslet_ass_tip (na := na) (sT := sd) t0) wf_ext codomains).
    pose proof (residual := substitution0 (wfΣ := wfΣ) (inversion_Prod_codom sorted) t0).
    rw /subst1 -(subst_app_simpl [a] σ 0) in residual substituted.
    rw -(subst_app_telescope [a] σ 0 tel) in instances.
    rw -codom -(trans_subst B0 [a] 0) in read.
    exact (ih s T (a :: σ) args τ (subst0 [a] B0) Γ raw instances complete residual substituted read).
Qed.

Corollary template_apply_type_typed_origin Γ tel s T args
  (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
  (sorted : typing Σ Γ (it_mkProd_or_LetIn tel s T) (tSort (it_sort_of_prod tel s))) raw
  (read : template_apply_type head (trans_local Γ)
    (trans (it_mkProd_or_LetIn tel s T)) (map trans args) = Some raw) :
  ∥ ∑ C, (trans C = raw) *
    cumulSpec0 typing Σ Γ Conv C (subst0 (ctx_inst_sub arguments) T) (tSort s) ∥.
Proof.
  pose proof (made := ctx_inst_sub_spec arguments).
  apply (template_apply_type_telescope_origin (List.rev tel) s T [] args _ (it_mkProd_or_LetIn tel s T) Γ raw).
  - now rw subst_telescope_empty.
  - exact made.
  - now rw rev_involutive subst_empty.
  - rw rev_involutive subst_empty. now apply cumul_Refl.
  - exact read.
Qed.
End TelescopeOrigin.

(** ** The type reader *)
Section ReaderLevel.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Variables (head infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort).
Hypothesis heads : level_heads Σ head.
Hypothesis readers : level_readers Σ infer.
Hypothesis sorts : level_sorts Σ sort_of.
Hypothesis bare : level_bare_readers declarations infer.
Local Abbreviation reader := (template_infer_step declarations head sort_of infer).

Lemma template_exposed_reader_origin_level {Γ t A rawtype raw}
 (typed : typing Σ Γ t A)
 (read : infer (trans_local Γ) (trans t) = Some rawtype)
 (exposed : head (trans_local Γ) rawtype = Some raw) :
 ∥ template_reader_origin Σ Γ t raw ∥.
Proof.
 destruct (readers _ _ _ _ typed read) as [[C [erased inferred]]].
 rw -erased in exposed.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s sorted].
 destruct (heads _ _ _ _ sorted exposed) as [[H [erasedH converted]]].
 sq. exists H. split; [exact erasedH|].
 eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

Lemma template_application_reader_origin_level {Γ na sa sb A B f a T raw}
 (typed : typing Σ Γ (tApp na sa sb A B f a) T)
 (read : reader (trans_local Γ) (trans (tApp na sa sb A B f a)) = Some raw) :
 ∥ template_reader_origin Σ Γ (tApp na sa sb A B f a) raw ∥.
Proof.
 remember (tApp na sa sb A B f a) as t eqn:source.
 destruct (decompose_app t) as [h args] eqn:decomposed.
 pose proof (rebuilt := decompose_app_inv decomposed).
 assert (nonempty : args <> []).
 { intro empty. subst args. cbn [mkApps] in rebuilt.
   pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
   rw -rebuilt source in not_app. discriminate. }
 pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
 rw rebuilt in typed |- *.
 pose proof (no_prefix := template_application_spine_no_prefix wfΣ hInj nonempty typed).
 rw rebuilt (template_trans_application_spine h args not_app no_prefix nonempty) in read.
 change (match infer (trans_local Γ) (trans h) with
   | Some X => template_apply_type head (trans_local Γ) X (map (fun a => trans a.(aa_arg)) args)
   | None => None end = Some raw) in read.
 destruct (infer (trans_local Γ) (trans h)) as [rawtype|] eqn:read_head; [|discriminate].
 destruct (template_mkApps_components_typed typed) as [[C head_typed] _].
 destruct (readers _ _ _ _ head_typed read_head) as [[D [erased inferred]]].
 rw -erased in read.
 exact (template_apply_type_origin wfΣ hInj head heads args Γ h T D raw typed inferred read).
Qed.

Lemma template_projection_reader_origin_level {Γ p u pars s c T raw}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (read : reader (trans_local Γ) (trans (tProj p u pars s c)) = Some raw) :
 ∥ template_reader_origin Σ Γ (tProj p u pars s c) raw ∥.
Proof.
 destruct (inversion_tProj typed) as [md [id [cd [pd [declared [consistent [old rest]]]]]]].
 pose proof (read_original := read).
 change (match infer (trans_local Γ) (trans c) with
   | Some C => match head (trans_local Γ) C with
     | Some C' => let '(h,args) := AstUtils.decompose_app C' in
       match h with Ast.tInd ind inst =>
         if eqb ind p.(proj_ind) then
           match template_inductive declarations ind with
           | Some (md,id) => match nth_error id.(Ast.Env.ind_projs) p.(proj_arg) with
             | Some pd => Some (template_projection_type inst pd (trans c) (firstn p.(proj_npars) args))
             | None => None end
           | None => None end
         else None
       | _ => None end
     | None => None end
   | None => None end = Some raw) in read.
 destruct (infer (trans_local Γ) (trans c)) as [rawtype|] eqn:read_c; [|discriminate].
 destruct (head (trans_local Γ) rawtype) as [rawhead|] eqn:exposed; [|discriminate].
 destruct (AstUtils.decompose_app rawhead) as [h args] eqn:decomposed.
 destruct h; try discriminate.
 destruct (eqb ind p.(proj_ind)) eqn:family; [|discriminate].
 apply ReflectEq.eqb_eq in family. subst ind.
 destruct (template_exposed_reader_origin_level old read_c exposed) as [[C [erased inferred]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sc sorted].
 assert (source_head : AstUtils.decompose_app (trans C) = (Ast.tInd p.(proj_ind) u0, args)).
 { now rw erased. }
 destruct (template_trans_inductive_inv wfΣ hInj sorted source_head) as [values [shape values_erased]].
 subst C args.
 destruct (template_projection_retyping wfΣ hInj typed declared inferred) as [count result].
 destruct (StagedAgree.agree_constructor_inductive wfΣ translated (proj1 declared))
   as [rawmd [rawid [[block body] lookup]]].
 rw lookup (template_translated_projections _ _ _ _ _ _ body) in read.
 rw nth_error_map (proj1 (proj2 declared)) /= in read.
 rw firstn_map -(proj2 (proj2 declared)) -count firstn_all in read.
 injection read as <-.
 sq. eexists. split; [|exact result].
 unfold template_projection_type. cbn [trans_projection_body].
 rw -trans_subst_instance trans_subst /= map_rev. reflexivity.
Qed.

Lemma template_inductive_reader_origin_level {Γ ind inst args A raw}
 (typed : typing Σ Γ (tInd ind inst args) A)
 (read : reader (trans_local Γ) (trans (tInd ind inst args)) = Some raw) :
 ∥ template_reader_origin Σ Γ (tInd ind inst args) raw ∥.
Proof.
 destruct args as [|a args].
 { exact (sq (template_inductive_reader_sound wfΣ translated template_exact_universes 0 typed read)). }
 destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
 change (match infer (trans_local Γ) (Ast.tInd ind inst) with
   | Some X => template_apply_type head (trans_local Γ) X (map trans (a :: args))
   | None => None end = Some raw) in read.
 destruct (infer (trans_local Γ) (Ast.tInd ind inst)) as [rawA|] eqn:bareA; [|discriminate].
 pose proof (computed := bare (trans_local Γ) (Ast.tInd ind inst) rawA I bareA).
 pose proof (expected := template_infer_bare_inductive wfΣ translated template_exact_universes 0 Γ ind inst md id declared
   (template_infer_step_ind_found (declarations := declarations) (fun _ _ => None) (fun _ _ => None) (fun _ _ => None)
     (trans_local Γ) ind inst ltac:(intros none; rw none in computed; discriminate))).
 change (template_infer_step declarations (fun _ _ => None) (fun _ _ => None) (fun _ _ => None)
   (trans_local Γ) (Ast.tInd ind inst) = Some (trans (subst_instance inst id.(ind_type)))) in expected.
 rw expected in computed. injection computed as <-.
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared consistent)
   as [telescope_wf sort_wf].
 pose proof (body_sorted := type_Sort Σ (Γ ,,, ind_telescope md id inst)
   (subst_instance inst id.(ind_sort)) telescope_wf sort_wf).
 pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
 rw (template_inductive_arity wfΣ declared) in read.
 destruct (template_apply_type_typed_origin wfΣ hInj head heads Γ _ _ _ (a :: args) instances arity_sorted raw read)
   as [[C [erased types]]].
 change (cumulSpec0 typing Σ Γ Conv C (tSort (subst_instance inst id.(ind_sort)))
   (tSort (Sort.super (subst_instance inst id.(ind_sort))))) in types.
 assert (original : typing Σ Γ (tInd ind inst (a :: args)) (tSort (subst_instance inst id.(ind_sort)))).
 { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
 sq. exists C. split; [exact erased|].
 eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|].
 now apply cumul_Sym.
Qed.

Lemma template_constructor_reader_origin_level {Γ ind k inst args A raw}
 (typed : typing Σ Γ (tConstruct ind k inst args) A)
 (read : reader (trans_local Γ) (trans (tConstruct ind k inst args)) = Some raw) :
 ∥ template_reader_origin Σ Γ (tConstruct ind k inst args) raw ∥.
Proof.
 destruct args as [|a args].
 { exact (sq (template_constructor_reader_sound wfΣ translated template_exact_universes 0 typed read)). }
 destruct (inversion_tConstruct typed) as [md [id [cd [context [declared [consistent instances]]]]]].
 change (match infer (trans_local Γ) (Ast.tConstruct ind k inst) with
   | Some X => template_apply_type head (trans_local Γ) X (map trans (a :: args))
   | None => None end = Some raw) in read.
 destruct (infer (trans_local Γ) (Ast.tConstruct ind k inst)) as [rawA|] eqn:bareA; [|discriminate].
 pose proof (computed := bare (trans_local Γ) (Ast.tConstruct ind k inst) rawA I bareA).
 pose proof (expected := template_infer_constructor_type wfΣ translated template_exact_universes 0 Γ
   ind k inst md id cd declared consistent).
 change (template_infer_step declarations (fun _ _ => None) (fun _ _ => None) (fun _ _ => None)
   (trans_local Γ) (Ast.tConstruct ind k inst) = Some (trans (subst_instance inst cd.(cstr_type)))) in expected.
 rw expected in computed. injection computed as <-.
 pose proof (body_sorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared consistent).
 pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
 rw (template_constructor_arity wfΣ declared) in read.
 destruct (template_apply_type_typed_origin wfΣ hInj head heads Γ _ _ _ (a :: args) instances arity_sorted raw read)
   as [[C [erased types]]].
 rw (cstr_concl_subst consistent (ctx_inst_context_subst instances)) in types.
 assert (original : typing Σ Γ (tConstruct ind k inst (a :: args)) (cstr_node_type ind md cd inst (a :: args))).
 { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
 sq. exists C. split; [exact erased|].
 eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|].
 now apply cumul_Sym.
Qed.

Theorem template_reader_origin_level {Γ t T raw}
 (typed : typing Σ Γ t T)
 (read : reader (trans_local Γ) (trans t) = Some raw) :
 ∥ template_reader_origin Σ Γ t raw ∥.
Proof.
 pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|s|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|ds k|ds k|prim];
   try contradiction.
 - destruct (template_typed_rel_lookup typed) as [d selected].
   destruct (template_rel_reader_sound wfΣ declarations template_exact_universes 0 typed selected) as [computed result].
   change (reader (trans_local Γ) (trans (tRel i)) = Some (trans (lift (S i) 0 d.(decl_type)))) in computed.
   rw computed in read. injection read as <-. sq. eexists. split; [|exact result]. reflexivity.
 - destruct (template_sort_reader_sound wfΣ declarations template_exact_universes 0 typed) as [computed result].
   change (reader (trans_local Γ) (trans (tSort s)) = Some (trans (tSort (Sort.super s)))) in computed.
   rw computed in read. injection read as <-. sq. eexists. split; [|exact result]. reflexivity.
 - destruct (inversion_tProd typed) as [judge codomain].
   destruct judge as [_ [sx [domain [cached relevance]]]]. cbn in cached. subst sx.
   change (match sort_of (trans_local Γ) (trans A) with
     | Some readA => match sort_of (trans_local (Γ ,, vass na sa A)) (trans B) with
       | Some readB => Some (Ast.tSort (Sort.sort_of_product readA readB)) | None => None end
     | None => None end = Some raw) in read.
   destruct (sort_of (trans_local Γ) (trans A)) as [readA|] eqn:read_domain; [|discriminate].
   destruct (sort_of (trans_local (Γ ,, vass na sa A)) (trans B)) as [readB|] eqn:read_codom;
     [|discriminate].
   injection read as <-.
   destruct (sorts _ _ _ _ domain read_domain) as [domain_read].
   destruct (sorts _ _ _ _ codomain read_codom) as [codom_read].
   sq. exists (tSort (Sort.sort_of_product readA readB)). split; [reflexivity|].
   exact (template_product_retyping wfΣ hInj hNorm domain relevance codomain domain_read codom_read).
 - destruct (inversion_tLambda typed) as [judge [cached body]].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   change (option_map (Ast.tProd na (trans A))
     (infer (trans_local (Γ ,, vass na sa A)) (trans b)) = Some raw) in read.
   destruct (infer (trans_local (Γ ,, vass na sa A)) (trans b)) as [bodytype|] eqn:read_body;
     [|discriminate].
   destruct (readers _ _ _ _ body read_body) as [[C [erased inferred]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sc sorted].
   rw -erased in read. injection read as <-.
   sq. exists (tProd na sa sc A C). split; [reflexivity|].
   exact (template_lambda_retyping wfΣ hInj hNorm domain relevance cached body sorted inferred).
 - destruct (inversion_tLetIn typed) as [sb [judge [cached body]]].
   destruct judge as [value [sx [domain [same relevance]]]]. cbn in same. subst sx.
   change (option_map (Ast.subst0 [trans a])
     (infer (trans_local (Γ ,, vdef na sa a A)) (trans b)) = Some raw) in read.
   destruct (infer (trans_local (Γ ,, vdef na sa a A)) (trans b)) as [bodytype|] eqn:read_body;
     [|discriminate].
   destruct (readers _ _ _ _ body read_body) as [[C [erased inferred]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sc sorted].
   rw -erased in read. cbn [option_map] in read.
   rw -(trans_subst C [a] 0) in read. injection read as <-.
   sq. exists (subst0 [a] C). split; [reflexivity|].
   exact (template_let_retyping wfΣ hInj hNorm domain relevance value cached body sorted inferred).
 - exact (template_application_reader_origin_level typed read).
 - destruct (inversion_tConst typed) as [cb [context [declared consistent]]].
   destruct (template_constant_reader_sound wfΣ translated template_exact_universes 0 typed declared) as [computed result].
   change (reader (trans_local Γ) (trans (tConst kn inst)) = Some (trans (subst_instance inst cb.(cst_type)))) in computed.
   rw computed in read. injection read as <-. sq. eexists. split; [|exact result]. reflexivity.
 - exact (template_inductive_reader_origin_level typed read).
 - exact (template_constructor_reader_origin_level typed read).
 - exact (template_case_reader_origin_step wfΣ translated template_exact_universes 0 typed read).
 - exact (template_projection_reader_origin_level typed read).
 - destruct (template_fix_reader_total wfΣ declarations template_exact_universes typed) as [d [selected complete]].
   destruct (complete 0) as [computed result].
   change (reader (trans_local Γ) (trans (tFix ds k)) = Some (trans d.(dtype))) in computed.
   rw computed in read. injection read as <-.
   sq. eexists. split; [|exact result]. reflexivity.
 - destruct (template_cofix_reader_total wfΣ declarations template_exact_universes typed) as [d [selected complete]].
   destruct (complete 0) as [computed result].
   change (reader (trans_local Γ) (trans (tCoFix ds k)) = Some (trans d.(dtype))) in computed.
   rw computed in read. injection read as <-.
   sq. eexists. split; [|exact result]. reflexivity.
 - (* the legacy reader reads no primitive *) destruct prim as [? []]; discriminate read.
Qed.
End ReaderLevel.

(** The level fact consumed by [TemplateConversionEngineVerdict.reader_level]. *)
Theorem template_reader_level_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
 head infer sort_of :
 level_heads Σ head -> level_readers Σ infer -> level_sorts Σ sort_of ->
 level_bare_readers declarations infer ->
 level_readers Σ (template_infer_step declarations head sort_of infer).
Proof.
 intros heads readers sorts bare Γ t A raw typed read.
 exact (template_reader_origin_level wfΣ hInj hNorm translated head infer sort_of heads readers sorts bare typed read).
Qed.
