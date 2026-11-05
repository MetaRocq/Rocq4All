(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedUniformPositivity *)

(** The per-body positivity check of the public nested kernel: the production
    nested positivity check followed by the declaration-uniformity check of the
    body's constructors, read against the kernel's staged block signature.
    Its soundness link concludes the uniform comparison criterion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary
 PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel
  TemplateDirectKernelCore TemplateConversionBackend TemplateConversionSplitTotality
  TemplateDirectConversionModel TemplateNestedPositivityTypedChecker PartialFixpointGraph
  TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction
  TemplateDirectPositivityReflection TemplateDirectPositivityReduction PCUICNestedPositivitySpec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require PCUICUniformParameters PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICComparisonPositivity PCUICLiftSubst PCUICUniformDeclaration.
From MetaRocq.SafeChecker Require TemplateDeclarationUniformityKernel TemplateNestedPositivityLinks TemplateDeclarationUniformity TemplateNestedPositivitySoundness TemplateStagedEnvironment TemplateStagedTotality TemplateStagedReaders TemplateStagedConversion TemplateNestedPositivityChecker PCUICNestedPositivityNormalization TemplateDirectPositivity PartialFixpoint TemplateNestedPositivityTermination TemplateUniformityPrimitives TemplateStagedReduction.
From MetaRocq.Template Require Ast AstUtils.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import PCUICUniformParameters.
Import TemplateDeclarationUniformity TemplateNestedPositivitySoundness.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectKernelCore TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel TemplateNestedPositivityTypedChecker PartialFixpointGraph TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction TemplateDirectPositivityReflection TemplateDirectPositivityReduction PCUICNestedPositivitySpec.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICUniformParameters PCUICGuardSpecification PCUICTelescopeWf PCUICPositivityDefault PCUICComparisonPositivity PCUICLiftSubst.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateUniformityPrimitives TemplateDeclarationUniformity TemplateStagedEnvironment TemplateStagedConversion TemplateStagedReduction TemplateNestedPositivityReflection TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.SafeChecker Require TemplateConstructorReadback TemplateIndCheck TemplateBlockReadback.
From MetaRocq.PCUIC Require PCUICUniformPositivity.
Import TemplateDeclarationUniformityKernel TemplateNestedPositivityLinks PCUICPrimitiveFree PCUICUniformPositivity.
Import TemplateIndCheck TemplateConstructorReadback TemplateBlockReadback TemplateStagedEnvironment TemplateNestedPositivityChecker.

(** ** The executable check *)

(** [declaration_uniform_source], read from a block signature. *)
Definition declaration_uniform_signature_source kn (signature:template_mutual_signature) i
 (cd:Ast.Env.constructor_body) :=
 let u := Instance.of_level_instance (Universes.abstract_instance signature.(signature_universes)) in
 let params := signature.(signature_params) in
 let members := #|signature.(signature_bodies)| in
 let fields := name_block_context kn members #|params| u cd.(Ast.Env.cstr_args) in
 let indices := map (name_inductive_block kn members (#|params| + #|fields|) u)
   cd.(Ast.Env.cstr_indices) in
 template_expand_lets params (template_products fields
   (Ast.mkApps (Ast.tInd (mkInd kn i) u) (template_variables params #|fields| ++ indices))).

(** [declaration_uniform_constructor], read from a block signature. *)
Definition declaration_uniform_signature_constructor declarations environment kn
 (signature:template_mutual_signature) i cd : partial bool :=
 if Nat.leb signature.(signature_npars_rec) signature.(signature_npars) then
 let nrec := signature.(signature_npars_rec) in
 let staged := stage_arities declarations kn signature in
 let source_declarations := staged_completed_view staged in
 let universes := template_environment_universes
   (UnivConstraintSet.union (constraints_of_udecl signature.(signature_universes))
     environment.(nested_global_constraints)) environment.(nested_retroknowledge)
     (staged_quot_names_of staged) in
 let run := staged_split_run staged universes in
 let parameters := firstn nrec (map Ast.tRel (List.rev (seq 0 signature.(signature_npars)))) in
 p_bind (declaration_uniform_abstraction source_declarations run (mkInd kn i) (mkInd kn i)
   (Instance.of_level_instance (Universes.abstract_instance signature.(signature_universes)))
   #|signature.(signature_bodies)| nrec
   (nested_typed_parameter_context signature.(signature_params)) parameters
   (declaration_uniform_signature_source kn signature i cd))
   (fun result => p_ret (match result with Some _ => true | None => false end))
 else p_ret false.

Fixpoint declaration_uniform_signature_constructors declarations environment kn signature i constructors : partial bool :=
 match constructors with
 | [] => p_ret true
 | cd :: rest => p_bind (declaration_uniform_signature_constructor declarations environment kn signature i cd)
   (fun accepted => if accepted then
     declaration_uniform_signature_constructors declarations environment kn signature i rest
     else p_ret false)
 end.

Lemma declaration_uniform_constructor_signature declarations environment kn md i cd :
 declaration_uniform_constructor declarations environment kn md i cd =
 declaration_uniform_signature_constructor declarations environment kn (completed_mutual_signature md) i cd.
Proof.
 unfold declaration_uniform_constructor, declaration_uniform_signature_constructor,
   declaration_uniform_source, declaration_uniform_signature_source, nested_template_instance.
 cbn [completed_mutual_signature signature_npars signature_npars_rec signature_params
   signature_bodies signature_universes].
 rw length_map. reflexivity.
Qed.

Lemma declaration_uniform_signature_constructors_accept declarations environment kn signature i constructors
 (each:forall cd,In cd constructors ->
   declaration_uniform_signature_constructor declarations environment kn signature i cd ↦ true) :
 declaration_uniform_signature_constructors declarations environment kn signature i constructors ↦ true.
Proof.
 induction constructors as [|head rest ih]; [apply hasdef_ret|].
 eapply hasdef_bind; [exact (each head (or_introl eq_refl))|].
 exact (ih (fun cd member=>each cd (or_intror member))).
Qed.

Lemma declaration_uniform_signature_constructors_observations declarations environment kn signature i constructors :
 declaration_uniform_signature_constructors declarations environment kn signature i constructors ↦ true ->
 forall cd, In cd constructors ->
 declaration_uniform_signature_constructor declarations environment kn signature i cd ↦ true.
Proof.
 induction constructors as [|head rest ih]; intros execution cd present; [destruct present|].
 cbn [declaration_uniform_signature_constructors] in execution.
 apply uniform_bind_observation in execution as [[|] [first remaining]];
   [|apply uniform_return_observation in remaining; discriminate].
 destruct present as [<-|present]; [exact first|exact (ih remaining cd present)].
Qed.

(** The uniform refinement of a nested positivity check: a body is accepted
    when [base] accepts it and every constructor passes the uniformity check
    against the staged block signature. *)
Definition nested_uniform_positivity_check (base:nested_positivity_check) : nested_positivity_check :=
 fun declarations environment kn signature rawmd realargs i constructors =>
  p_bind (base declarations environment kn signature rawmd realargs i constructors)
   (fun accepted => if accepted then
     declaration_uniform_signature_constructors declarations environment kn signature i constructors
     else p_ret false).

(** The production instance of the public nested kernel. *)
Definition template_uniform_positivity_check : nested_positivity_check :=
 nested_uniform_positivity_check template_nested_positivity_check.

(** ** Soundness *)

Definition signature_constructor_source kn md i s (cd:constructor_body) :=
 expand_lets md.(ind_params) (it_mkProd_or_LetIn cd.(cstr_args) s (cstr_concl kn md i cd)).

Lemma declaration_uniform_signature_source_trans kn md i s cd :
 declaration_uniform_signature_source kn (trans_mutual_signature md) i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) =
 trans (signature_constructor_source kn md i s cd).
Proof.
 pose proof (translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) cd) as [fields [indices ctype]].
 assert (field_count :
   #|(trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) cd).(Ast.Env.cstr_args)| = #|trans_local cd.(cstr_args)|).
 { unfold trans_constructor_body, abstract_block_context. cbn. apply mapi_length. }
 rw field_count trans_local_length in indices.
 unfold declaration_uniform_signature_source.
 cbn [trans_mutual_signature signature_params signature_bodies signature_universes].
 fold (abstract_ind_instance md).
 rw length_map trans_local_length fields trans_local_length indices
   template_variables_trans -map_app.
 change (template_expand_lets (trans_local md.(ind_params))
   (template_products (trans_local cd.(cstr_args)) (trans (cstr_concl kn md i cd))) =
   trans (signature_constructor_source kn md i s cd)).
 rw (template_products_trans _ s).
 symmetry. apply trans_expand_lets.
Qed.

Lemma declaration_uniform_signature_setup (Σ:global_env) declarations kn md i s cd
 (prefix:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations):
 declaration_uniform_signature_constructor declarations (nested_positivity_environment_of Σ) kn
   (trans_mutual_signature md) i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) =
 if Nat.leb md.(ind_npars_rec) md.(ind_npars) then
 let staged:=stage_arities declarations kn (trans_mutual_signature md) in
 p_bind (declaration_uniform_abstraction (staged_completed_view staged)
   (staged_split_run staged (template_universes (arities_env (Σ,md.(ind_universes)) kn md)))
   (mkInd kn i) (mkInd kn i) (abstract_ind_instance md) #|md.(ind_bodies)| md.(ind_npars_rec)
   (trans_local (smash_context [] md.(ind_params)))
   (map Ast.tRel (firstn md.(ind_npars_rec) (List.rev (seq 0 md.(ind_npars)))))
   (trans (signature_constructor_source kn md i s cd)))
   (fun result=>p_ret(match result with Some _=>true|None=>false end))
 else p_ret false.
Proof.
 unfold declaration_uniform_signature_constructor.
 rw (declaration_uniform_signature_source_trans kn md i s cd).
 cbn [trans_mutual_signature signature_params signature_bodies signature_universes
   signature_npars signature_npars_rec].
 fold (abstract_ind_instance md).
 rw length_map nested_typed_parameter_context_trans firstn_map.
 rw (staged_quot_names_translated _ _ (stage_arities_translation (Σ,md.(ind_universes)) declarations kn md prefix)).
 reflexivity.
Qed.

Section SignatureConstructors.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 (Σ:global_env) declarations (kn:kername) (md:mutual_inductive_body)
 (prefix:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations)
 (count:context_assumptions md.(ind_params)=md.(ind_npars)).
Let stagedΣ := arities_env (Σ,md.(ind_universes)) kn md.
Context (formed:wf stagedΣ){hretroW:RetroknowledgeWellformed stagedΣ}
 (injectivity:Property1 stagedΣ)(normalization:TypingCertificates.DeepNormalizationIn stagedΣ)
 (comparison:DeclarativeComparisonInjectivity stagedΣ).
Let staged := stage_arities declarations kn (trans_mutual_signature md).
Let translated := stage_arities_translation (Σ,md.(ind_universes)) declarations kn md prefix.
Let run := staged_split_run staged (template_universes stagedΣ).
Let reader := declaration_staged_reader formed injectivity normalization comparison staged translated.
Let view := template_environment_positivity_view (staged_environment_view formed staged translated).
Let variables := firstn md.(ind_npars_rec) (List.rev (seq 0 md.(ind_npars))).

Lemma declaration_signature_constructor_sound i cd T
 (typed:typing stagedΣ [] cd.(cstr_type) T)
 (shape:nested_constructor_shape kn md i cd)
 (execution:declaration_uniform_signature_constructor declarations (nested_positivity_environment_of Σ) kn
   (trans_mutual_signature md) i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ true):
 ∥constructor_uniform (cumulSpec0 typing) (Σ,md.(ind_universes)) kn md cd.(cstr_type)∥.
Proof.
 destruct shape as [s shape].
 rw (declaration_uniform_signature_setup Σ declarations kn md i s cd prefix) in execution.
 destruct(Nat.leb md.(ind_npars_rec) md.(ind_npars));
   [|apply uniform_return_observation in execution;discriminate].
 apply uniform_bind_observation in execution as [[output|][computed returned]];
   [|apply uniform_return_observation in returned;discriminate].
 rw shape in typed.
 destruct (it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ typed) as [U tail].
 pose proof (nested_expand_lets_typed (wfΣ := formed) md.(ind_params) [] _ _ tail) as source_typed.
 rw /app_context app_nil_r in source_typed.
 pose proof(nested_formal_prefix_typed _ md.(ind_npars_rec)(typing_wf_local source_typed))as parameters.
 rw smash_context_length /= count in parameters.
 destruct(declaration_uniform_execution_reflect formed injectivity comparison view run reader
   (mkInd kn i)(mkInd kn i)(abstract_ind_instance md)#|md.(ind_bodies)|md.(ind_npars_rec)
   _ variables _ _ output source_typed parameters computed)as[certificate].
 apply sq. exists (it_mkProd_or_LetIn cd.(cstr_args) s (cstr_concl kn md i cd)),
   (it_sort_of_prod cd.(cstr_args) s). split.
 - constructor. exact shape.
 - unfold constructor_uniform_source.
   rw (nested_constructor_formal_parameters _ _ _ count). exact certificate.
Qed.
End SignatureConstructors.

(** ** Criterion transfer *)

Lemma wf_uniform_production {cf:checker_flags}{gc:GuardChecker} (Σ:global_env) :
 wf (positivity_criterion:=uniform_comparison_positivity_criterion (cumulSpec0 typing)) Σ ->
 wf (positivity_criterion:=pcuic_positivity_criterion) Σ.
Proof. apply on_global_env_criterion_transfer. intros ? ? ? ? ? [positive _]. exact positive. Qed.

(** Kernel resources depend on the criterion only through well-formedness. *)
Lemma uniform_kernel_assumptions {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {pst:PositivityStable (pc:=pcuic_positivity_criterion)}
 (assumptions:direct_kernel_assumptions (pc:=pcuic_positivity_criterion) (pst:=pst)) :
 direct_kernel_assumptions (pc:=uniform_comparison_positivity_criterion (cumulSpec0 typing))
   (pst:=uniform_comparison_positivity_stable).
Proof.
 destruct assumptions as [injectivity normalization comparison].
 constructor; intros Σ wfΣ; [apply injectivity|apply normalization|apply comparison];
   exact (wf_uniform_production _ wfΣ).
Qed.

(** ** The soundness link *)

Theorem template_uniform_positivity_sound {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect} :
 nested_positivity_sound (pc:=uniform_comparison_positivity_criterion (cumulSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) template_uniform_positivity_check.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated rawmd i raws cds
   instance bodycount inputs own count shapes execution.
 unfold template_uniform_positivity_check, nested_uniform_positivity_check in execution.
 apply uniform_bind_observation in execution as [[|][base uniform]];
   [|apply uniform_return_observation in uniform;discriminate].
 destruct(template_nested_typed_constructors_sound wfΣ kernel kn md wfAr fresh declarations translated
   rawmd i raws cds instance bodycount inputs base) as [positive].
 pose proof(declaration_uniform_signature_constructors_observations _ _ _ _ _ _ uniform) as each.
 clear uniform base.
 destruct Σ as [Σ universes]. cbn in own. subst universes.
 pose proof(wf_uniform_production _ wfAr) as formed.
 pose proof(retroknowledge_wellformed_arities_env (Σ,md.(ind_universes)) kn md) as retro.
 destruct(kernel_injectivity kernel _ wfAr) as [injective],
   (kernel_normalization kernel _ wfAr) as [normalization],
   (kernel_comparison kernel _ wfAr) as [comparison].
 cut(∥All (fun cd=>constructor_uniform (cumulSpec0 typing) (Σ,md.(ind_universes)) kn md cd.(cstr_type)) cds∥).
 { intros [uniform]. apply sq. clear -positive uniform.
   induction positive as [|cd cds head tail ih]; [constructor|].
   inversion uniform as [|? ? uhead utail]; subst. constructor; [split; assumption|exact (ih utail)]. }
 clear positive.
 induction inputs as [|raw cd raws cds [[[T typed] encoded] _] inputs ih]; [apply sq; constructor|].
 inversion shapes as [|? ? shape shapes'].
 destruct(ih shapes' (fun c present=>each c (in_cons _ _ _ present))) as [tail].
 pose proof(each raw (in_eq _ _)) as head. rw -encoded in head.
 destruct(declaration_signature_constructor_sound Σ declarations kn md translated count formed
   injective normalization comparison i cd T typed shape head) as [uniform].
 apply sq. constructor; assumption.
Qed.

(** ** The completeness link *)

Lemma uniform_hasdef_det {A} (a : partial A) v w : a ↦ v -> a ↦ w -> v = w.
Proof. intros [d first] [_ second]. rewrite <- (first d). exact (second d). Qed.

(** A constructor is accepted when the base condition holds and the staged
    uniform-parameter check accepts its translation. *)
Definition nested_uniform_condition {cf:checker_flags} (base:nested_positivity_condition) : nested_positivity_condition :=
 fun Σ declarations kn md i cd =>
  (base Σ declarations kn md i cd *
   (declaration_uniform_signature_constructor declarations (nested_positivity_environment_of Σ.1) kn
     (trans_mutual_signature md) i
     (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ true))%type.

Theorem nested_uniform_positivity_complete {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}
 {pst:PositivityStable}{gcc:GuardCheckerCorrect} base condition
 (complete:nested_positivity_complete base condition) :
 nested_positivity_complete (nested_uniform_positivity_check base) (nested_uniform_condition condition).
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated rawmd i raws cds
   instance bodycount inputs result conditions execution.
 unfold nested_uniform_positivity_check in execution.
 apply uniform_bind_observation in execution as [accepted [first rest]].
 pose proof(complete Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated rawmd i raws cds
   instance bodycount inputs accepted (All_impl conditions (fun _ hold=>fst hold)) first). subst accepted.
 refine(uniform_hasdef_det _ _ _ rest (declaration_uniform_signature_constructors_accept _ _ _ _ _ _ _)).
 intros raw present. clear -inputs conditions present.
 induction inputs as [|raw' cd raws cds [[_ encoded] _] inputs ih]; [destruct present|].
 inversion conditions as [|? ? [_ uniform] rest]; subst.
 destruct present as [<-|present]; [exact uniform|exact (ih rest present)].
Qed.
