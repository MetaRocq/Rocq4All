(* Distributed under the terms of the MIT license. *)

From MetaRocq.PCUIC Require Import PCUICAnnotatedTerm.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICOnFreeVars
  PCUICSigmaCalculus PCUICAnnotationSkeleton PCUICUnivSubstitutionTyp PCUICSubstitution PCUICInstTyp
  PCUICWeakeningEnvTyp PCUICConversionBoundary PCUICWeakeningTyp PCUICAnnotatedTypingBoundary
  PCUICRenameTyp PCUICRenameDef PCUICRenameConv PCUICAlphaAdmissible PCUICAnnotatedCumulTyping
  PCUICTelescopeWf PCUICSubstCongr PCUICContextConversionTyp PCUICClosed PCUICClosedTyp PCUICInstDef
  PCUICInstConv PCUICSubslet PCUICFixTyping PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICCumulativitySpec PCUICProofSubstitution PCUICGlobalEnv PCUICUnivSubstitutionConv PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICAnnotatedSpine PCUICContextSubst PCUICCtxInst
  PCUICCaseInstantiation PCUICLiftSubst PCUICAnnotatedBeta PCUICEquality PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.PCUIC.Conversion Require PCUICOnFreeVarsConv.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivity
  PCUICSyntacticPositivityCorrect.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICEliminatorsSpecification.
From MetaRocq.SafeChecker Require Import TemplateEliminatorsSpecification TemplateDirectInductiveCorrectness.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityEliminatorsCorrect.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityEliminators.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICNormalSound
  PCUICAlphaCase PCUICWeakeningConv PCUICConstructorObserver.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction PCUICErasureNormalDeterminism PCUICChainCollapse
  PCUICNormalCertificateRename PCUICErasedMovable.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICCertifiedNormalComputation TemplateConversionVerdicts.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateBlockReadback
  TemplateIndCheck.
From MetaRocq.SafeChecker.SyntacticPositivity Require TemplateSyntacticPositivityEliminators.

(** Template and PCUIC generate the same eliminator after erasing PCUIC
    annotations. The agreement also covers failure on a missing component. *)

Import PCUICEnvironment GenerationLayout.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.

Module P := PCUICSyntacticPositivityEliminators.

Module Coincide.

(** The Template translation erases an arity lift. A constructor field type
    cannot have such a lift on the telescope spine the generators inspect.
    Lifts inside index expressions and annotations are still allowed. *)
Fixpoint type_spine_without_arity_lifts (t : term) : Prop :=
  match t with
  | tProd _ _ _ _ B | tLetIn _ _ _ _ B _ | tUp _ _ B => type_spine_without_arity_lifts B
  | tUpA _ _ _ => False
  | _ => True
  end.

(** A substitution instance typed at a sort cannot contain an arity lift on its
    product/let spine, using normalization and type-constructor injectivity. *)
Lemma sorted_type_spine {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hInj : DeepTypeCtorInjStatement Σ) t :
  forall Γ σ s, typing Σ Γ (inst σ t) (tSort s) -> type_spine_without_arity_lifts t.
Proof.
  induction t using term_forall_list_ind; intros Γ σ r typed;
    cbn [type_spine_without_arity_lifts]; try exact I.
  - eapply IHt2. exact (inversion_Prod_codom typed).
  - cbn [inst] in typed.
    destruct (annotated_let_body typed) as [declaration body].
    destruct (annotated_typing_boundary body) as [sR sorted].
    assert (zeta : convSpec0 typing Σ Γ (tLetIn n sB t1.[σ] t2.[σ] t3.[up 1 σ] t4.[up 1 σ]) (t3.[up 1
      σ]{0 := t1.[σ]}) (t4.[up 1 σ]{0 := t1.[σ]})).
    { eapply conv_zeta; eassumption. }
    pose proof (conv_typing wfΣ _ _ _ _ (conversion_retype wfΣ zeta typed)).2 as contracted.
    change (typing Σ Γ (subst [inst σ t1] 0 (inst (up 1 σ) t3)) (tSort r)) in contracted.
    rw subst_inst_aux in contracted. sigma in contracted.
    eapply IHt3. exact contracted.
  - eapply IHt. exact (inversion_tUp typed).1.
  - exact (upA_not_sorted wfΣ hNorm hInj typed).
Qed.

(** Specialize the sorted-spine argument to the identity substitution. *)
Lemma type_spine_without_arity_lifts_sorted
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    Γ t s : typing Σ Γ t (tSort s) -> type_spine_without_arity_lifts t.
Proof.
  intro typed. apply (sorted_type_spine wfΣ hNorm hInj t Γ ids s).
  sigma. exact typed.
Qed.

(** Decide absence of arity lifts along the product/let spine inspected by generation. *)
Fixpoint type_spine_without_arity_liftsb (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B | tLetIn _ _ _ _ B _ | tUp _ _ B => type_spine_without_arity_liftsb B
  | tUpA _ _ _ => false
  | _ => true
  end.

(** Relate the executable spine test to its propositional specification. *)
Lemma type_spine_without_arity_liftsb_spec t :
  type_spine_without_arity_liftsb t = true <-> type_spine_without_arity_lifts t.
Proof.
  induction t; cbn; try tauto; try (split; [discriminate|contradiction]); auto.
Qed.

(** Renaming variables preserves the constructor shapes inspected by the spine test. *)
Lemma type_spine_without_arity_liftsb_rename f t :
  type_spine_without_arity_liftsb (rename f t) = type_spine_without_arity_liftsb t.
Proof.
  induction t in f |- *; cbn; auto.
Qed.

(** Universe instantiation preserves the executable spine test. *)
Lemma type_spine_without_arity_liftsb_instance u t :
  type_spine_without_arity_liftsb (subst_instance u t) = type_spine_without_arity_liftsb t.
Proof.
  induction t; cbn; auto.
Qed.

(** Check a field assumption for arity lifts on its type spine; local definitions
    are skipped because they do not supply method arguments. *)
Definition method_field_type_spineb (d : context_decl) :=
  match d.(decl_body) with
  | Some _ => true
  | None => type_spine_without_arity_liftsb d.(decl_type)
  end.

(** A well-formed constructor-field context passes the spine test under the
    normalization and injectivity assumptions of the checker. *)
Lemma local_method_field_type_spines
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    params fields : wf_local Σ (params ,,, fields) -> forallb method_field_type_spineb fields.
Proof.
  induction fields as [|[na [b|] A s] fields ih]; cbn [forallb method_field_type_spineb decl_body decl_type];
    intro local; [reflexivity| |].
  - exact (ih (All_local_env_tip local).1).
  - destruct (All_local_env_tip local) as [outer checked].
    apply andb_true_iff. split; [|exact (ih outer)].
    apply type_spine_without_arity_liftsb_spec.
    eapply type_spine_without_arity_lifts_sorted; [exact wfΣ|exact hNorm|exact hInj|].
    exact (unlift_TypUniv checked).
Qed.

Local Lemma recursive_field_view_recognizes_head kn t s :
  isSome (P.recursive_field_view kn t s) =
  match (PCUICAnnotatedTerm.decompose_prod_decls t s).1.2 with
  | tInd ind _ _ => eqb kn ind.(inductive_mind)
  | _ => false
  end.
Proof.
  unfold P.recursive_field_view.
  destruct (PCUICAnnotatedTerm.decompose_prod_decls t s) as [[ctx head] r].
  destruct head; cbn; try reflexivity.
  now destruct (eqb kn (inductive_mind ind)).
Qed.

(** The skeleton may erase arity lifts, so field recognition can only be
    read from it once the declaration's type spine has been checked. *)
Lemma recursive_field_view_skeleton_isSome kn t s s' :
  type_spine_without_arity_lifts t ->
  isSome (P.recursive_field_view kn (annotation_skeleton t) s') =
  isSome (P.recursive_field_view kn t s).
Proof.
  rewrite !recursive_field_view_recognizes_head.
  induction t in s, s' |- *;
    cbn [type_spine_without_arity_lifts annotation_skeleton PCUICAnnotatedTerm.decompose_prod_decls];
    intros valid; try reflexivity; try contradiction.
  - now apply IHt.
  - specialize (IHt2 sB Sort.type0 valid).
    destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[ctx head] r].
    destruct (PCUICAnnotatedTerm.decompose_prod_decls (annotation_skeleton t2) Sort.type0)
      as [[ctx' head'] r'].
    exact IHt2.
  - specialize (IHt3 s s' valid).
    destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[ctx head] r].
    destruct (PCUICAnnotatedTerm.decompose_prod_decls (annotation_skeleton t3) s')
      as [[ctx' head'] r'].
    exact IHt3.
Qed.

Import TemplateConversionTranslation TemplateConversionContexts.

Module T := TemplateSyntacticPositivityEliminators.

Module PU := PCUICSyntacticPositivityUniformParameters.

Module TU := TemplateSyntacticPositivityUniformParameters.

(** Erasure of telescope operations and generated application spines. *)
Module Syntax.

(** Erasure commutes with declaration mapping when the two term maps agree. *)
Lemma trans_map_decl f g d :
  (forall t, trans (f t) = g (trans t)) ->
  trans_decl (map_decl f d) = TemplateBasicAst.map_decl g (trans_decl d).
Proof.
  intros same. destruct d as [na [b|] A s];
    unfold trans_decl, map_decl, TemplateBasicAst.map_decl; cbn;
    f_equal; auto.
  now f_equal.
Qed.

(** Lifting a PCUIC context and then erasing agrees with lifting its Template image. *)
Lemma trans_lift_context n k ctx :
  trans_local (PCUICEnvironment.lift_context n k ctx) = T.lift_context n k (trans_local ctx).
Proof.
  rw lift_context_indexed. unfold T.lift_context, trans_local.
  rw map_mapi mapi_map length_map. apply mapi_ext. intros i d.
  apply trans_map_decl. intros t. apply trans_lift.
Qed.

(** Closing a telescope with products and lets commutes with erasure. *)
Lemma trans_close_prods ctx s t :
  trans (PCUICAnnotatedTerm.close_prods ctx s t).1 = T.close_prods (trans_local ctx) (trans t).
Proof.
  induction ctx as [|d ctx ih] in s, t |- *; [reflexivity|].
  change (trans (PCUICAnnotatedTerm.close_prods ctx (sort_of_prod_or_LetIn d s)
    (mkProd_or_LetIn d s t)).1 =
    T.close_prods (trans_local (d :: ctx)) (trans t)).
  rw ih. unfold T.close_prods, trans_local. cbn [map fold_left].
  f_equal. destruct d as [na [b|] A sd]; reflexivity.
Qed.

(** Closing a telescope with lambdas and lets commutes with erasure. *)
Lemma trans_close_lambdas ctx data :
  trans (PCUICAnnotatedTerm.close_lambdas ctx data).(PCUICAnnotatedTerm.annotated_value) =
  T.close_lambdas (trans_local ctx) (trans data.(PCUICAnnotatedTerm.annotated_value)).
Proof.
  destruct data as [value ty s]. cbn [PCUICAnnotatedTerm.close_lambdas].
  rw TemplateConversionCase.trans_it_mkLambda_or_LetIn.
  cbn [PCUICAnnotatedTerm.annotated_value]. generalize (trans value) as body.
  induction ctx as [|d ctx ih]; intro body; [reflexivity|].
  unfold trans_local in *. cbn [map T.close_lambdas
    TemplateConversion.template_abstract fold_left].
  apply ih.
Qed.

(** Erasure preserves relocation of constructor fields around inserted hypotheses. *)
Lemma trans_relocate_fields positions depth t :
  trans (P.relocate_fields positions depth t) =
  T.relocate_fields positions depth (trans t).
Proof.
  unfold P.relocate_fields, T.relocate_fields.
  rw trans_subst trans_lift map_map.
  reflexivity.
Qed.

(** Splitting the parameter telescope preserves the same prefix and suffix after erasure. *)
Lemma trans_split_parameter_prefix n ctx :
  let '(prefix, suffix) := PU.split_parameter_prefix n ctx in
  TU.split_parameter_prefix n (trans_local ctx) = (trans_local prefix, trans_local suffix).
Proof.
  induction ctx as [|d ctx ih] in n |- *; destruct n; cbn; try reflexivity.
  destruct d as [na [value|] A sd]; cbn in *.
  - specialize (ih (S n)). destruct (PU.split_parameter_prefix (S n) ctx) as [prefix suffix].
    cbn in ih. rw ih. reflexivity.
  - specialize (ih n). destruct (PU.split_parameter_prefix n ctx) as [prefix suffix].
    cbn in ih. rw ih. reflexivity.
Qed.

(** Decomposing a telescope commutes with erasure when its spine has no arity lifts. *)
Lemma trans_decompose_prod_decls t s :
  type_spine_without_arity_lifts t ->
  let '(ctx, head, _) := PCUICAnnotatedTerm.decompose_prod_decls t s in
  T.decompose_prod_decls (trans t) = (trans_local ctx, trans head).
Proof.
  induction t using term_forall_list_ind in s |- *; cbn; intro valid; try reflexivity; try contradiction.
  - specialize (IHt2 sB valid).
    destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[ctx head] r].
    cbn in IHt2. rw IHt2. unfold trans_local. rw map_app. reflexivity.
  - specialize (IHt3 s valid).
    destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[ctx head] r].
    cbn in IHt3. rw IHt3. unfold trans_local. rw map_app. reflexivity.
  - destruct (trans t3); reflexivity.
  - destruct (map trans args); reflexivity.
  - destruct (map trans args); reflexivity.
  - destruct p as [tag []]; reflexivity.
  - apply IHt. exact valid.
Qed.

(** Applying a known telescope adds only application annotations. Success
    guarantees that every supplied argument is used exactly once. *)
Lemma trans_apply_telescope decls result r f values args out :
  PCUICAnnotatedTerm.apply_telescope decls result r f values args = Some out ->
  trans out.(PCUICAnnotatedTerm.annotated_value) = Ast.mkApps (trans f) (map trans args).
Proof.
  intro generated.
  destruct (apply_telescope_spine _ _ _ _ _ _ _ generated) as [sub [made [value _]]].
  rw value trans_mkApps.
  replace (map (fun a => trans a.(aa_arg)) (app_spine_tel decls r result values args))
    with (map trans (map aa_arg (app_spine_tel decls r result values args)))
    by now rw map_map.
  now rw (app_spine_tel_arguments _ _ _ _ _ _ made).
Qed.

(** Erasing a successfully annotated variable application gives the Template application. *)
Lemma trans_apply_rel Γ position args out :
  PCUICAnnotatedTerm.apply_rel Γ position args = Some out ->
  trans out.(PCUICAnnotatedTerm.annotated_value) = Ast.mkApps (Ast.tRel position) (map trans args).
Proof.
  unfold PCUICAnnotatedTerm.apply_rel. destruct (nth_error Γ position) as [d|]; [|discriminate].
  destruct (PCUICAnnotatedTerm.decompose_prod_decls _ _) as [[ctx result] r].
  apply trans_apply_telescope.
Qed.

(** The argument list extracted from a context is preserved by erasure. *)
Lemma trans_context_arguments ctx offset :
  map trans (PCUICAnnotatedTerm.context_arguments ctx offset) =
  T.context_arguments (trans_local ctx) offset.
Proof.
  rw context_arguments_mapi. unfold T.context_arguments, trans_local.
  rw map_rev map_flat_map mapi_map.
  rw !List.flat_map_concat_map !map_mapi. f_equal. f_equal.
  apply mapi_ext. intros i [na [b|] A sd]; reflexivity.
Qed.

(** The generated inductive application erases to the Template application with the same arguments. *)
Lemma trans_make_ind kn u component uparams nuparams indices extra :
  trans (P.make_ind kn u component uparams nuparams indices extra) =
  T.make_ind kn u component (trans_local uparams) (trans_local nuparams)
    (trans_local indices) extra.
Proof.
  unfold P.make_ind, T.make_ind. cbn [trans].
  rw !map_app !trans_context_arguments.
  unfold trans_local. now rw !length_map.
Qed.

(** Erasure preserves a successfully generated application of the selected motive. *)
Lemma trans_make_pred Γ position params indices value out :
  P.make_pred Γ position params indices value = Some out ->
  trans out.(PCUICAnnotatedTerm.annotated_value) =
  T.make_pred position (map trans params) (map trans indices) (trans value).
Proof.
  intro success. apply trans_apply_rel in success.
  rw success. unfold T.make_pred. now rw !map_app.
Qed.

(** Erasing an application annotated from its source type leaves the supplied function and arguments. *)
Lemma trans_apply_source_type t s f values args out :
  PCUICAnnotatedTerm.apply_source_type t s f values args = Some out ->
  trans out.(PCUICAnnotatedTerm.annotated_value) = Ast.mkApps (trans f) (map trans args).
Proof.
  induction t using term_forall_list_ind in s, f, values, args, out |- *;
    cbn [PCUICAnnotatedTerm.apply_source_type];
    try (destruct args; [intros [= <-]; reflexivity|discriminate]).
  - destruct args as [|arg args]; [discriminate|].
    intro generated. specialize (IHt2 _ _ _ _ _ generated).
    rw IHt2. cbn [trans]. rw AstUtils.mkApps_app. reflexivity.
  - apply IHt3.
  - apply IHt.
Qed.

(** Erasing an application annotated from a local declaration leaves its variable and arguments. *)
Lemma trans_apply_source_rel Γ position args out :
  PCUICAnnotatedTerm.apply_source_rel Γ position args = Some out ->
  trans out.(PCUICAnnotatedTerm.annotated_value) = Ast.mkApps (Ast.tRel position) (map trans args).
Proof.
  unfold PCUICAnnotatedTerm.apply_source_rel.
  destruct (nth_error Γ position) as [d|]; [|discriminate].
  apply trans_apply_source_type.
Qed.

(** Transport an indexed map across a successful traversal of optional results. *)
Lemma mapi_option_map {A B C} (f : A -> option B)
    (g : nat -> B -> C) (h : nat -> A -> C) xs ys
    (erased : map_option_out (map f xs) = Some ys)
    (same : forall i x y, f x = Some y -> g i y = h i x) :
  mapi g ys = mapi h xs.
Proof.
  unfold mapi. generalize 0 as start.
  induction xs as [|x xs ih] in ys, erased |- *; intro start.
  - cbn in erased. injection erased as <-. reflexivity.
  - cbn in erased. destruct (f x) as [y|] eqn:head; [|discriminate].
    destruct (map_option_out (map f xs)) as [tail|] eqn:rest; [|discriminate].
    injection erased as <-. cbn [mapi_rec].
    rw (same start x y head). f_equal. now apply ih.
Qed.

(** Lifting a context leaves its binder names unchanged. *)
Lemma context_names_lift fields n k :
  map decl_name (PCUICEnvironment.lift_context n k fields) = map decl_name fields.
Proof.
  rw !lift_context_indexed. rw map_mapi.
  change (mapi (fun _ => decl_name) fields = map decl_name fields).
  apply mapi_cst_map.
Qed.

(** Universe instantiation leaves the binder names of a context unchanged. *)
Lemma context_names_instance fields u :
  map decl_name (subst_instance u fields) = map decl_name fields.
Proof.
  change (map decl_name (map (map_decl_su (subst_instance u) (subst_instance u)) fields) = map decl_name
    fields).
  now rw map_map.
Qed.

(** Erasure preserves constructor-field enumeration and its recorded indices. *)
Lemma trans_indexed_fields fields :
  List.rev (mapi (fun i d => (i, d)) (trans_local fields)) =
  map (fun e : nat * context_decl => (e.1, trans_decl e.2))
    (List.rev (mapi (fun i d => (i, d)) fields)).
Proof. unfold trans_local. now rw map_rev map_mapi mapi_map. Qed.

(** Enumerating fields does not change a test that ignores their indices. *)
Lemma forallb_indexed_fields {A} (f : A -> bool) fields :
  forallb (fun e : nat * A => f e.2) (mapi (fun i d => (i, d)) fields) =
  forallb f fields.
Proof.
  rw -(forallb_map snd _ f) map_mapi.
  change (forallb f (mapi (fun _ d => d) fields) = forallb f fields).
  now rw mapi_cst_map map_id.
Qed.

(** Erasure preserves the binder names used by Template cases. *)
Lemma trans_context_names ctx :
  map TemplateBasicAst.decl_name (trans_local ctx) = map decl_name ctx.
Proof. unfold trans_local. now rw map_map. Qed.

End Syntax.
Import Syntax.

(** Readback of constructor declarations and uniform parameter selection. *)
Module Declarations.

(** Parameter splitting commutes with erasure independently of the choice
    of uniform prefix. The agreement of that choice is a separate lemma. *)
Lemma trans_get_params_sep kn mib raw u n
    (erased : trans_minductive_body kn mib = Some raw) :
  let '(uniform, nonuniform) := PU.get_params_sep n mib u in
  TU.get_params_sep n raw u = (trans_local uniform, trans_local nonuniform).
Proof.
  unfold PU.get_params_sep, TU.get_params_sep.
  rw (TemplateConversionCase.template_translated_parameters _ _ _ erased).
  rw -trans_local_subst_instance.
  assert (trans_rev : forall ctx, trans_local (List.rev ctx) = List.rev (trans_local ctx))
    by (intros; apply map_rev).
  rw -trans_rev.
  pose proof (same := trans_split_parameter_prefix n (List.rev (subst_instance u (ind_params mib)))).
  destruct (PU.split_parameter_prefix n _) as [uniform nonuniform].
  rw same. now rw !trans_rev.
Qed.

(** Constructor erasure abstracts the mutual block. Restoring that block in
    Template commutes with the universe instantiation used by PCUIC. *)
Lemma trans_get_args
    kn mib raw u ctor
    (erased : trans_minductive_body kn mib = Some raw)
    (instance_identity : subst_instance u (abstract_ind_instance mib) = u) :
  T.get_args kn u raw
    (trans_constructor_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
      (Instance.of_level_instance (abstract_instance mib.(ind_universes))) ctor) =
  (trans_local (P.get_args u ctor).1, map trans (P.get_args u ctor).2).
Proof.
  unfold T.get_args, P.get_args.
  rw (TemplateConversionCase.template_translated_parameters _ _ _ erased).
  rw trans_local_length.
  f_equal.
  - assert (fields : TemplateConversion.template_subst_context
      (TemplateConversion.template_inductive_subst (mkInd kn 0) u raw) #|mib.(ind_params)|
      (TemplateBasicAst.map_context (subst_instance u)
        (trans_constructor_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
          (abstract_ind_instance mib) ctor).(Ast.Env.cstr_args)) =
      trans_local (subst_instance u ctor.(cstr_args))).
    { unfold TemplateConversion.template_inductive_subst. cbn [inductive_mind].
      fold (TemplateConversionBlock.template_block_values kn u raw.(Ast.Env.ind_bodies)).
      rw TemplateConversionBlock.template_subst_block_context
        (TemplateConversionBlock.template_translated_block_length _ _ _ erased).
      rw -{1}instance_identity -TemplateConversionBlock.template_name_block_context_instance.
      destruct (TemplateBlockReadback.translated_constructor_naming kn #|mib.(ind_bodies)|
        #|mib.(ind_params)| (abstract_ind_instance mib) ctor) as [named _].
      rw named. now rw trans_local_subst_instance. }
    cbn [inductive_mind] in fields.
    rw TemplateConversionBlock.template_subst_context_alt in fields.
    unfold TemplateConversion.template_inductive_subst in fields.
    rw -fields. unfold TemplateBasicAst.map_context.
    rw mapi_map length_map. apply mapi_ext. intros i d.
    assert (shift : forall n, n - S i = Nat.pred n - i) by (intro n; lia).
    destruct d as [na [value|] A]; unfold TemplateBasicAst.map_decl; cbn;
      rw shift; reflexivity.
  - unfold trans_constructor_body. cbn [Ast.Env.cstr_indices Ast.Env.cstr_args].
    rw !map_map.
    unfold abstract_block_context. rw mapi_length trans_local_length.
    apply map_ext. intro t.
    change (Ast.subst
      (TemplateConversionBlock.template_block_values kn u (Ast.Env.ind_bodies raw))
      (#|mib.(ind_params)| + #|ctor.(cstr_args)|)
      (Ast.subst_instance_constr u (abstract_inductive_block kn #|mib.(ind_bodies)|
        (#|mib.(ind_params)| + #|ctor.(cstr_args)|)
        (Instance.of_level_instance (abstract_instance mib.(ind_universes))) (trans t))) =
      trans (subst_instance u t)).
    rw TemplateConversionBlock.template_subst_block
      (TemplateConversionBlock.template_translated_block_length _ _ _ erased).
    rw -{1}instance_identity -TemplateConversionBlock.template_name_block_instance.
    rw (name_abstract_trans _ _ _ t).
    symmetry. apply trans_subst_instance.
Qed.

(** A nonempty application cannot be a bare Template parameter reference. *)
Lemma template_parameter_reference_mkApps refs f args :
  TU.parameter_reference refs (Ast.mkApps f args) =
  match args with [] => TU.parameter_reference refs f | _ => None end.
Proof. destruct args; [reflexivity|]. destruct f; reflexivity. Qed.

(** Abstracting the mutual block after erasure preserves recognition of parameter variables. *)
Lemma parameter_reference_abstract kn ninds u refs t :
  TU.parameter_reference refs
    (abstract_inductive_block kn ninds #|refs| u (trans t)) =
  PU.parameter_reference refs t.
Proof.
  induction t; cbn [trans PU.parameter_reference];
    try reflexivity; try assumption.
  - cbn [abstract_inductive_block TU.parameter_reference].
    destruct (Nat.leb_spec #|refs| n) as [outside|inside]; [|reflexivity].
    rw !nth_overflow; try lia. reflexivity.
  - rw abstract_inductive_block_mkApps template_parameter_reference_mkApps.
    reflexivity.
  - rw abstract_inductive_block_mkApps template_parameter_reference_mkApps.
    destruct args as [|arg args]; [|reflexivity].
    cbn [map abstract_inductive_block].
    destruct (eqb (inductive_mind ind) kn && (inductive_ind ind <? ninds) && eqb ui u);
      cbn [TU.parameter_reference]; [|reflexivity].
    apply nth_overflow. lia.
  - rw abstract_inductive_block_mkApps template_parameter_reference_mkApps.
    destruct args; reflexivity.
  -  destruct prim as [tag []]; reflexivity.
Qed.

(** The uniform-parameter prefix agrees after erasure and abstraction of the mutual block. *)
Lemma uniform_prefix_abstract kn ninds u refs next remaining args :
  TU.uniform_prefix refs next remaining
    (map (fun t => abstract_inductive_block kn ninds #|refs| u (trans t)) args) =
  PU.uniform_prefix refs next remaining args.
Proof.
  induction args as [|arg args ih] in next, remaining |- *;
    destruct remaining; cbn; try reflexivity.
  rw parameter_reference_abstract.
  destruct (PU.parameter_reference refs arg) as [p|]; [|reflexivity].
  destruct (Nat.eqb p next); [now rw ih|reflexivity].
Qed.

(** Appending arguments extends the cast-stripped application spine without changing its head. *)
Lemma cast_application_mkApps f args :
  TU.decompose_cast_application (Ast.mkApps f args) =
  let '(head, supplied) := TU.decompose_cast_application f in (head, supplied ++ args).
Proof.
  destruct args as [|arg args].
  - cbn [Ast.mkApps]. destruct TU.decompose_cast_application as [head supplied]. now rw app_nil_r.
  - destruct f; cbn [Ast.mkApps TU.decompose_cast_application]; try reflexivity.
    all: destruct TU.decompose_cast_application as [head supplied]; cbn; try reflexivity.
    now rw app_assoc.
Qed.

(** Recognize a reference to the current mutual block, either abstracted as a
    local variable or retained as a named inductive. *)
Definition template_recursive_head kn ninds k t : bool :=
  match (TU.decompose_cast_application t).1 with
  | Ast.tRel i => (k <=? i) && (i <? k + ninds)
  | Ast.tInd ind _ => eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds)
  | _ => false
  end.

(** Adding arguments does not change recognition of the recursive head. *)
Lemma template_recursive_head_mkApps kn ninds k f args :
  template_recursive_head kn ninds k (Ast.mkApps f args) =
  template_recursive_head kn ninds k f.
Proof.
  unfold template_recursive_head. rw cast_application_mkApps.
  now destruct TU.decompose_cast_application.
Qed.

(** A term without occurrences of the block cannot acquire a recursive head
    through erasure and block abstraction. *)
Lemma template_recursive_head_absent kn ninds k u t :
  no_ind_occ kn t = true ->
  template_recursive_head kn ninds k
    (abstract_inductive_block kn ninds k u (trans t)) = false.
Proof.
  induction t using term_forall_list_ind in k |- *;
    cbn [no_ind_occ trans]; intro absent; try reflexivity;
    try solve [eapply IHt; eassumption | eapply IHt2; eassumption].
  - cbn [abstract_inductive_block template_recursive_head TU.decompose_cast_application].
    destruct (Nat.leb_spec k n) as [outside|inside];
      cbn [template_recursive_head TU.decompose_cast_application].
    + unfold template_recursive_head. cbn. rw (proj2 (Nat.ltb_ge (ninds + n) (k + ninds)) ltac:(lia)).
      apply andb_false_r.
    + unfold template_recursive_head. cbn. rw (proj2 (Nat.leb_gt k n) inside). reflexivity.
  - rw abstract_inductive_block_mkApps template_recursive_head_mkApps.
    apply IHt3. now apply andb_true_iff in absent as [absent _].
  - apply andb_true_iff in absent as [different _].
    apply negb_true_iff in different.
    rw abstract_inductive_block_mkApps template_recursive_head_mkApps.
    cbn [abstract_inductive_block].
    assert (different' : eqb i.(inductive_mind) kn = false).
    { destruct (ReflectEq.eqb_spec i.(inductive_mind) kn) as [same|unequal]; [|reflexivity].
      subst kn. now rw ReflectEq.eqb_refl in different. }
    rw different'. unfold template_recursive_head. cbn.
    now rw different.
  - rw abstract_inductive_block_mkApps template_recursive_head_mkApps.
    reflexivity.
  - destruct p as [tag []]; reflexivity.
Qed.

(** A Template recursive application constrains uniformity through its complete argument spine. *)
Lemma template_uniform_field_app kn ninds npars refs f arg args :
  TU.uniform_field kn ninds npars refs (Ast.mkApps f (arg :: args)) =
  if template_recursive_head kn ninds #|refs| f then
    TU.uniform_prefix refs 0 npars ((TU.decompose_cast_application f).2 ++ arg :: args)
  else npars.
Proof.
  transitivity (if template_recursive_head kn ninds #|refs| (Ast.mkApps f (arg :: args)) then
    TU.uniform_prefix refs 0 npars (TU.decompose_cast_application (Ast.mkApps f (arg :: args))).2
    else npars).
  - destruct f; unfold template_recursive_head; cbn [Ast.mkApps TU.uniform_field]; try reflexivity.
    all: repeat match goal with |- context [TU.decompose_cast_application ?t] =>
      destruct (TU.decompose_cast_application t) as [head supplied]
    end; reflexivity.
  - rw template_recursive_head_mkApps cast_application_mkApps.
    now destruct TU.decompose_cast_application.
Qed.

(** Erasing and abstracting a nonrecursive field leaves the uniform-parameter bound unchanged. *)
Lemma uniform_field_abstract_absent kn ninds npars u refs t :
  no_ind_occ kn t = true ->
  TU.uniform_field kn ninds npars refs
    (abstract_inductive_block kn ninds #|refs| u (trans t)) = npars.
Proof.
  induction t using term_forall_list_ind in refs |- *;
    cbn [no_ind_occ trans]; intro absent; try reflexivity;
    try solve [eapply IHt; eassumption | eapply IHt2; eassumption].
  - cbn [abstract_inductive_block TU.uniform_field TU.decompose_cast_application].
    destruct (Nat.leb_spec #|refs| n) as [outside|inside]; cbn.
    + rw (proj2 (Nat.ltb_ge (ninds + n) (#|refs| + ninds)) ltac:(lia)) andb_false_r.
      reflexivity.
    + rw (proj2 (Nat.leb_gt #|refs| n) inside). reflexivity.
  - cbn [abstract_inductive_block TU.uniform_field].
    apply IHt2. now apply andb_true_iff in absent as [_ absent].
  - cbn [abstract_inductive_block TU.uniform_field].
    apply IHt3. now apply andb_true_iff in absent as [_ absent].
  - rw abstract_inductive_block_mkApps. cbn [map].
    apply andb_true_iff in absent as [absent _].
    rw template_uniform_field_app (template_recursive_head_absent kn ninds _ u t3 absent).
    reflexivity.
  - apply andb_true_iff in absent as [different _].
    apply negb_true_iff in different.
    rw abstract_inductive_block_mkApps.
    cbn [abstract_inductive_block].
    assert (different' : eqb i.(inductive_mind) kn = false).
    { destruct (ReflectEq.eqb_spec i.(inductive_mind) kn) as [same|unequal]; [|reflexivity].
      subst kn. now rw ReflectEq.eqb_refl in different. }
    rw different'. cbn.
    destruct args; cbn; now rw different.
  - rw abstract_inductive_block_mkApps. cbn [abstract_inductive_block].
    destruct args; reflexivity.
  - destruct p as [tag []]; reflexivity.
Qed.

(** A nonrecursive PCUIC field leaves the uniform-parameter bound unchanged. *)
Lemma pcuic_uniform_field_absent kn ninds npars refs t :
  no_ind_occ kn t = true ->
  PU.uniform_field kn ninds npars refs t = npars.
Proof.
  induction t using term_forall_list_ind in refs |- *;
    cbn [no_ind_occ PU.uniform_field]; intro absent; try reflexivity;
    try solve [eapply IHt; eassumption | eapply IHt2; eassumption].
  - apply IHt2. now apply andb_true_iff in absent as [_ absent].
  - apply IHt3. now apply andb_true_iff in absent as [_ absent].
  - apply andb_true_iff in absent as [different _].
    apply negb_true_iff in different. now rw different.
Qed.

(** An application headed by an abstract block variable constrains uniformity
    exactly when its variable index belongs to the mutual block. *)
Lemma template_uniform_field_rel kn ninds npars refs i args :
  TU.uniform_field kn ninds npars refs (Ast.mkApps (Ast.tRel i) args) =
  if (#|refs| <=? i) && (i <? #|refs| + ninds)
  then TU.uniform_prefix refs 0 npars args else npars.
Proof. destruct args; reflexivity. Qed.

(** A named inductive application constrains uniformity only for a component of the current block. *)
Lemma template_uniform_field_ind kn ninds npars refs ind u args :
  TU.uniform_field kn ninds npars refs (Ast.mkApps (Ast.tInd ind u) args) =
  if eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds)
  then TU.uniform_prefix refs 0 npars args else npars.
Proof. destruct args; reflexivity. Qed.

(** For a positive field, the uniform-parameter bound agrees after erasure and block abstraction. *)
Lemma uniform_field_abstract kn ninds npars u refs t :
  positive_argument kn ninds t = true ->
  TU.uniform_field kn ninds npars refs
    (abstract_inductive_block kn ninds #|refs| u (trans t)) =
  PU.uniform_field kn ninds npars refs t.
Proof.
  induction t using term_forall_list_ind in refs |- *; intro positive.
  all: match goal with
    | |- _ = PU.uniform_field _ _ _ _ ?t =>
      destruct (no_ind_occ kn t) eqn:absent
    end.
  all: try solve [rw (uniform_field_abstract_absent _ _ _ _ _ _ absent)
    (pcuic_uniform_field_absent _ _ _ _ _ absent); reflexivity].
  all: unfold positive_argument at 1 in positive; rw absent in positive; try discriminate.
  - cbn [trans abstract_inductive_block TU.uniform_field PU.uniform_field].
    apply IHt2. now apply andb_true_iff in positive as [_ positive].
  - cbn [trans abstract_inductive_block TU.uniform_field PU.uniform_field].
    apply IHt3. now apply andb_true_iff in positive as [_ positive].
  - cbn [trans PU.uniform_field]. rw abstract_inductive_block_mkApps.
    cbn [abstract_inductive_block].
    apply andb_true_iff in positive as [recursive _].
    apply andb_true_iff in recursive as [same bound].
    apply ReflectEq.eqb_eq in same. subst kn.
    rw ReflectEq.eqb_refl bound. cbn [andb]. rw map_map.
    destruct (eqb u0 u).
    + rw template_uniform_field_rel.
      rw (proj2 (Nat.leb_le #|refs| (#|refs| + (ninds - S i.(inductive_ind)))) ltac:(lia)).
      apply Nat.ltb_lt in bound.
      rw (proj2 (Nat.ltb_lt (#|refs| + (ninds - S i.(inductive_ind))) (#|refs| + ninds)) ltac:(lia)).
      apply uniform_prefix_abstract.
    + rw template_uniform_field_ind ReflectEq.eqb_refl bound.
      apply uniform_prefix_abstract.
  - apply IHt. exact positive.
  - apply IHt2. exact positive.
Qed.

(** Erase field declarations while abstracting occurrences of the mutual block
    at each declaration's binder depth. *)
Fixpoint abstract_declarations kn ninds u k (fields : context) : Ast.Env.context :=
  match fields with
  | [] => []
  | d :: fields => TemplateBasicAst.map_decl (abstract_inductive_block kn ninds k u)
      (trans_decl d) :: abstract_declarations kn ninds u (S k) fields
  end.

(** Express declaration abstraction as an indexed map over the source context. *)
Lemma abstract_declarations_mapi kn ninds u k fields :
  abstract_declarations kn ninds u k fields =
  mapi (fun i d => TemplateBasicAst.map_decl (abstract_inductive_block kn ninds (k + i) u)
    (trans_decl d)) fields.
Proof.
  induction fields as [|d fields ih] in k |- *; [reflexivity|].
  cbn [abstract_declarations]. rw mapi_cons Nat.add_0_r ih.
  f_equal. apply mapi_ext. intros i decl.
  now rw Nat.add_succ_r.
Qed.

(** Reversing declarations before block abstraction adjusts the enumeration of binder depths. *)
Lemma abstract_block_context_rev kn ninds base u ctx :
  List.rev (abstract_block_context kn ninds base u (trans_local ctx)) =
  abstract_declarations kn ninds u base (List.rev ctx).
Proof.
  rw abstract_declarations_mapi.
  unfold abstract_block_context, trans_local.
  rw rev_mapi length_map -map_rev mapi_map.
  apply mapi_rec_ext. intros i d lower upper.
  rw List.length_rev in upper.
  assert (offset : Nat.pred #|ctx| - (Nat.pred #|ctx| - i) = i) by lia.
  now rw offset.
Qed.

(** Uniformity constraints for positive fields agree after erasure and abstraction. *)
Lemma uniform_fields_abstract kn ninds npars u refs fields :
  forallb (fun d => match d.(decl_body) with
    | None => positive_argument kn ninds d.(decl_type)
    | Some _ => true
    end) fields = true ->
  TU.uniform_fields kn ninds npars refs
    (abstract_declarations kn ninds u #|refs| fields) =
  PU.uniform_fields kn ninds npars refs fields.
Proof.
  induction fields as [|[na [value|] A sd] fields ih] in refs |- *;
    cbn [forallb abstract_declarations trans_decl TemplateBasicAst.map_decl
      PU.uniform_fields TU.uniform_fields]; intro positive; [reflexivity| |].
  - apply ih. exact positive.
  - apply andb_true_iff in positive as [field fields_positive].
    rw (uniform_field_abstract _ _ _ _ _ _ field).
    cbn. f_equal. apply ih. exact fields_positive.
Qed.

(** Erasure preserves the parameter-reference table used when counting uniform parameters. *)
Lemma parameter_references_trans params next refs :
  TU.parameter_references (trans_local params) next refs =
  PU.parameter_references params next refs.
Proof.
  induction params as [|[na [value|] A sd] params ih] in next, refs |- *;
    cbn [trans_local map trans_decl TU.parameter_references PU.parameter_references];
    cbn; auto.
Qed.

(** For positive constructor fields, erasure preserves the constructor's uniform-parameter bound. *)
Lemma constructor_uniform_fields_trans kn ninds npars nparams u refs ctor
    (size : #|refs| = nparams)
    (positive : forallb (fun d => match d.(decl_body) with
      | None => positive_argument kn ninds d.(decl_type)
      | Some _ => true end) ctor.(cstr_args) = true) :
  TU.uniform_fields kn ninds npars refs
    (List.rev (Ast.Env.cstr_args (trans_constructor_body kn ninds nparams u ctor))) =
  PU.uniform_fields kn ninds npars refs (List.rev ctor.(cstr_args)).
Proof.
  unfold trans_constructor_body. cbn [Ast.Env.cstr_args].
  rw abstract_block_context_rev -size.
  apply uniform_fields_abstract. now rw forallb_rev.
Qed.

(** The fold combining constructor uniformity bounds agrees on translated constructors. *)
Lemma constructor_uniform_fold_trans kn ninds npars nparams u refs ctors initial
    (size : #|refs| = nparams)
    (positive : forall ctor, In ctor ctors ->
      forallb (fun d => match d.(decl_body) with
        | None => positive_argument kn ninds d.(decl_type)
        | Some _ => true end) ctor.(cstr_args) = true) :
  fold_left (fun count ctor => Nat.min count
    (TU.uniform_fields kn ninds npars refs (List.rev (Ast.Env.cstr_args ctor))))
    (map (trans_constructor_body kn ninds nparams u) ctors) initial =
  fold_left (fun count ctor => Nat.min count
    (PU.uniform_fields kn ninds npars refs (List.rev ctor.(cstr_args)))) ctors initial.
Proof.
  induction ctors as [|ctor ctors ih] in initial, positive |- *; [reflexivity|].
  cbn [map fold_left].
  rw (constructor_uniform_fields_trans _ _ _ _ _ _ _ size (positive ctor (or_introl eq_refl))).
  apply ih. intros c inside. apply positive. now right.
Qed.

(** Transport a left fold across a successful traversal of optional results. *)
Local Lemma fold_left_option_map {A B C} (f : A -> option B)
    (g : C -> B -> C) (h : C -> A -> C) xs ys initial
    (erased : map_option_out (map f xs) = Some ys)
    (same : forall x y, In x xs -> f x = Some y -> forall acc, g acc y = h acc x) :
  fold_left g ys initial = fold_left h xs initial.
Proof.
  induction xs as [|x xs ih] in ys, initial, erased, same |- *.
  - cbn in erased. injection erased as <-. reflexivity.
  - cbn in erased. destruct (f x) as [y|] eqn:head; [|discriminate].
    destruct (map_option_out (map f xs)) as [tail|] eqn:rest; [|discriminate].
    injection erased as <-. cbn [fold_left].
    rw (same x y (or_introl eq_refl) head).
    apply ih; [reflexivity|]. intros a b inside found acc.
    apply same; [now right|exact found].
Qed.

(** PCUIC and Template compute the same uniform-parameter count for a formed, translated block. *)
Lemma count_uniform_parameters_trans {cf : checker_flags} {gc : GuardChecker}
    Σ kn mib raw
    (wellformed : on_inductive (lift_typing typing) Σ kn mib)
    (erased : trans_minductive_body kn mib = Some raw) :
  TU.count_uniform_parameters kn raw = PU.count_uniform_parameters kn mib.
Proof.
  pose proof (lengths := TemplateConversionBlock.template_translated_block_length _ _ _ erased).
  unfold trans_minductive_body in erased.
  destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  injection erased as <-. cbn in lengths.
  unfold TU.count_uniform_parameters, PU.count_uniform_parameters.
  cbn [Ast.Env.ind_params Ast.Env.ind_bodies Ast.Env.ind_npars].
  rw lengths.
  assert (params : List.rev (trans_local mib.(ind_params)) = trans_local (List.rev mib.(ind_params)))
    by (symmetry; apply map_rev).
  rw params parameter_references_trans.
  eapply fold_left_option_map; [exact translated|].
  intros body rawbody inside translated_body count.
  unfold trans_one_ind_body in translated_body.
  destruct (ind_kelim body) as [kelim|]; [|discriminate].
  injection translated_body as <-. cbn [Ast.Env.ind_ctors].
  apply constructor_uniform_fold_trans.
  - rw parameter_references_length List.length_rev. cbn. lia.
  - intros ctor inside_ctor.
    destruct (In_nth_error _ _ inside) as [i selected].
    destruct (In_nth_error _ _ inside_ctor) as [j selected_ctor].
    exact (local_constructor_fields_positive _ _ _ wellformed i body j ctor selected selected_ctor).
Qed.

(** A successful block translation supplies the corresponding translated component at each valid index. *)
Lemma translated_body_some kn mib raw i body
    (erased : trans_minductive_body kn mib = Some raw)
    (selected : nth_error mib.(ind_bodies) i = Some body) :
  exists rawbody, nth_error raw.(Ast.Env.ind_bodies) i = Some rawbody /\
    trans_one_ind_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
      (Instance.of_level_instance (abstract_instance mib.(ind_universes))) body = Some rawbody.
Proof.
  unfold trans_minductive_body in erased.
  destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  injection erased as <-.
  destruct (TemplateConversionEnvironment.template_translated_nth _ _ _ _ _ translated selected)
    as [rawbody [found one]].
  exists rawbody. split; assumption.
Qed.

(** Completed elimination permissions suffice to erase a mutual block. *)
Lemma trans_minductive_body_completed kn mib :
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  ∑ raw, trans_minductive_body kn mib = Some raw.
Proof.
  intro completed. unfold trans_minductive_body.
  assert (translated : forall bodies,
    All (fun component => component.(ind_kelim) <> None) bodies ->
    ∑ raws, map_option_out (map (trans_one_ind_body kn #|mib.(ind_bodies)|
      #|mib.(ind_params)|
      (Instance.of_level_instance (abstract_instance mib.(ind_universes))))
      bodies) = Some raws).
  { intros bodies completed'. induction completed' as [|body bodies complete completed' ih].
    - exists []. reflexivity.
    - destruct (ind_kelim body) as [kelim|] eqn:permission.
      2: { exfalso. exact (complete eq_refl). }
      destruct ih
        as [raws translated].
      cbn [map map_option_out trans_one_ind_body].
      rw translated. unfold trans_one_ind_body. rw permission. eexists. reflexivity. }
  destruct (translated _ completed) as [bodies erased]. rw erased.
  eexists. reflexivity.
Qed.

(** Translation preserves the number of constructors preceding a mutual component. *)
Lemma translated_constructor_prefix_count kn mib raw n :
  trans_minductive_body kn mib = Some raw ->
  fold_left (fun count body => count + #|body.(Ast.Env.ind_ctors)|)
    (firstn n raw.(Ast.Env.ind_bodies)) 0 =
  fold_left (fun count body => count + #|body.(ind_ctors)|)
    (firstn n mib.(ind_bodies)) 0.
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  intros [= <-]. cbn.
  remember #|mib.(ind_bodies)| as ninds in translated. clear Heqninds.
  generalize 0 as initial.
  induction (ind_bodies mib) as [|body rest ih] in n, bodies, translated |- *;
    intros initial; destruct n; cbn; try reflexivity.
  - cbn in translated. injection translated as <-. reflexivity.
  - cbn in translated.
    destruct (trans_one_ind_body _ _ _ _ body) as [rawbody|] eqn:one; [|discriminate].
    destruct (map_option_out _) as [tail|] eqn:remaining; [|discriminate].
    injection translated as <-. cbn.
    assert (count : #|rawbody.(Ast.Env.ind_ctors)| = #|body.(ind_ctors)|).
    { unfold trans_one_ind_body in one.
      destruct body.(ind_kelim); [|discriminate]. injection one as <-. cbn.
      apply length_map. }
    rw count. apply ih. reflexivity.
Qed.

(** Erasing a block preserves the ordered list of constructor methods. *)
Lemma trans_constructors kn mib raw
    (erased : trans_minductive_body kn mib = Some raw) :
  T.constructors raw = map (fun '(i, j, ctor) =>
    (i, j, trans_constructor_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
      (Instance.of_level_instance (abstract_instance mib.(ind_universes))) ctor))
    (P.constructors mib).
Proof.
  unfold trans_minductive_body in erased.
  destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  injection erased as <-.
  unfold P.constructors, T.constructors. cbn [Ast.Env.ind_bodies].
  assert (map_concat : forall (f : (nat * nat * constructor_body) ->
      (nat * nat * Ast.Env.constructor_body)) xs,
    map f (concat xs) = concat (map (map f) xs)).
  { intros f xs. induction xs; cbn; [reflexivity|]. now rw map_app IHxs. }
  rw map_concat map_mapi. f_equal.
  eapply mapi_option_map; [exact translated|].
  intros i body rawbody one.
  unfold trans_one_ind_body in one.
  destruct (ind_kelim body) as [kelim|]; [|discriminate].
  injection one as <-. cbn [Ast.Env.ind_ctors].
  rw mapi_map map_mapi. apply mapi_ext. intros j ctor. reflexivity.
Qed.

(** Local formation supplies the positivity required by every method. *)
Lemma constructors_fields_positive {cf : checker_flags} {gc : GuardChecker}
    Σ kn mib (formed : on_inductive (lift_typing typing) Σ kn mib)
    i j ctor (inside : In (i, j, ctor) (P.constructors mib)) :
  forallb (fun d => match d.(decl_body) with
    | None => positive_argument kn #|mib.(ind_bodies)| d.(decl_type)
    | Some _ => true end) ctor.(cstr_args) = true.
Proof.
  unfold P.constructors in inside.
  apply in_concat in inside as [entries [entries_in constructor_in]].
  apply In_nth_error in entries_in as [component entries_at].
  rw nth_error_mapi in entries_at.
  destruct (nth_error mib.(ind_bodies) component) as [body|] eqn:body_at;
    [|discriminate].
  injection entries_at as <-.
  apply In_nth_error in constructor_in as [constructor constructor_at].
  rw nth_error_mapi in constructor_at.
  destruct (nth_error body.(ind_ctors) constructor) as [source|] eqn:source_at;
    [|discriminate].
  injection constructor_at as <- <- <-.
  exact (local_constructor_fields_positive _ _ _ formed _ _ _ _ body_at source_at).
Qed.

End Declarations.
Import Declarations.

(** Recursive field detection and the corresponding hypotheses and calls. *)
Module RecursiveArguments.

(** Lifting variables preserves the syntactic positivity test for a constructor field. *)
Lemma positive_argument_lift kn ninds t n k :
  positive_argument kn ninds (lift n k t) = positive_argument kn ninds t.
Proof.
  induction t using term_forall_list_ind in n, k |- *;
    cbn [lift positive_argument];
    rw ?no_ind_occ_lift; try reflexivity.
  all: match goal with
    | |- (if no_ind_occ _ ?lhs then _ else _) =
         (if no_ind_occ _ ?rhs then _ else _) =>
      rw (no_ind_occ_lift kn rhs n k)
    end; try reflexivity.
  - rw IHt2. reflexivity.
  - rw IHt3. reflexivity.
  - rw forallb_map.
    destruct (no_ind_occ kn (tInd i u args)); [reflexivity|].
    f_equal. apply forallb_ext. intro t. apply no_ind_occ_lift.
  - now rw IHt.
  - now rw IHt2.
Qed.

(** Universe instantiation preserves the syntactic positivity test for a field. *)
Lemma positive_argument_instance kn ninds t u :
  positive_argument kn ninds (subst_instance u t) = positive_argument kn ninds t.
Proof.
  change (positive_argument kn ninds (PCUICAst.subst_instance_constr u t) = positive_argument kn ninds t).
  induction t using term_forall_list_ind;
    cbn [subst_instance subst_instance_constr positive_argument];
    rw ?no_ind_occ_subst_instance; try reflexivity.
  all: match goal with
    | |- (if no_ind_occ _ ?lhs then _ else _) =
         (if no_ind_occ _ ?rhs then _ else _) =>
      rw (no_ind_occ_subst_instance kn rhs u)
    end; try reflexivity.
  - rw IHt2. reflexivity.
  - rw IHt3. reflexivity.
  - rw forallb_map.
    destruct (no_ind_occ kn (tInd i u0 args)); [reflexivity|].
    f_equal. apply forallb_ext. intro t. apply no_ind_occ_subst_instance.
  - now rw IHt.
  - now rw IHt2.
Qed.

(** Relocating field variables preserves their syntactic positivity verdict. *)
Lemma positive_argument_relocate kn ninds t positions depth :
  positive_argument kn ninds t = true ->
  positive_argument kn ninds (P.relocate_fields positions depth t) = true.
Proof.
  intro positive. unfold P.relocate_fields.
  apply positive_argument_subst.
  - rw forallb_map. apply forallb_forall. intros i inside. reflexivity.
  - now rw positive_argument_lift.
Qed.

(** Appending arguments preserves the head inspected by the Template generator. *)
Lemma template_app_head_mkApps f args :
  (TU.decompose_cast_application (Ast.mkApps f args)).1 =
  (TU.decompose_cast_application f).1.
Proof. rw cast_application_mkApps. now destruct TU.decompose_cast_application. Qed.

(** Erasure of a nonrecursive term cannot expose the current block as its application head. *)
Lemma trans_recursive_head_absent kn t :
  no_ind_occ kn t = true ->
  match (TU.decompose_cast_application (trans t)).1 with
  | Ast.tInd ind _ => eqb kn ind.(inductive_mind)
  | _ => false
  end = false.
Proof.
  induction t using term_forall_list_ind;
    cbn [no_ind_occ trans]; intro absent; try reflexivity;
    try solve [eapply IHt; eassumption | eapply IHt2; eassumption].
  - rw template_app_head_mkApps. apply IHt3.
    now apply andb_true_iff in absent as [absent _].
  - rw template_app_head_mkApps. cbn.
    apply andb_true_iff in absent as [different _].
    now apply negb_true_iff in different.
  - rw template_app_head_mkApps. reflexivity.
  - destruct p as [tag []]; reflexivity.
Qed.

(** Peeling a positive field's product/let telescope leaves a positive terminal type. *)
Lemma positive_argument_decompose kn ninds t s :
  positive_argument kn ninds t = true ->
  let '(_, head, _) := PCUICAnnotatedTerm.decompose_prod_decls t s in
  positive_argument kn ninds head = true.
Proof.
  induction t using term_forall_list_ind in s |- *;
    cbn [PCUICAnnotatedTerm.decompose_prod_decls]; intro positive; try exact positive.
  - assert (body : positive_argument kn ninds t2 = true).
    { cbn [positive_argument] in positive.
      destruct (no_ind_occ kn (tProd n sA sB t1 t2)) eqn:absent.
      - apply positive_argument_absent.
        cbn [no_ind_occ] in absent.
        now apply andb_true_iff in absent as [_ absent].
      - now apply andb_true_iff in positive as [_ positive]. }
    specialize (IHt2 sB body).
    destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[ctx head] r]. exact IHt2.
  - assert (body : positive_argument kn ninds t3 = true).
    { cbn [positive_argument] in positive.
      destruct (no_ind_occ kn (tLetIn n sB t1 t2 t3 t4)) eqn:absent.
      - apply positive_argument_absent.
        cbn [no_ind_occ] in absent.
        now apply andb_true_iff in absent as [_ absent].
      - now apply andb_true_iff in positive as [_ positive]. }
    specialize (IHt3 s body).
    destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[ctx head] r]. exact IHt3.
  - apply IHt. cbn [positive_argument no_ind_occ] in positive.
    destruct (no_ind_occ kn t) eqn:absent; [now apply positive_argument_absent|exact positive].
Qed.

(** A telescope without arity lifts has a terminal head without an arity lift. *)
Lemma decompose_type_spine_head t s :
  type_spine_without_arity_lifts t ->
  let '(_, head, _) := PCUICAnnotatedTerm.decompose_prod_decls t s in
  match head with tUp _ _ _ | tUpA _ _ _ => False | _ => True end.
Proof.
  induction t using term_forall_list_ind in s |- *;
    cbn [PCUICAnnotatedTerm.decompose_prod_decls type_spine_without_arity_lifts]; intro valid;
    try exact I; try contradiction.
  - specialize (IHt2 sB valid). now destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[ctx
    head] r].
  - specialize (IHt3 s valid). now destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[ctx head] r].
  - now apply IHt.
Qed.

(** The terminal type of a positive, lift-free field is either an inductive application
    or contains no occurrence of the current block. *)
Lemma positive_argument_terminal kn ninds t s locals head r :
  PCUICAnnotatedTerm.decompose_prod_decls t s = (locals, head, r) ->
  type_spine_without_arity_lifts t ->
  positive_argument kn ninds t = true ->
  match head with tInd _ _ _ => True | _ => no_ind_occ kn head = true end.
Proof.
  intros decomposed valid positive.
  pose proof (decompose_type_spine_head t s valid) as unlifted.
  rw decomposed in unlifted.
  pose proof (positive_argument_decompose kn ninds t s positive) as head_positive.
  pose proof (decompose_prod_decls_head t s) as terminal.
  rw decomposed in head_positive, terminal. destruct terminal as [product letin].
  destruct head; try exact I; cbn in product, letin; try discriminate; try contradiction;
    cbn [positive_argument] in head_positive;
    match goal with
    | |- no_ind_occ _ ?t = true =>
      destruct (no_ind_occ kn t); [reflexivity|discriminate]
    end.
Qed.

(** A generated recursive hypothesis erases to its Template counterpart for a
    positive field whose telescope spine has no arity lifts. *)
Lemma trans_make_rec_call_hyp kn mib raw s nuniform Γ offset position t sd hyp :
  #|raw.(Ast.Env.ind_bodies)| = #|mib.(ind_bodies)| ->
  raw.(Ast.Env.ind_npars) = mib.(ind_npars) ->
  type_spine_without_arity_lifts t ->
  positive_argument kn #|mib.(ind_bodies)| t = true ->
  P.make_rec_call_hyp kn mib s nuniform Γ offset position t sd = Some hyp ->
  T.make_rec_call_hyp kn raw nuniform offset position (trans t) =
    Some (option_map (fun h => trans h.1) hyp).
Proof.
  intros length npars valid positive generated.
  pose proof (trans_decompose_prod_decls t sd valid) as decomposed_trans.
  destruct (PCUICAnnotatedTerm.decompose_prod_decls t sd) as [[locals head] r] eqn:decomposed.
  cbn in decomposed_trans.
  unfold T.make_rec_call_hyp. rw decomposed_trans.
  unfold P.make_rec_call_hyp, P.recursive_field_view in generated. rw decomposed in generated.
  pose proof (positive_argument_terminal kn #|mib.(ind_bodies)| t sd
    locals head r decomposed valid positive) as terminal.
  destruct head; try (cbn in generated; injection generated as <-;
    pose proof (trans_recursive_head_absent kn _ terminal) as absent;
    destruct (TU.decompose_cast_application (trans _)) as [template_head template_args] eqn:head_args;
    cbn in absent; destruct template_head; try reflexivity; now rw absent).
  - cbn [trans].
    rw (cast_application_mkApps (Ast.tInd ind ui) (map trans args)).
    cbn. rw length npars. unfold trans_local. rw length_map.
    destruct (eqb kn ind.(inductive_mind)) eqn:same; cbn in generated |- *.
    2: { now injection generated as <-. }
    destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected;
      [|discriminate].
    destruct (nth_error raw.(Ast.Env.ind_bodies) ind.(inductive_ind)) as [rawcomponent|] eqn:rawselected.
    2: { apply nth_error_None in rawselected. rw length in rawselected.
      assert (bound : ind.(inductive_ind) < #|mib.(ind_bodies)|).
      { apply nth_error_Some. rw selected. discriminate. }
      lia. }
    destruct (PCUICAnnotatedTerm.apply_source_rel _ _ _) as [value|] eqn:applied; [|discriminate].
    destruct (P.make_pred _ _ _ _ _) as [result|] eqn:pred; [|discriminate].
    injection generated as <-. cbn [option_map].
    rw trans_close_prods (trans_make_pred _ _ _ _ _ _ pred).
    rw (trans_apply_source_rel _ _ _ _ applied).
    rw !map_skipn -!firstn_map trans_context_arguments.
    unfold trans_local. reflexivity.
Qed.

(** Erasure preserves the recursive call generated for a positive field with a lift-free spine. *)
Lemma trans_make_rec_call_proof kn mib raw nuniform Γ shared_args offset position t sd call :
  #|raw.(Ast.Env.ind_bodies)| = #|mib.(ind_bodies)| ->
  raw.(Ast.Env.ind_npars) = mib.(ind_npars) ->
  type_spine_without_arity_lifts t ->
  positive_argument kn #|mib.(ind_bodies)| t = true ->
  P.make_rec_call_proof kn mib nuniform Γ shared_args offset position t sd = Some call ->
  T.make_rec_call_proof kn raw nuniform (map trans shared_args) offset position (trans t) =
    Some (option_map trans call).
Proof.
  intros length npars valid positive generated.
  pose proof (trans_decompose_prod_decls t sd valid) as decomposed_trans.
  destruct (PCUICAnnotatedTerm.decompose_prod_decls t sd) as [[locals head] r] eqn:decomposed.
  cbn in decomposed_trans.
  unfold T.make_rec_call_proof. rw decomposed_trans.
  unfold P.make_rec_call_proof, P.recursive_field_view in generated. rw decomposed in generated.
  pose proof (positive_argument_terminal kn #|mib.(ind_bodies)| t sd
    locals head r decomposed valid positive) as terminal.
  destruct head; try (cbn in generated; injection generated as <-;
    pose proof (trans_recursive_head_absent kn _ terminal) as absent;
    destruct (TU.decompose_cast_application (trans _)) as [template_head template_args] eqn:head_args;
    cbn in absent; destruct template_head; try reflexivity; now rw absent).
  - cbn [trans].
    rw (cast_application_mkApps (Ast.tInd ind ui) (map trans args)).
    cbn. rw length. unfold trans_local. rw length_map.
    destruct (eqb kn ind.(inductive_mind)) eqn:same; cbn in generated |- *.
    2: { now injection generated as <-. }
    destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected;
      [|discriminate].
    destruct (nth_error raw.(Ast.Env.ind_bodies) ind.(inductive_ind)) as [rawcomponent|] eqn:rawselected.
    2: { apply nth_error_None in rawselected. rw length in rawselected.
      assert (bound : ind.(inductive_ind) < #|mib.(ind_bodies)|).
      { apply nth_error_Some. rw selected. discriminate. }
      lia. }
    destruct (PCUICAnnotatedTerm.apply_source_rel _ _ _) as [value|] eqn:applied; [|discriminate].
    destruct (PCUICAnnotatedTerm.apply_rel _ _ _) as [result|] eqn:applied_call; [|discriminate].
    injection generated as <-. cbn [option_map].
    rw trans_close_lambdas (trans_apply_rel _ _ _ _ applied_call).
    rw !map_app map_skipn !map_map. cbn [map].
    have lifted : map (fun x => trans (lift0 #|locals| x)) shared_args =
      map (fun x => Ast.lift0 #|locals| (trans x)) shared_args.
    { apply map_ext. intro x. apply trans_lift. }
    rw lifted.
    rw (trans_apply_source_rel _ _ _ _ applied) trans_context_arguments.
    unfold trans_local. reflexivity.
Qed.

(** Expose one traversal step through the shared IH insertion interface. *)
Lemma template_make_args_and_rec_calls_cons kn mib s nup offset arg args ctx positions :
  T.make_args_and_rec_calls kn mib s nup offset (arg :: args) ctx positions =
  let arg := TemplateBasicAst.map_decl (T.relocate_fields positions #|ctx|) arg in
  let positions := 0 :: map S positions in
  let next := match arg.(TemplateBasicAst.decl_body) with
    | Some _ => Some None
    | None => T.make_rec_call_hyp kn mib nup (offset + S #|ctx|) 0 (Ast.lift0 1
      arg.(TemplateBasicAst.decl_type))
    end in
  match next with
  | None => None
  | Some None => T.make_args_and_rec_calls kn mib s nup offset args
      (arg :: ctx) positions
  | Some (Some hyp) => T.make_args_and_rec_calls kn mib s nup offset args
      (Ast.Env.vass (mkBindAnn nAnon (relevance_of_sort s)) hyp :: arg :: ctx)
      (map S positions)
  end.
Proof.
  unfold T.make_args_and_rec_calls at 1.
  cbn [map T.interleave_induction_hypotheses].
  rw Nat.sub_0_r.
  destruct (TemplateBasicAst.decl_body arg); cbn [TemplateBasicAst.map_decl TemplateBasicAst.decl_body
    option_map]; [reflexivity|].
  destruct (T.make_rec_call_hyp _ _ _ _ _ _) as [[hyp|]|]; reflexivity.
Qed.

(** Translate the traversal inserting induction hypotheses after constructor fields,
    preserving the resulting context and recorded variable indices. *)
Lemma trans_make_args_and_rec_calls kn mib raw s nuniform offset base
    fields ctx positions result result_positions :
  #|raw.(Ast.Env.ind_bodies)| = #|mib.(ind_bodies)| ->
  raw.(Ast.Env.ind_npars) = mib.(ind_npars) ->
  forallb (fun d => match d.(decl_body) with
    | Some _ => true
    | None => positive_argument kn #|mib.(ind_bodies)| d.(decl_type)
    end) fields = true ->
  forallb method_field_type_spineb fields ->
  P.make_args_and_rec_calls kn mib s nuniform offset base fields ctx positions =
    Some (result, result_positions) ->
  T.make_args_and_rec_calls kn raw s nuniform offset
    (trans_local fields) (trans_local ctx) positions =
    Some (trans_local result, result_positions).
Proof.
  intros length npars.
  induction fields as [|[na [value|] A sd] fields ih]
    in ctx, positions, result, result_positions |- *; intros positive valid generated.
  - cbn [P.make_args_and_rec_calls P.interleave_induction_hypotheses] in generated.
    injection generated as <- <-. reflexivity.
  - cbn [forallb method_field_type_spineb decl_body decl_type] in positive, valid.
    rw make_args_and_rec_calls_cons in generated; cbn [map_decl] in generated.
    cbn [trans_local map trans_decl].
    rw template_make_args_and_rec_calls_cons. cbn [TemplateBasicAst.map_decl].
    cbn -[P.relocate_fields T.relocate_fields P.make_rec_call_hyp T.make_rec_call_hyp
      P.make_args_and_rec_calls T.make_args_and_rec_calls] in positive, generated |- *.
    rw length_map -(trans_map_decl _ _ _ (trans_relocate_fields positions #|ctx|)).
    exact (ih _ _ _ _ positive valid generated).
  - cbn [forallb method_field_type_spineb decl_body decl_type] in positive, valid. apply andb_true_iff in
    positive as [field_positive tail_positive].
    rw make_args_and_rec_calls_cons in generated; cbn [map_decl] in generated.
    cbn [trans_local map trans_decl].
    rw template_make_args_and_rec_calls_cons. cbn [TemplateBasicAst.map_decl].
    cbn -[P.relocate_fields T.relocate_fields P.make_rec_call_hyp T.make_rec_call_hyp
      P.make_args_and_rec_calls T.make_args_and_rec_calls] in field_positive, generated |- *.
    rw length_map -(trans_map_decl _ _ _ (trans_relocate_fields positions #|ctx|)).
    rw -trans_relocate_fields -trans_lift.
    destruct (P.make_rec_call_hyp _ _ _ _ _ _ _ _ _) as [hyp|] eqn:recursive;
      [|discriminate].
    apply andb_true_iff in valid as [field_valid tail_valid].
    assert (spine : type_spine_without_arity_lifts (lift0 1 (P.relocate_fields positions #|ctx| A))).
    { apply type_spine_without_arity_liftsb_spec. rw lift_rename relocate_fields_rename.
      now rw !type_spine_without_arity_liftsb_rename. }
    pose proof (trans_make_rec_call_hyp kn mib raw s nuniform _ _ _
      (lift0 1 (P.relocate_fields positions #|ctx| A)) sd hyp
      length npars spine ltac:(rw positive_argument_lift;
        now apply positive_argument_relocate) recursive) as recursive_trans.
    rw recursive_trans.
    destruct hyp as [[hyp hyp_sort]|]; cbn [option_map];
      exact (ih _ _ _ _ tail_positive tail_valid generated).
Qed.

(** Erasure preserves the branch argument list with recursive calls interleaved after their fields. *)
Lemma trans_compute_args_fix kn mib raw nuniform Γ shared_args offset fields values :
  #|raw.(Ast.Env.ind_bodies)| = #|mib.(ind_bodies)| ->
  raw.(Ast.Env.ind_npars) = mib.(ind_npars) ->
  forallb (fun e => match e.2.(decl_body) with
    | Some _ => true
    | None => positive_argument kn #|mib.(ind_bodies)| e.2.(decl_type)
    end) fields = true ->
  forallb (fun e => method_field_type_spineb e.2) fields ->
  P.compute_args_fix kn mib nuniform Γ shared_args offset fields = Some values ->
  T.compute_args_fix kn raw nuniform (map trans shared_args) offset
    (map (fun e => (e.1, trans_decl e.2)) fields) = Some (map trans values).
Proof.
  intros length npars.
  induction fields as [|[i [na [value|] A sd]] fields ih]
    in values |- *; intros positive valid generated.
  - cbn in generated. injection generated as <-. reflexivity.
  - cbn [forallb fst snd decl_body decl_type method_field_type_spineb] in positive, valid.
    cbn [P.compute_args_fix decl_body decl_type decl_sort] in generated.
    cbn [map T.compute_args_fix trans_decl fst snd decl_body decl_type TemplateBasicAst.decl_body].
    destruct (P.compute_args_fix _ _ _ _ _ _ fields) as [rest|] eqn:rest_generated;
      [|discriminate].
    rw (ih _ positive valid eq_refl). now injection generated as <-.
  - cbn [forallb fst snd decl_body decl_type method_field_type_spineb] in positive, valid. apply
    andb_true_iff in positive as [field_positive tail_positive].
    cbn [P.compute_args_fix decl_body decl_type decl_sort] in generated.
    cbn [map T.compute_args_fix trans_decl fst snd decl_body decl_type TemplateBasicAst.decl_body].
    destruct (P.compute_args_fix _ _ _ _ _ _ fields) as [rest|] eqn:rest_generated;
      [|discriminate].
    apply andb_true_iff in valid as [field_valid tail_valid].
    rw (ih _ tail_positive tail_valid eq_refl).
    destruct (P.make_rec_call_proof _ _ _ _ _ _ _ _ _) as [call|] eqn:recursive;
      [|discriminate].
    rw -trans_lift.
    assert (spine : type_spine_without_arity_lifts (lift0 (S i) A)).
    { apply type_spine_without_arity_liftsb_spec. now rw lift_rename type_spine_without_arity_liftsb_rename. }
    rw (trans_make_rec_call_proof kn mib raw nuniform Γ shared_args offset i
      (lift0 (S i) A) sd call length npars spine ltac:(now rw positive_argument_lift) recursive).
    injection generated as <-. destruct call; reflexivity.
Qed.

(** Lifting a field context preserves positivity of all assumption types. *)
Lemma positive_fields_lift kn ninds fields n k :
  forallb (fun d => match d.(decl_body) with
    | Some _ => true | None => positive_argument kn ninds d.(decl_type) end)
    (PCUICEnvironment.lift_context n k fields) =
  forallb (fun d => match d.(decl_body) with
    | Some _ => true | None => positive_argument kn ninds d.(decl_type) end) fields.
Proof.
  rw !lift_context_indexed. etransitivity.
  - apply (All_Forall.forallb_mapi _ (fun _ d => d) _
      (fun d : context_decl => match d.(decl_body) with
        | Some _ => true | None => positive_argument kn ninds d.(decl_type) end) fields).
    intros i [na [value|] ty sd] found; cbn; [reflexivity|].
    apply positive_argument_lift.
  - rw mapi_cst_map map_id. reflexivity.
Qed.

(** Universe instantiation preserves positivity of all field assumption types. *)
Lemma positive_fields_instance kn ninds fields u :
  forallb (fun d => match d.(decl_body) with
    | Some _ => true | None => positive_argument kn ninds d.(decl_type) end)
    (subst_instance u fields) =
  forallb (fun d => match d.(decl_body) with
    | Some _ => true | None => positive_argument kn ninds d.(decl_type) end) fields.
Proof.
  change (forallb (fun d : context_decl => match d.(decl_body) with
    | Some _ => true | None => positive_argument kn ninds d.(decl_type) end)
    (map (map_decl_su (subst_instance u) (subst_instance u)) fields) =
    forallb (fun d : context_decl => match d.(decl_body) with
      | Some _ => true | None => positive_argument kn ninds d.(decl_type) end) fields).
  rw forallb_map. apply forallb_ext.
  intros [na [value|] ty sd]; cbn; [reflexivity|].
  apply positive_argument_instance.
Qed.

(** Lifting a field context preserves the absence of arity lifts on method-field spines. *)
Lemma method_field_type_spines_lift fields n k :
  forallb method_field_type_spineb (PCUICEnvironment.lift_context n k fields) =
  forallb method_field_type_spineb fields.
Proof.
  rw lift_context_indexed. etransitivity.
  - apply (All_Forall.forallb_mapi _ (fun _ d => d) _ method_field_type_spineb fields).
    intros i [na [b|] A sd] found; cbn [map_decl method_field_type_spineb decl_body decl_type];
      [reflexivity|].
    change (type_spine_without_arity_liftsb (lift n (k + #|fields| - S i) A) =
      type_spine_without_arity_liftsb A).
    now rw lift_rename type_spine_without_arity_liftsb_rename.
  - now rw mapi_cst_map map_id.
Qed.

(** Universe instantiation preserves the method-field spine test. *)
Lemma method_field_type_spines_instance fields u :
  forallb method_field_type_spineb (subst_instance u fields) = forallb method_field_type_spineb fields.
Proof.
  change (forallb method_field_type_spineb (map (map_decl_su (subst_instance u) (subst_instance u)) fields) =
    forallb method_field_type_spineb fields).
  rw forallb_map. apply forallb_ext. intros [na [b|] A sd]; cbn [map_decl_su method_field_type_spineb
    decl_body decl_type].
  - reflexivity.
  - apply type_spine_without_arity_liftsb_instance.
Qed.

End RecursiveArguments.
Import RecursiveArguments.

(** Correspondence of motives, constructor methods and return types. *)
Module Types.

(** Erasure preserves the generated motive telescope and its application spine. *)
Lemma trans_make_type_pred kn u component ind raw s uparams nuparams extra
    (indices : Ast.Env.ind_indices raw = trans_local ind.(ind_indices))
    (relevance : Ast.Env.ind_relevance raw = ind.(ind_relevance)) :
  trans (P.make_type_pred kn u component ind s uparams nuparams extra).1 =
  T.make_type_pred kn u component raw s
    (trans_local uparams) (trans_local nuparams) extra.
Proof.
  unfold P.make_type_pred, T.make_type_pred.
  rw trans_close_prods trans_local_assumption.
  assert (trans_app : forall Γ Δ, trans_local (Γ ++ Δ) =
      trans_local Γ ++ trans_local Δ) by (intros; apply map_app).
  rw trans_app.
  rw trans_make_ind !trans_lift_context.
  unfold P.get_indices, T.get_indices.
  rw trans_local_subst_instance indices relevance.
  unfold T.close_prods. cbn [fold_left]. rw fold_left_app.
  unfold trans_local. now rw !length_map.
Qed.

(** Erasure preserves non-uniform parameters, indices and the scrutinee binder. *)
Lemma trans_make_return_context kn u component ind raw uparams nuparams extra
    (indices : Ast.Env.ind_indices raw = trans_local ind.(ind_indices))
    (relevance : Ast.Env.ind_relevance raw = ind.(ind_relevance)) :
  trans_local (P.make_return_context kn u component ind uparams nuparams extra) =
  T.make_return_context kn u component raw (trans_local uparams)
    (trans_local nuparams) extra.
Proof.
  unfold P.make_return_context, T.make_return_context.
  rw trans_local_assumption trans_make_ind.
  assert (trans_app : forall Γ Δ, trans_local (Γ ++ Δ) =
      trans_local Γ ++ trans_local Δ) by (intros; apply map_app).
  rw trans_app !trans_lift_context.
  unfold P.get_indices, T.get_indices.
  rw indices relevance trans_local_subst_instance.
  unfold trans_local. now rw length_map.
Qed.

(** A successfully annotated return type erases to the Template motive application. *)
Lemma trans_make_return_type kn u component ind raw s uparams nuparams
    ninds nctors outer out
    (indices : Ast.Env.ind_indices raw = trans_local ind.(ind_indices))
    (relevance : Ast.Env.ind_relevance raw = ind.(ind_relevance)) :
  P.make_return_type kn u component ind s uparams nuparams ninds nctors outer = Some out ->
  trans out.1 = T.make_return_type kn u component raw
    (trans_local uparams) (trans_local nuparams) ninds nctors.
Proof.
  unfold P.make_return_type.
  destruct (P.make_pred _ _ _ _ _) as [result|] eqn:applied; [|discriminate].
  intros [= <-]. rw trans_close_prods.
  rw (trans_make_return_context _ _ _ _ _ _ _ _ indices relevance).
  rw (trans_make_pred _ _ _ _ _ _ applied) !trans_context_arguments.
  unfold T.make_return_type, P.get_indices, T.get_indices.
  rw trans_local_subst_instance indices.
  unfold trans_local. now rw !length_map.
Qed.

(** Erasure preserves the ordered context of motives for the mutual block. *)
Lemma trans_make_pred_context kn u mib raw s uparams nuparams
    (erased : trans_minductive_body kn mib = Some raw) :
  trans_local (P.make_pred_context kn u mib s uparams nuparams) =
  T.make_pred_context kn u raw s (trans_local uparams) (trans_local nuparams).
Proof.
  unfold trans_minductive_body in erased.
  destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  injection erased as <-.
  unfold P.make_pred_context, T.make_pred_context.
  unfold trans_local at 1. rw map_rev map_mapi. f_equal.
  symmetry. eapply mapi_option_map; [exact translated|].
  intros i body rawbody one.
  unfold trans_decl. cbn.
  unfold Ast.Env.vass. f_equal. symmetry. apply trans_make_type_pred.
  - exact (TemplateConversionCase.template_translated_indices _ _ _ _ _ _ one).
  - exact (TemplateConversionCase.template_translated_relevance _ _ _ _ _ _ one).
Qed.

(** A generated constructor method retains its fields and induction hypotheses. *)
Lemma trans_make_type_ctor
    kn u mib raw s component constructor ctor uparams nuparams previous outer out
    (erased : trans_minductive_body kn mib = Some raw)
    (instance_identity : subst_instance u (abstract_ind_instance mib) = u)
    (positive : forallb (fun d => match d.(decl_body) with
      | None => positive_argument kn #|mib.(ind_bodies)| d.(decl_type)
      | Some _ => true end) ctor.(cstr_args) = true)
    (valid : forallb method_field_type_spineb ctor.(cstr_args)) :
  P.make_type_ctor kn u mib s component constructor ctor uparams nuparams previous outer = Some out ->
  T.make_type_ctor kn u raw s component constructor
    (trans_constructor_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
      (Instance.of_level_instance (abstract_instance mib.(ind_universes))) ctor)
    (trans_local uparams) (trans_local nuparams) previous = Some (trans out.1).
Proof.
  pose proof (lengths := TemplateConversionBlock.template_translated_block_length _ _ _ erased).
  assert (npars : raw.(Ast.Env.ind_npars) = mib.(ind_npars)).
  { unfold trans_minductive_body in erased.
    destruct (map_option_out _) as [bodies|]; [|discriminate].
    injection erased as <-. reflexivity. }
  unfold P.make_type_ctor, P.make_eliminator_method, P.close_method, T.make_type_ctor.
  rw (trans_get_args _ _ _ _ _ erased instance_identity).
  cbn [P.get_args]. rw lengths !trans_local_length.
  rw -trans_lift_context -trans_context_arguments.
  assert (positive' : forallb (fun d => match d.(decl_body) with
      | None => positive_argument kn #|mib.(ind_bodies)| d.(decl_type)
      | Some _ => true end)
    (List.rev (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + previous) #|nuparams|
      (subst_instance u ctor.(cstr_args)))) = true).
  { rw forallb_rev. rw !lift_context_indexed.
    apply All_forallb. apply All_mapi.
    apply forallb_All in positive.
    assert (positive_inst : All (fun d => match d.(decl_body) with
      | Some _ => true | None => positive_argument kn #|mib.(ind_bodies)| d.(decl_type) end)
      (subst_instance u ctor.(cstr_args))).
    { apply All_map. eapply All_impl; [exact positive|].
      intros [na [b|] A sd] accepted; cbn; [reflexivity|].
      rw positive_argument_instance. exact accepted. }
    eapply All_Alli; [exact positive_inst|].
    intros i [na [b|] A sd] accepted; cbn; [reflexivity|].
    rw positive_argument_lift. exact accepted. }
  assert (valid' : forallb method_field_type_spineb
    (List.rev (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + previous) #|nuparams|
      (subst_instance u ctor.(cstr_args))))).
  { now rw forallb_rev method_field_type_spines_lift method_field_type_spines_instance. }
  destruct (P.make_args_and_rec_calls _ _ _ _ _ _ _ _ _) as [[fields positions]|]
    eqn:walk; [|discriminate].
  pose proof (same := trans_make_args_and_rec_calls kn mib raw s
    #|PCUICAnnotatedTerm.context_arguments uparams 0| (#|nuparams| + previous)
    (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + previous) 0 nuparams ++ outer)
    (List.rev (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + previous) #|nuparams|
      (subst_instance u ctor.(cstr_args)))) [] [] fields positions
    lengths npars positive' valid' walk).
  change (trans_local []) with (@nil Ast.Env.context_decl) in same.
  assert (trans_rev : forall ctx, trans_local (List.rev ctx) = List.rev (trans_local ctx))
    by (intro ctx; apply map_rev).
  rw trans_rev in same. rw length_map same.
  destruct (P.make_pred _ _ _ _ _) as [result|] eqn:applied; [|discriminate].
  intros [= <-]. cbn [fst]. rw trans_close_prods.
  rw (trans_make_pred _ _ _ _ _ _ applied).
  unfold T.make_pred. rw !trans_context_arguments.
  cbn [trans]. rw !map_app !trans_context_arguments.
  rw !map_map. rw !trans_local_length.
  assert (values : forall args, map trans
    (List.rev (flat_map (fun di : context_decl * nat =>
      match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
      (combine args positions))) =
    List.rev (flat_map (fun di : Ast.Env.context_decl * nat =>
      match di.1.(TemplateBasicAst.decl_body) with None => [Ast.tRel di.2] | Some _ => [] end)
      (combine (trans_local args) positions))).
  { intro args. rw map_rev. f_equal.
    induction args as [|[na [b|] A sd] args ih] in positions |- *;
      destruct positions; cbn; rw ?map_app ?ih; reflexivity. }
  rw values.
  assert (indices : forall terms, map (fun t => trans
      (P.relocate_fields positions #|fields|
        (lift (#|mib.(ind_bodies)| + previous)
          (#|subst_instance u ctor.(cstr_args)| + #|nuparams|) (subst_instance u t)))) terms =
    map (fun t => T.relocate_fields positions #|fields|
      (Ast.lift (#|mib.(ind_bodies)| + previous)
        (#|subst_instance u ctor.(cstr_args)| + #|nuparams|) (trans (subst_instance u t)))) terms).
  { intro terms. apply map_ext. intro t. rw trans_relocate_fields trans_lift. reflexivity. }
  rw indices.
  assert (trans_app : forall Γ Δ, trans_local (Γ ++ Δ) = trans_local Γ ++ trans_local Δ)
    by (intros; apply map_app).
  rw trans_app trans_lift_context. unfold T.close_prods. rw fold_left_app. reflexivity.
Qed.

(** Constructor methods remain in declaration order during erasure. *)
Lemma trans_make_ctor_context
    kn u mib raw s uparams nuparams preds ctors previous ctx out
    (erased : trans_minductive_body kn mib = Some raw)
    (instance_identity : subst_instance u (abstract_ind_instance mib) = u)
    (positive : forall i j ctor, In (i, j, ctor) ctors ->
      forallb (fun d => match d.(decl_body) with
        | None => positive_argument kn #|mib.(ind_bodies)| d.(decl_type)
        | Some _ => true end) ctor.(cstr_args) = true)
    (valid : forall i j ctor, In (i, j, ctor) ctors -> forallb method_field_type_spineb ctor.(cstr_args)) :
  P.make_ctor_context kn u mib s uparams nuparams preds ctors previous ctx = Some out ->
  T.make_ctor_context kn u raw s (trans_local uparams) (trans_local nuparams)
    (map (fun '(i, j, ctor) =>
      (i, j, trans_constructor_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
        (Instance.of_level_instance (abstract_instance mib.(ind_universes))) ctor)) ctors)
    previous (trans_local ctx) = Some (trans_local out).
Proof.
  induction ctors as [|[[i j] ctor] ctors ih] in previous, ctx, out, positive, valid |- *.
  - rw P.make_ctor_context_nil. cbn [T.make_ctor_context map]. intros [= <-]. reflexivity.
  - rw P.make_ctor_context_cons. cbn [T.make_ctor_context map].
    destruct (P.make_type_ctor _ _ _ _ _ _ _ _ _ _ _) as [ty|] eqn:generated;
      [|discriminate].
    rw (trans_make_type_ctor kn u mib raw s i j ctor uparams nuparams previous
      (ctx ++ preds ++ uparams) ty erased instance_identity
      (positive i j ctor (or_introl eq_refl)) (valid i j ctor (or_introl eq_refl)) generated).
    intro continued.
    exact (ih _ _ _ (fun i j ctor inside => positive i j ctor (or_intror inside)) (fun i j ctor inside =>
      valid i j ctor (or_intror inside)) continued).
Qed.

(** The generated method context erases to its Template counterpart when the
    declaration is formed, inspected field spines have no arity lifts and the
    universe instance fixes the block's abstract instance. *)
Lemma trans_constructor_context {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn u mib raw s uparams nuparams preds out
    (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    (erased : trans_minductive_body kn mib = Some raw)
    (valid : forall i j ctor, In (i, j, ctor) (P.constructors mib) ->
      forallb method_field_type_spineb ctor.(cstr_args))
    (instance_identity : subst_instance u (abstract_ind_instance mib) = u) :
  P.make_ctor_context kn u mib s uparams nuparams preds (P.constructors mib) 0 [] = Some out ->
  T.make_ctor_context kn u raw s (trans_local uparams) (trans_local nuparams)
    (T.constructors raw) 0 [] = Some (trans_local out).
Proof.
  intro generated. rw (trans_constructors _ _ _ erased).
  eapply (trans_make_ctor_context kn u mib raw s uparams nuparams preds
    (P.constructors mib) 0 [] out erased instance_identity); [|exact valid|exact generated].
  intros i j ctor inside. exact (constructors_fields_positive _ _ _ formed i j ctor inside).
Qed.

(** Successful type generation commutes with annotation erasure. The field
    spine premise is shared with the body correspondence proof. *)
Lemma trans_gen_elim_type {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib raw ind u s ty
    (formed : on_inductive (lift_typing typing)
      (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib)
    (erased : trans_minductive_body ind.(inductive_mind) mib = Some raw)
    (valid : forall i j ctor, In (i, j, ctor) (P.constructors mib) ->
      forallb method_field_type_spineb ctor.(cstr_args))
    (instance_identity : subst_instance u (abstract_ind_instance mib) = u) :
  P.gen_elim_type mib ind u s = Some ty ->
  T.gen_elim_type raw ind u s = Some (trans ty).
Proof.
  rw P.gen_elim_type_equation. unfold P.make_shared_context.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected;
    [|discriminate].
  destruct (PU.get_params_sep _ _ _) as [up np] eqn:params.
  destruct (P.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|] eqn:methods;
    [|discriminate].
  destruct (P.make_return_type _ _ _ _ _ _ _ _ _ _) as [result|] eqn:returned;
    [|discriminate].
  intros [= <-].
  destruct (translated_body_some _ _ _ _ _ erased selected)
    as [rawcomponent [raw_selected one]].
  rw T.gen_elim_type_equation. unfold T.make_shared_context.
  rw raw_selected (count_uniform_parameters_trans _ _ _ _ formed erased).
  pose proof (split_params := trans_get_params_sep ind.(inductive_mind) mib raw u
    (PU.count_uniform_parameters ind.(inductive_mind) mib) erased).
  rw params in split_params. rw split_params.
  rw -(trans_make_pred_context _ _ _ _ _ _ _ erased).
  rw (trans_constructor_context Σ _ _ _ _ _ _ _ _ _ formed erased valid instance_identity methods).
  cbn [option_map]. f_equal.
  rw trans_close_prods.
  assert (trans_app : forall Γ Δ, trans_local (Γ ++ Δ) =
      trans_local Γ ++ trans_local Δ) by (intros; apply map_app).
  rw !trans_app.
  rw (trans_make_return_type _ _ _ _ _ _ _ _ _ _ _ _
    (TemplateConversionCase.template_translated_indices _ _ _ _ _ _ one)
    (TemplateConversionCase.template_translated_relevance _ _ _ _ _ _ one) returned).
  unfold trans_local. now rw !length_map.
Qed.

(** The complete optional type result agrees, including an out-of-range
    component. Well-formed source declarations ensure generation succeeds
    whenever the selected component exists. *)
Lemma gen_elim_type_coincide {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) mib raw ind u s
    (wfΣ : wf Σ)
    (declared : declared_minductive Σ ind.(inductive_mind) mib)
    (formed : on_inductive (lift_typing typing)
      (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib)
    (erased : trans_minductive_body ind.(inductive_mind) mib = Some raw)
    (valid : forall i j ctor, In (i, j, ctor) (P.constructors mib) ->
      forallb method_field_type_spineb ctor.(cstr_args))
    (instance_identity : subst_instance u (abstract_ind_instance mib) = u) :
  T.gen_elim_type raw ind u s = option_map trans (P.gen_elim_type mib ind u s).
Proof.
  destruct (Nat.lt_ge_cases ind.(inductive_ind) #|mib.(ind_bodies)|) as [selected|outside].
  - destruct (Generation.eliminator_type_generation_success_with_lets
      Σ mib ind u s wfΣ declared formed selected) as [ty generated].
    rw generated. exact (trans_gen_elim_type Σ mib raw ind u s ty
      formed erased valid instance_identity generated).
  - assert (missing : nth_error mib.(ind_bodies) ind.(inductive_ind) = None).
    { now apply nth_error_None. }
    assert (raw_missing : nth_error raw.(Ast.Env.ind_bodies) ind.(inductive_ind) = None).
    { apply nth_error_None.
      pose proof (TemplateConversionBlock.template_translated_block_length _ _ _ erased).
      lia. }
    rw P.gen_elim_type_equation T.gen_elim_type_equation. unfold P.make_shared_context, T.make_shared_context. now rw missing raw_missing.
Qed.

End Types.
Import Types.

(** Correspondence of cases and assembly of the mutual fixpoint. *)
Module Bodies.

(** Case caches retain exactly the declaration's binder annotations. *)
Lemma predicate_cache_names ind mib component :
  map decl_name (ind_predicate_context ind mib component) =
  mkBindAnn (nNamed component.(ind_name)) component.(ind_relevance) ::
    map decl_name component.(ind_indices).
Proof.
  unfold ind_predicate_context. cbn. f_equal.
  exact (observer_expand_lets_context_names _ _).
Qed.

(** Erasure of the expanded branch context preserves constructor field names. *)
Lemma branch_cache_names ind mib ctor :
  map decl_name (cstr_branch_context ind mib ctor) = map decl_name ctor.(cstr_args).
Proof. exact (observer_expand_lets_context_names _ _). Qed.

(** Erasure preserves the generated case predicate, constructor branches and scrutinee. *)
Lemma trans_make_case {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn u mib raw s i component rawcomponent
    uniform nonuniform nctors shared Γ out
    (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    (selected : nth_error mib.(ind_bodies) i = Some component)
    (valid : forall j ctor, nth_error component.(ind_ctors) j = Some ctor ->
      forallb method_field_type_spineb ctor.(cstr_args))
    (erased : trans_minductive_body kn mib = Some raw)
    (instance_identity : subst_instance u (abstract_ind_instance mib) = u)
    (one : trans_one_ind_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
      (Instance.of_level_instance (abstract_instance mib.(ind_universes))) component = Some rawcomponent) :
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  T.make_case kn u raw s i rawcomponent (trans_local uniform) (trans_local nonuniform) nctors
    (trans_local shared) =
    Some (trans out.(PCUICAnnotatedTerm.annotated_value)).
Proof.
  unfold P.make_case.
  destruct (P.make_pred _ _ _ _ _) as [predret|] eqn:predicate; [|discriminate].
  destruct (map_option_out _) as [branches|] eqn:branches_generated; [|discriminate].
  match goal with |- context [P.make_pred ?ctx ?pos ?params ?indices ?value] =>
    destruct (P.make_pred ctx pos params indices value) as [result|] eqn:result_generated
  end; [|discriminate].
  intros [= <-]. cbn [PCUICAnnotatedTerm.annotated_value trans].
  unfold T.make_case.
  pose proof (lengths := TemplateConversionBlock.template_translated_block_length _ _ _ erased).
  pose proof (parameters := TemplateConversionCase.template_translated_parameters _ _ _ erased).
  assert (npars : raw.(Ast.Env.ind_npars) = mib.(ind_npars)).
  { unfold trans_minductive_body in erased.
    destruct (map_option_out _); [|discriminate]. now injection erased as <-. }
  rw lengths npars (translated_constructor_prefix_count _ _ _ _ erased).
  unfold trans_one_ind_body in one.
  destruct component.(ind_kelim) as [permission|] eqn:completed; [|discriminate].
  injection one as <-.
  cbn [Ast.Env.ind_indices Ast.Env.ind_relevance Ast.Env.ind_name Ast.Env.ind_ctors].
  unfold T.get_indices, P.get_indices in *.
  rw -trans_local_subst_instance.
  rw !trans_local_length.
  rw -!trans_context_arguments.
  rw (trans_make_pred _ _ _ _ _ _ predicate).
  rw !map_app.
  rw predicate_cache_names.
  rw mapi_map.
  match goal with |- context [map_option_out ?xs] =>
    assert (branches_trans : map_option_out xs = Some (map
      (fun b : branch term => {| Ast.bcontext := map decl_name b.(bcontext);
        Ast.bbody := trans b.(bbody) |}) branches))
  end.
  { eapply sequence_options_mapi_related; [exact branches_generated|].
    intros j ctor branch ctor_at generated.
    rw (trans_get_args _ _ _ _ _ erased instance_identity).
    cbn [fst].
    rw -!trans_lift_context !trans_local_length trans_indexed_fields !length_map.
    cbn beta zeta in generated.
    match type of generated with context [P.compute_args_fix ?kn ?mib ?n ?ctx ?args ?offset ?fields] =>
      destruct (P.compute_args_fix kn mib n ctx args offset fields) as [values|] eqn:values_generated
    end; [|discriminate].
    match type of generated with context [PCUICAnnotatedTerm.apply_rel ?ctx ?pos ?args] =>
      destruct (PCUICAnnotatedTerm.apply_rel ctx pos args) as [applied|] eqn:applied_generated
    end; [|discriminate].
    injection generated as <-.
    assert (fields_positive : forallb
      (fun e : nat * context_decl => match e.2.(decl_body) with
        | Some _ => true
        | None => positive_argument kn #|mib.(ind_bodies)| e.2.(decl_type) end)
      (List.rev (mapi (fun i d => (i, d))
        (PCUICEnvironment.lift_context (S #|(subst_instance u component.(ind_indices))|) 0
          (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + nctors)
            #|nonuniform| (P.get_args u ctor).1)))) = true).
    { rw forallb_rev.
      rw (forallb_indexed_fields (fun d : context_decl => match d.(decl_body) with
        | Some _ => true | None => positive_argument kn #|mib.(ind_bodies)| d.(decl_type) end)).
      rw !positive_fields_lift.
      unfold P.get_args. cbn [fst]. rw positive_fields_instance.
      exact (local_constructor_fields_positive _ _ _ formed i component j ctor selected ctor_at). }
    assert (fields_valid : forallb (fun e : nat * context_decl => method_field_type_spineb e.2)
      (List.rev (mapi (fun i d => (i, d))
        (PCUICEnvironment.lift_context (S #|(subst_instance u component.(ind_indices))|) 0
          (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + nctors)
            #|nonuniform| (P.get_args u ctor).1))))).
    { rw forallb_rev forallb_indexed_fields !method_field_type_spines_lift.
      unfold P.get_args. cbn [fst]. rw method_field_type_spines_instance.
      exact (valid j ctor ctor_at). }
    rw !subst_instance_length in values_generated, applied_generated, fields_positive, fields_valid.
    rw -(trans_context_arguments shared) (trans_compute_args_fix _ _ _ _ _ _ _ _ _ lengths npars
      fields_positive fields_valid values_generated).
    cbn [option_map bcontext bbody].
    rw (trans_apply_rel _ _ _ _ applied_generated) map_app.
    rw branch_cache_names.
    rw -trans_context_arguments trans_context_names !context_names_lift.
    change (P.get_args u ctor).1 with (subst_instance u ctor.(cstr_args)).
    rw context_names_instance. reflexivity.
  }
  rw branches_trans. cbn [option_map P.puinst P.pindices trans].
  rw trans_context_names context_names_instance.
  reflexivity.
Qed.

Section BodyAssembly.
Context {cf : checker_flags} {gc : GuardChecker}.
Variable (Σ : global_env_ext) (mib : mutual_inductive_body)
  (raw : Ast.Env.mutual_inductive_body) (ind : inductive) (u : Instance.t) (s : sort).
Let kn := ind.(inductive_mind).
Hypothesis formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib.
Hypothesis erased : trans_minductive_body kn mib = Some raw.
Hypothesis methods_agree : forall up np preds ctors,
  P.make_ctor_context kn u mib s up np preds (P.constructors mib) 0 [] = Some ctors ->
  T.make_ctor_context kn u raw s (trans_local up) (trans_local np)
    (T.constructors raw) 0 [] = Some (trans_local ctors).
Hypothesis cases_agree : forall i component rawcomponent up np nctors shared Γ out,
  nth_error mib.(ind_bodies) i = Some component ->
  trans_one_ind_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
    (Instance.of_level_instance (abstract_instance mib.(ind_universes))) component = Some rawcomponent ->
  P.make_case kn u mib s i component up np nctors shared Γ = Some out ->
  T.make_case kn u raw s i rawcomponent (trans_local up) (trans_local np) nctors (trans_local shared) =
    Some (trans out.(PCUICAnnotatedTerm.annotated_value)).

(** Assemble componentwise type and case correspondence into mutual fixpoint correspondence. *)
Lemma trans_gen_elim_term_stages body :
  P.gen_elim_term mib ind u s = Some body ->
  T.gen_elim_term raw ind u s = Some (trans body).
Proof.
  unfold P.gen_elim_term.
  rw P.gen_elim_block_equation. unfold P.make_shared_context, P.make_body_context.
  fold kn.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [selected|] eqn:selected_at;
    [|discriminate].
  destruct (PU.get_params_sep _ _ _) as [up np] eqn:params.
  destruct (P.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|] eqn:methods;
    [|discriminate].
  destruct (map_option_out _) as [types|] eqn:returns; [|discriminate].
  destruct (@map_option_out (def sort term) _) as [defs|] eqn:definitions;
    [|discriminate].
  cbn beta iota zeta.
  intros [= <-].
  destruct (translated_body_some _ _ _ _ _ erased selected_at)
    as [rawselected [rawselected_at rawselected_one]].
  rw T.gen_elim_term_equation. unfold T.make_shared_context, T.make_body_context. fold kn.
  rw rawselected_at (count_uniform_parameters_trans _ _ _ _ formed erased).
  pose proof (split_params := trans_get_params_sep kn mib raw u
    (PU.count_uniform_parameters kn mib) erased).
  rw params in split_params. rw split_params.
  rw -(trans_make_pred_context kn u mib raw s up np erased).
  rw (methods_agree _ _ _ _ methods).
  pose proof (lengths := TemplateConversionBlock.template_translated_block_length _ _ _ erased).
  rw lengths !trans_local_length.
  match type of definitions with
  | map_option_out ?choices = Some defs => set (pchoices := choices) in definitions
  end.
  match goal with
  | |- context [map_option_out ?choices] => set (tchoices := choices)
  end.
  let transdef := constr:(fun d : def sort term =>
    {| TemplateBasicAst.dname := d.(dname); TemplateBasicAst.dtype := trans d.(dtype);
       TemplateBasicAst.dbody := trans d.(dbody); TemplateBasicAst.rarg := d.(rarg) |}) in
  set (erase_def := transdef).
  assert (related : All2 (fun x t => forall d, x = Some d -> t = Some (erase_def d))
    pchoices tchoices).
  { apply All2_from_nth_error.
    - unfold pchoices, tchoices. rw !mapi_length. symmetry. exact lengths.
    - intros i choice target bound source_at target_at d success.
      unfold pchoices in source_at. rw nth_error_mapi in source_at.
      destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:component_at;
        [|discriminate].
      cbn [option_map] in source_at.
      rw nth_error_map in source_at.
      destruct (nth_error types i) as [return_ty|] eqn:return_at; cbn [option_map] in source_at;
        [|congruence].
      match type of source_at with
      | context [P.make_case ?kn ?u ?mib ?s ?i ?component ?up ?np ?count ?shared ?ctx] =>
        destruct (P.make_case kn u mib s i component up np count shared ctx)
          as [value|] eqn:case_generated
      end; [|congruence].
      injection source_at as <-. injection success as <-.
      destruct (translated_body_some _ _ _ _ _ erased component_at)
        as [rawcomponent [rawcomponent_at one]].
      unfold tchoices in target_at. rw nth_error_mapi rawcomponent_at in target_at.
      cbn [option_map] in target_at. injection target_at as <-.
      have trans_app_context (left right : context) :
        trans_local (left ++ right) = trans_local left ++ trans_local right.
      { apply map_app. }
      pose proof (case_agrees := cases_agree _ _ _ _ _ _ _ _ _ component_at one case_generated).
      rw trans_lift_context !trans_app_context in case_agrees.
      rw case_agrees. cbn [option_map]. f_equal.
      destruct (sequence_options_spec _ _ returns) as [_ return_types_at].
      specialize (return_types_at i).
      rw nth_error_mapi component_at return_at in return_types_at.
      cbn [option_map] in return_types_at. injection return_types_at as return_types_at.
      pose proof (indices := TemplateConversionCase.template_translated_indices _ _ _ _ _ _ one).
      pose proof (relevance := TemplateConversionCase.template_translated_relevance _ _ _ _ _ _ one).
      pose proof (type_agrees := trans_make_return_type kn u i component rawcomponent s up np
        #|mib.(ind_bodies)| #|ctors| _ return_ty indices relevance return_types_at).
      pose proof (context_agrees := trans_make_return_context kn u i component rawcomponent up np
        (#|mib.(ind_bodies)| + #|ctors|) indices relevance).
      set outer := ctors ++ P.make_pred_context kn u mib s up np ++ up.
      set shared := PCUICEnvironment.lift_context #|mib.(ind_bodies)| 0 outer.
      set ctx := lift_context #|mib.(ind_bodies)| #|outer| (P.make_return_context kn u i component up np
        (#|mib.(ind_bodies)| + #|ctors|)).
      unfold erase_def. cbn [dname dtype dbody rarg].
      change (trans (it_mkProd_or_LetIn outer return_ty.2 return_ty.1))
        with (trans (PCUICAnnotatedTerm.close_prods outer return_ty.2 return_ty.1).1).
      change (trans (it_mkLambda_or_LetIn shared _ _ _)) with
        (trans (PCUICAnnotatedTerm.close_lambdas shared (PCUICAnnotatedTerm.close_lambdas ctx
          value)).(PCUICAnnotatedTerm.annotated_value)).
      rw !trans_close_lambdas /ctx trans_lift_context context_agrees trans_close_prods type_agrees /shared
        trans_lift_context /outer !trans_app_context.
      assert (npars : raw.(Ast.Env.ind_npars) = mib.(ind_npars)).
      { unfold trans_minductive_body in erased.
        destruct (map_option_out _) as [bs|]; [|discriminate].
        injection erased as <-. reflexivity. }
      assert (nindices : #|T.context_arguments rawcomponent.(Ast.Env.ind_indices) 0| =
        #|PCUICAnnotatedTerm.context_arguments component.(ind_indices) 0|).
      { rw indices -trans_context_arguments length_map. reflexivity. }
      rw npars nindices -!trans_app_context -trans_context_arguments length_map context_arguments_length
        trans_local_length. reflexivity. }
  rw (sequence_options_related erase_def pchoices tchoices defs related definitions).
  reflexivity.
Qed.
End BodyAssembly.

End Bodies.
Import Bodies.

(** Erasing a completed source block makes Template generation return exactly
    the erased PCUIC eliminator, including binder and fixpoint types. *)
Theorem eliminator_coincide_success {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind u s body :
  on_inductive (lift_typing typing)
    (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
    All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  (forall i j ctor, In (i, j, ctor) (P.constructors mib) ->
    forallb method_field_type_spineb ctor.(cstr_args)) ->
  subst_instance u (abstract_ind_instance mib) = u ->
  P.gen_elim_term mib ind u s = Some body ->
  ∑ template_mib,
      (trans_minductive_body ind.(inductive_mind) mib = Some template_mib)
    × (T.gen_elim_term template_mib ind u s = Some (trans body)).
Proof.
  intros formed completed valid instance_identity generated.
  destruct (trans_minductive_body_completed ind.(inductive_mind) mib completed)
    as [template_mib erased].
  exists template_mib. split; [exact erased|].
  eapply (trans_gen_elim_term_stages Σ mib template_mib ind u s formed erased).
  - intros uniform nonuniform preds ctors methods.
    exact (trans_constructor_context Σ ind.(inductive_mind) u mib template_mib s
      uniform nonuniform preds ctors formed erased valid instance_identity methods).
  - intros i component rawcomponent uniform nonuniform nctors shared Γ out selected one case_generated.
    exact (trans_make_case Σ ind.(inductive_mind) u mib template_mib s i component rawcomponent
      uniform nonuniform nctors shared Γ out formed selected
      (fun j ctor ctor_at => valid i j ctor (nth_error_In _ _ (constructors_nth mib i component j ctor
        selected ctor_at)))
      erased instance_identity one case_generated).
  - exact generated.
Qed.

(** Generation succeeds for valid components of the declared, formed block.
    Thus the negative case is precisely an out-of-range component; no
    inverse of annotation erasure is needed. *)
Theorem eliminator_coincide {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) mib ind u s :
  TypingCertificates.DeepNormalizationIn (Σ.1, mib.(ind_universes)) ->
  DeepTypeCtorInjStatement (Σ.1, mib.(ind_universes)) ->
  wf Σ -> declared_minductive Σ ind.(inductive_mind) mib ->
  on_inductive (lift_typing typing)
    (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  subst_instance u (abstract_ind_instance mib) = u ->
  ∑ template_mib,
      (trans_minductive_body ind.(inductive_mind) mib = Some template_mib)
    × (T.gen_elim_term template_mib ind u s =
        option_map trans (P.gen_elim_term mib ind u s)).
Proof.
  intros hNorm hInj wfΣ declared formed completed instance_identity.
  assert (valid : forall i j ctor, In (i, j, ctor) (P.constructors mib) ->
    forallb method_field_type_spineb ctor.(cstr_args)).
  { intros i j ctor member.
    destruct (constructors_member mib i j ctor member) as [component [selected constructed]].
    assert (found : declared_constructor Σ (mkInd ind.(inductive_mind) i, j) mib component ctor).
    { split; [split|]; assumption. }
    pose proof (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) found) as local.
    exact (local_method_field_type_spines (Σ := (Σ.1, mib.(ind_universes))) wfΣ hNorm hInj _ _ local). }
  destruct (trans_minductive_body_completed ind.(inductive_mind) mib completed)
    as [template_mib erased].
  exists template_mib. split; [exact erased|].
  destruct (P.gen_elim_term mib ind u s) as [body|] eqn:generated.
  - destruct (eliminator_coincide_success Σ mib ind u s body formed completed valid instance_identity
    generated)
      as [raw [raw_erased same]].
    rw erased in raw_erased. injection raw_erased as <-. exact same.
  - assert (outside : #|mib.(ind_bodies)| <= ind.(inductive_ind)).
    { destruct (Nat.lt_ge_cases ind.(inductive_ind) #|mib.(ind_bodies)|) as [selected|outside];
        [|exact outside].
      destruct (Generation.eliminator_body_generation_success_with_lets
        Σ mib ind u s wfΣ declared formed selected) as [defs success].
      rw generated in success. discriminate. }
    cbn [option_map]. rw T.gen_elim_term_equation. unfold T.make_shared_context, T.make_body_context.
    assert (missing : nth_error template_mib.(Ast.Env.ind_bodies) ind.(inductive_ind) = None).
    { apply nth_error_None.
      pose proof (lengths := TemplateConversionBlock.template_translated_block_length _ _ _ erased).
      lia. }
    now rw missing.
Qed.

End Coincide.

(** Typed constructor telescopes have no arity lifts on the spines inspected
    by either Template generator. This proposition needs only the checker's
    squashed normalization and injectivity witnesses. *)
Lemma declared_constructor_field_spines
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect}
    (kernel : direct_kernel_assumptions) (Σ : global_env_ext) ind j mib component ctor
    (wfΣ : wf Σ) (declared : declared_constructor Σ (ind, j) mib component ctor) :
  forallb Coincide.method_field_type_spineb ctor.(cstr_args).
Proof.
  destruct (kernel_normalization kernel (Σ.1, mib.(ind_universes)) wfΣ) as [normalize].
  destruct (kernel_injectivity kernel (Σ.1, mib.(ind_universes)) wfΣ) as [injective_types].
  pose proof (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) declared) as local.
  exact (Coincide.local_method_field_type_spines (Σ := (Σ.1, mib.(ind_universes)))
    wfΣ normalize injective_types _ _ local).
Qed.

Local Lemma checker_constructor_field_spines
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (kernel : direct_kernel_assumptions) (Σ : global_env_ext) mib ind
    (wfΣ : wf Σ) (declared : declared_minductive Σ ind.(inductive_mind) mib) :
  forall i j ctor, In (i, j, ctor) (P.constructors mib) ->
    forallb Coincide.method_field_type_spineb ctor.(cstr_args).
Proof.
  intros i j ctor member.
  destruct (constructors_member mib i j ctor member)
    as [component [selected constructed]].
  eapply (declared_constructor_field_spines kernel Σ
    (mkInd ind.(inductive_mind) i) j mib component ctor wfΣ).
  split; [split|]; assumption.
Qed.

(** The translated declaration is computed before using the checker assumptions.
    Only the equality of generated bodies needs normalization and injectivity,
    so their squashed witnesses suffice. *)
Theorem template_eliminators_coincide
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (kernel : direct_kernel_assumptions) :
  TemplateEliminatorCoincideSpecification syntactic_positivity_criterion
    P.gen_elim_term TemplateSyntacticPositivityEliminators.gen_elim_term.
Proof.
  intros Σ mib ind u s wfΣ declared completed instance_identity.
  destruct (Coincide.Declarations.trans_minductive_body_completed
    ind.(inductive_mind) mib completed) as [raw erased].
  exists raw. split; [exact erased|].
  destruct (kernel_normalization kernel (Σ.1, mib.(ind_universes)) wfΣ) as [normalize].
  destruct (kernel_injectivity kernel (Σ.1, mib.(ind_universes)) wfΣ) as [injective_types].
  destruct (Coincide.eliminator_coincide Σ mib ind u s normalize injective_types
    wfΣ declared (on_declared_minductive wfΣ declared) completed instance_identity)
    as [raw' [erased' same]].
  rw erased in erased'. injection erased' as <-. exact same.
Qed.

(** Standalone generated types agree after erasure, including failure on an
    unavailable mutual component, under the same checker assumptions as bodies. *)
Theorem template_eliminator_types_coincide
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (kernel : direct_kernel_assumptions) :
  TemplateEliminatorCoincideSpecification syntactic_positivity_criterion
    P.gen_elim_type TemplateSyntacticPositivityEliminators.gen_elim_type.
Proof.
  intros Σ mib ind u s wfΣ declared completed instance_identity.
  destruct (Coincide.Declarations.trans_minductive_body_completed
    ind.(inductive_mind) mib completed) as [raw erased].
  exists raw. split; [exact erased|].
  exact (Coincide.Types.gen_elim_type_coincide Σ mib raw ind u s wfΣ declared
    (on_declared_minductive wfΣ declared) erased
    (checker_constructor_field_spines kernel Σ mib ind wfΣ declared) instance_identity).
Qed.
