(* Distributed under the terms of the MIT license. *)
(** Ranked progress of readers, sorts, singletons, applications and comparisons.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionQueryResidual] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionHeadRanks PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
From Equations Require Equations.
From Stdlib Require ssreflect ssrbool Lia.
Module TemplateConversionQueryResidual.
End TemplateConversionQueryResidual.

(** * [TemplateConversionSortProgress] *)
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalRenaming PCUICComputationalNormalSound PCUICNormalSound PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateMetadataCompleteness.
From Equations.Prop Require DepElim.
Module TemplateConversionSortProgress.
End TemplateConversionSortProgress.

(** * [TemplateConversionSingletonProgress] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICConversionChain PCUICCases PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal.
From MetaRocq.SafeChecker Require TemplateConversionAgreements TemplateConversionVerdicts TemplateFixpointCompleteness PCUICNormalizationCompleteness.
Module TemplateConversionSingletonProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Reader dependencies and guard progress for singleton elimination. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible PCUICCases PCUICWfUniverses PCUICAnnotatedSpine PCUICClosedTyp.
Import PCUICContextConversionTyp PCUICWeakeningTyp.
Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalRenaming PCUICComputationalNormalSound PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionReaderOrder TemplateMetadataCompleteness TemplateConversionHeadRanks.TemplateConversionCongruenceProgress.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Import TemplateFixpointCompleteness PCUICNormalizationCompleteness TemplateConversionFoundations.TemplateConversionCorrectness PCUICCertifiedHeadComputation.

Section GuardProgress.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_type_forms_verdict Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 template_verdict Σ Γ (tSort s) A B (normal_form_eqb Σ n m).
Proof.
 split.
 - intro equal. sq.
   exact (normal_derivation_comparison_sound wfΣ _ left Γ Γ A B m s r
     (normal_ctx_bridge_refl (typing_wf_local (C.deep_type_has_type Σ Γ A n s left)))
     left right equal).
 - intros [converted].
   exact (certified_type_chain_agreement wfΣ hNorm hInj hComparison Γ A B
     (chain_cons (existT _ s converted) (chain_nil Σ Γ B)) n m s r left right).
Qed.

End GuardProgress.

Import TemplateConversionSortProgress TemplateConversionQueryResidual.
Import Equations.

End TemplateConversionSingletonProgress.

(** * [TemplateConversionRankProgress] *)
From MetaRocq.PCUIC Require PCUICAstUtils PCUICAnnotatedProjection.
From MetaRocq.SafeChecker Require PCUICCertifiedComparisonOrder PCUICFixArgumentRelevance TemplateConversionSimulations.
Module TemplateConversionRankProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Runtime progress rules for the shared certificate order.

    The premise [earlier] is the induction hypothesis for strictly smaller
    tasks, not a global termination assumption. In particular singleton
    guards use exactly the two certificates retained by their caller. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionSingletonProgress TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionFixProgress TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionEnvironment PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionSpine TemplateConversionVerdicts.TemplateConversionWhnfApplication TemplateConversionHeadRanks.TemplateConversionCongruenceProgress TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionApplication TemplateMetadataCompleteness TemplateFixpointCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Progress.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_retained_red_typing_statement j : Type :=
  match j with
  | C.nj_red Γ t u => forall A, typing Σ Γ t A -> typing Σ Γ u A
  | _ => unit
  end.

Lemma template_retained_red_typing j (red : C.certified_derivation Σ j) :
  template_retained_red_typing_statement j.
Proof.
  induction red; cbn [template_retained_red_typing_statement] in *; try exact tt.
  - intros A typed. exact typed.
  - intros A typed. apply IHred2.
    exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed red1).
Qed.

End Progress.
End TemplateConversionRankProgress.

(** * [TemplateConversionApplicationProgress] *)
From MetaRocq.PCUIC Require PCUICGlobalEnv.
Module TemplateConversionApplicationProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Application progress from the inferred product retained by the neutral
    certificate. Declaration heads have an exact reader and a retained trace
    from that declaration's type to the product used for its argument. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionPositive TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionRankProgress TemplateConversionFoundations.TemplateConversionInference PCUICCertifiedComparisonOrder TemplateMetadataCompleteness TemplateFixpointCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RetainedInference.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Inductive template_declared_head_type (Γ : context) : term -> term -> Type :=
| declared_head_rel i d : nth_error Γ i = Some d ->
    template_declared_head_type Γ (tRel i) (lift0 (S i) d.(decl_type))
| declared_head_const kn inst cb : declared_constant Σ kn cb ->
    template_declared_head_type Γ (tConst kn inst) cb.(cst_type)@[inst].
Derive Signature for template_declared_head_type.

Definition template_compose_red_size_statement j (first : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t u => fun first => forall v (second : C.whred Σ Γ u v),
      ∑ combined : C.whred Σ Γ t v, csize combined + 1 <= csize first + csize second
  | _ => fun _ => unit
  end first.

Lemma template_compose_red_size j (first : C.certified_derivation Σ j) :
  template_compose_red_size_statement j first.
Proof.
  induction first; cbn [template_compose_red_size_statement] in *; try exact tt.
  - intros v second. exists second. change (csize second + 1 <= 1 + csize second). lia.
  - intros w second. destruct (IHfirst2 w second) as [tail smaller].
    exists (C.dn_red_step Σ Γ t u w first1 tail).
    change (S (csize first1 + csize tail) + 1 <= S (csize first1 + csize first2) + csize second). lia.
Qed.

Record template_application_certificates Γ f a : Type := {
  app_certificate_name : aname;
  app_certificate_domain_sort : sort;
  app_certificate_codomain_sort : sort;
  app_certificate_domain : term;
  app_certificate_codomain : term;
  app_certificate_head_sort : sort;
  app_certificate_head_form : normal_form;
  app_certificate_argument_form : normal_form;
  app_certificate_domain_form : normal_form;
  app_certificate_product_form : normal_form;
  app_certificate_head : C.deep_neutral Σ Γ f app_certificate_head_form
    (tProd app_certificate_name app_certificate_domain_sort app_certificate_codomain_sort
      app_certificate_domain app_certificate_codomain) app_certificate_head_sort;
  app_certificate_argument : C.deep_normal Σ Γ a app_certificate_argument_form
    app_certificate_domain app_certificate_domain_form app_certificate_domain_sort;
  app_certificate_product : C.deep_type Σ Γ
    (tProd app_certificate_name app_certificate_domain_sort app_certificate_codomain_sort
      app_certificate_domain app_certificate_codomain) app_certificate_product_form app_certificate_head_sort
}.
Arguments app_certificate_head {Γ f a} _.
Arguments app_certificate_argument {Γ f a} _.
Arguments app_certificate_product {Γ f a} _.

End RetainedInference.

Arguments app_certificate_head {cf gc Σ Γ f a} _.
Arguments app_certificate_argument {cf gc Σ Γ f a} _.
Arguments app_certificate_product {cf gc Σ Γ f a} _.

Section ExactReader.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_head_type_unique Γ f T U
  (left : template_declared_head_type (Σ := Σ) Γ f T)
  (right : template_declared_head_type (Σ := Σ) Γ f U) : T = U.
Proof.
  destruct left; depelim right.
  - rw e in e0. injection e0 as <-. reflexivity.
  - pose proof (same := declared_constant_inj _ _
      (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
      (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)).
    now subst cb0.
Qed.

End ExactReader.

End TemplateConversionApplicationProgress.

(** * [TemplateConversionCertificateRenameSize] *)
From MetaRocq.PCUIC Require PCUICRenameDef PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificateRename.
Module TemplateConversionCertificateRenameSize.
(** Renaming preserves the number of certificate constructors. In particular,
    weakening a declaration certificate into the runtime context preserves
    its descent bound. Branch walks additionally quantify over the declaration
    and well-formedness evidence required by [nj_rename_goal]. *)
Import utils config BasicAst PCUICAst PCUICTyping PCUICGuardSpecification.
Import PCUICNormalCertificate PCUICNormalCertificateRename PCUICNormalRenaming.
Import PCUICCertifiedComparisonOrder Lia TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.
(** Expose the existing recursive construction once, so the size induction
    does not repeatedly unfold its large generated recursor. *)
Local Definition certificate_rename_body := ltac:(
 let body := eval cbv beta iota zeta delta [certified_derivation_rename certified_derivation_rect]
   in @certified_derivation_rename in exact body).
Arguments certificate_rename_body {cf gc gcc Σ} wfΣ {j} h Δ f _.
Section Size.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Definition certificate_rename_size_goal Δ f j (source : certified_derivation Σ j)
 (target : nj_rename_goal (Σ := Σ) Δ f j) : Prop.
Proof.
 destruct j; cbn [nj_rename_goal] in target.
 all: try exact (csize target = csize source).
 exact (forall wfp declared wfb, csize (target wfp declared wfb) = csize source).
Defined.
Local Lemma size_cast {A} (J : A -> normalization_judgment) x y
 (e : x = y) (c : certified_derivation Σ (J x)) :
 csize (eq_rect x (fun z => certified_derivation Σ (J z)) c y e) = csize c.
Proof. destruct e. reflexivity. Qed.
Local Lemma size_cast_r {A} (J : A -> normalization_judgment) x y
 (e : y = x) (c : certified_derivation Σ (J x)) :
 csize (eq_rect_r (fun z => certified_derivation Σ (J z)) c e) = csize c.
Proof. destruct e. reflexivity. Qed.
Local Lemma size_cast_function {A} (P : A -> Type) (J : A -> normalization_judgment)
 x y (e : y = x) (f : P x -> certified_derivation Σ (J x)) n :
 (forall p, csize (f p) = n) ->
 forall p, csize ((eq_rect_r (fun z => P z -> certified_derivation Σ (J z)) f e) p) = n.
Proof. destruct e. auto. Qed.
Local Lemma ren_rel_size Γ Θ ff (hr : nren (Σ := Σ) Γ Θ ff) i body
 (e : option_map decl_body (nth_error Γ i) = Some (Some body)) :
 csize (ren_rel hr e) = 1.
Proof.
 destruct hr as [[wD u] [hi [hb hs]]].
 unfold ren_rel.
 generalize e (u i). clear e.
 destruct (nth_error Γ i) as [decl|] eqn:hn; intros e ui; [|discriminate].
 cbv beta iota zeta.
 destruct (ui decl eq_refl eq_refl) as [decl' [hn' [ha [ht hb']]]].
 cbv beta iota zeta.
 destruct decl' as [na db ty s]. cbn [decl_body] in *.
 destruct db as [body'|]; cbv beta iota zeta.
 - eapply (size_cast_function _ (fun _ => nj_step Θ (tRel (ff i)) (PCUICSigmaCalculus.rename ff (lift0 (S i) body)))).
   intros hbody.
   lazymatch goal with |- certified_derivation_size _ (@eq_rect ?X ?x ?P ?v ?y ?e) = _ =>
    transitivity (csize v);
    [exact (size_cast (fun t => nj_step Θ (tRel (ff i)) t) x y e v)|reflexivity]
   end.
 - eapply (size_cast_function _ (fun _ => nj_step Θ (tRel (ff i)) (PCUICSigmaCalculus.rename ff (lift0 (S i) body)))).
   intros hbody. cbn in hbody. discriminate.
Qed.

Local Lemma transport_apply_r {A : Type} (R B : A -> Type) x y (e : y = x)
 (f : R x -> B x) (a : R y) :
 (eq_rect_r (fun z => R z -> B z) f e) a =
 eq_rect_r B (f (eq_rect y R a x e)) e.
Proof. destruct e. reflexivity. Qed.
Local Ltac application_cast t :=
 lazymatch t with
 | (@eq_rect_r ?X ?x ?P ?f ?y ?e) ?a =>
  let R := constr:(fun z : X => ltac:(let T := eval hnf in (P z) in
    lazymatch T with forall p : ?R, _ => exact R end)) in
  let B := constr:(fun z : X => ltac:(let T := eval hnf in (P z) in
    lazymatch T with forall p : _, ?B => exact B end)) in
  constr:(transport_apply_r R B x y e f a)
 | ?f ?a =>
  let H := application_cast f in constr:(f_equal (fun g => g a) H)
 end.
Local Ltac pull_cast :=
 lazymatch goal with |- certified_derivation_size ?j ?c = _ =>
  let H := application_cast c in
  lazymatch type of H with _ = ?c' =>
   transitivity (csize c');
   [exact (f_equal (fun v : certified_derivation Σ j => csize v) H)|]
  end
 end.

Theorem certified_derivation_rename_size j (source : certified_derivation Σ j) :
 forall Δ f (ren : nren (Σ := Σ) (nj_ctx j) Δ f),
 certificate_rename_size_goal Δ f j source (certified_derivation_rename source Δ f ren).
Proof.
 change (forall Δ f (ren : nren (Σ := Σ) (nj_ctx j) Δ f),
   certificate_rename_size_goal Δ f j source
     (certificate_rename_body wfΣ source Δ f ren)).
 induction source; intros Θ ff hr; cbn [certificate_rename_size_goal nj_rename_goal].
 all: cbn [certificate_rename_body].
 all: intros.
 all: try apply ren_rel_size.
 all: repeat match goal with c : certified_derivation Σ _ |- _ =>
   progress fold (certificate_rename_body wfΣ c) end.
 all: cbv beta iota zeta delta [ren_delta ren_rel ren_cofix_proj ren_whne_case ren_whne_case_empty ren_whne_fix_short ren_whne_fix_stuck ren_whne_fix_irrel ren_type_ind ren_normal_ind ren_normal_construct ren_neutral_proj ren_type_prod ren_normal_prod ren_context_assum ren_context_def ren_args_ass ren_args_def ren_mfix_cons ren_neutral_rel ren_neutral_const ren_whne_case_irrel ren_iota_irrel ren_fix ren_fix_arg ren_type_neutral ren_normal_fun ren_normal_record ren_neutral_red ren_iota ren_proj ren_spine_cons ren_neutral_app ren_whne_rel ren_whne_app ren_whne_fix_undef ren_branches_cons ren_neutral_fix ren_normal_cofix ren_conj_of ren_neutral_case ren_neutral_case_empty ren_neutral_case_irrel ren_normal_neutral].
 all: try reflexivity.
 all: cbn [certificate_rename_size_goal] in *.
 Local Ltac root_cast :=
  lazymatch goal with
  | |- certified_derivation_size _ (@eq_rect_r ?X ?x ?P ?v ?y ?e) = _ =>
    let J := constr:(fun z : X => ltac:(let T := eval hnf in (P z) in
      lazymatch T with certified_derivation _ ?j => exact j end)) in
    transitivity (csize v); [exact (size_cast_r J x y e v)|]
  | |- certified_derivation_size _ (@eq_rect ?X ?x ?P ?v ?y ?e) = _ =>
    let J := constr:(fun z : X => ltac:(let T := eval hnf in (P z) in
      lazymatch T with certified_derivation _ ?j => exact j end)) in
    transitivity (csize v); [exact (size_cast J x y e v)|]
  end.
 Local Ltac canonical_size :=
 lazymatch goal with
 | |- ?L = ?R =>
   lazymatch L with ?fn ?j ?c =>
    let CT := type of c in let CT := eval hnf in CT in
    lazymatch CT with certified_derivation _ _ =>
      change (csize c = R)
    end
   end
 end.
 Local Ltac peel_match :=
 lazymatch goal with |- certified_derivation_size _ ?c = _ =>
  let cc := eval cbv beta iota zeta in c in
  let rec peel cc := lazymatch cc with
   | match ?x with _ => _ end => destruct x
   | ?f ?a => peel f
   end in peel cc
 end.
 Local Ltac constructor_size :=
  lazymatch goal with |- certified_derivation_size _ ?c = _ =>
   let cc := eval cbv beta iota zeta in c in
   let rec head cc := lazymatch cc with ?f ?a => head f | _ => cc end in
   let h := head cc in is_constructor h;
   cbv beta iota zeta delta [certified_derivation_size certified_derivation_rec];
   try canonical_size
  end.
 all: repeat first [progress canonical_size
  | progress root_cast
  | solve [eauto 2]
  | match goal with |- S _ = S _ => f_equal end
  | match goal with |- Nat.add _ _ = Nat.add _ _ => f_equal end
  | progress constructor_size
  | progress pull_cast
  | progress peel_match
  | solve [cbn in *; congruence]].
Qed.

End Size.
Import PCUICRenameDef PCUICLiftSubst PCUICSigmaCalculus TemplateConversionHeadRanks.TemplateConversionRank
 TemplateConversionHeadRanks.TemplateConversionHeadOrder.
(** Lifting retained head evidence does not spend additional certificate
    nodes; all singleton-guard subcertificates are renamed with it. *)
Section HeadRenaming.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_head_task_rename Γ t (head : template_head_task (Σ := Σ) Γ t) Δ f
 (ren : nren (Σ := Σ) Γ Δ f) :
 {renamed : template_head_task (Σ := Σ) Δ (rename f t) &
  template_head_task_size renamed = template_head_task_size head}.
Proof.
 destruct head as [u red stop].
 exists {| head_task_end := rename f u;
  head_task_red := certified_derivation_rename (wfΣ := wfΣ) red Δ f ren;
  head_task_stop := certified_derivation_rename (wfΣ := wfΣ) stop Δ f ren |}.
 unfold template_head_task_size. cbn [head_task_red head_task_stop].
 apply f_equal2.
 - exact (certified_derivation_rename_size wfΣ _ red Δ f ren).
 - exact (certified_derivation_rename_size wfΣ _ stop Δ f ren).
Qed.
Lemma template_head_task_lift Γ Ξ t (head : template_head_task (Σ := Σ) Γ t)
 (valid : wf_local Σ (Γ ,,, Ξ)) :
 {lifted : template_head_task (Σ := Σ) (Γ ,,, Ξ) (lift0 #|Ξ| t) &
  template_head_task_size lifted = template_head_task_size head}.
Proof.
 rewrite lift_rename.
 apply template_head_task_rename. exact (nren_weaken valid).
Qed.
End HeadRenaming.
End TemplateConversionCertificateRenameSize.

(** * [TemplateConversionNeutralProgress] *)
Module TemplateConversionNeutralProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Neutral comparisons that follow projections make only structural
    recursive calls. Their progress does not require a type reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICNormalCertificate PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionSimulations.TemplateConversionSpine TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionCorrectness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Definition template_neutral_type_head (t : Ast.term) : Prop :=
  match (AstUtils.decompose_app t).1 with
  | Ast.tRel _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tFix _ _ => True
  | _ => False
  end.

Definition template_source_neutral_type_head (t : term) : Prop :=
  match head t with
  | tRel _ | tConst _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ => True
  | _ => False
  end.

Lemma template_neutral_type_head_trans t :
  template_source_neutral_type_head t -> template_neutral_type_head (trans t).
Proof.
  unfold template_source_neutral_type_head, template_neutral_type_head, head.
  destruct (decompose_app t) as [h args] eqn:spine.
  rw (template_decompose_trans spine). cbn [fst].
  destruct h; cbn [template_origin_head] in *; tauto.
Qed.

Lemma template_certified_neutral_type_head_only {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} Γ t :
  C.whne Σ Γ t -> template_neutral_type_head (trans t).
Proof.
  intro neutral. apply template_neutral_type_head_trans.
  change (match C.nj_whne Γ t with
    | C.nj_whne _ t => template_source_neutral_type_head t | _ => True end).
  induction neutral; cbn; try exact I.
  - change (template_source_neutral_type_head (mkApps f [mk_app_annot na sA sB A B a])).
    unfold template_source_neutral_type_head in *. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
Qed.

Lemma template_neutral_type_head_not_former t : template_neutral_type_head t ->
  match t with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end.
Proof. destruct t; cbn [template_neutral_type_head AstUtils.decompose_app]; intro shape; exact shape || exact I. Qed.

End TemplateConversionNeutralProgress.

(** * [TemplateConversionComparisonProgress] *)
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
Module TemplateConversionComparisonProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Comparison branches of the joint progress induction. Recursive calls
    use certificates retained by the comparison's operands. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionHeadRanks.TemplateConversionTypeHeadShape TemplateConversionSortProgress TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionRankProgress TemplateConversionNeutralProgress TemplateConversionApplicationProgress TemplateConversionFoundations.TemplateConversionComparison TemplateConversionAgreements.TemplateConversionPositive TemplateConversionVerdicts.TemplateConversionWorkerPositive TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateSyntaxEquality PCUICCertifiedComparisonOrder TemplateMetadataCompleteness TemplateFixpointCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RetainedComponents.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_retained_projection_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ t _ _ _ => fun cert => forall p u params field_sort c,
      t = tProj p u params field_sort c ->
      ∑ nc Tc sc, ∑ child : C.deep_neutral Σ Γ c nc Tc sc, csize child < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_projection j (cert : C.certified_derivation Σ j) :
  template_retained_projection_statement j cert.
Proof.
  induction cert; cbn [template_retained_projection_statement] in *; try exact tt.
  all: intros pr inst pars field_sort0 scrutinee same; try discriminate same.
  - noconf same. exists nc, _, src, cert4.
    change (csize cert4 < S (csize cert1 + csize cert2 + csize cert3 +
      csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
  - exfalso. destruct (mkApps_shape (tFix mfix idx) args) as [head|app].
    + rw head in same. discriminate same.
    + rw same in app. discriminate app.
  - destruct (IHcert1 pr inst pars field_sort0 scrutinee same) as [nc [Tc [sc [child smaller]]]].
    exists nc, Tc, sc, child. change (csize child < S (csize cert1 + csize cert2)). lia.
Qed.

End RetainedComponents.

Section RankedComparisons.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).

End RankedComparisons.
End TemplateConversionComparisonProgress.

Export TemplateConversionQueryResidual TemplateConversionSortProgress TemplateConversionSingletonProgress TemplateConversionRankProgress TemplateConversionApplicationProgress TemplateConversionCertificateRenameSize TemplateConversionNeutralProgress TemplateConversionComparisonProgress.
