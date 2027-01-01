From MetaRocq.SafeChecker Require Import TemplateConversionCumulSound.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes UniversesDec Reflect.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICEquality PCUICCases PCUICInstDef PCUICCtxInst PCUICContextSubst PCUICSubstitution PCUICCaseInstantiation PCUICConversionBoundary PCUICLiftSubst PCUICAnnotatedSpine PCUICWfUniverses PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICPrimitiveFree.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICAlphaCase PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateBidirectional TemplateCaseTyping TemplateCheckCompleteness PCUICCaseParameters TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts TemplateAnnotationSearch TemplateConversionSimulations TemplateRecursiveTyping.
From MetaRocq.UntypedSafeChecker Require UntypedSpineNormal.
From MetaRocq.SafeChecker Require TemplateConversionSplitNeutrals.
From Stdlib Require ssreflect ssrbool Lia.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp PCUICRenameTyp PCUICWeakeningEnvTyp.
From Partial Require Util Partial.
From Equations Require Equations.

From MetaRocq.SafeChecker Require Import TemplateDirectCheckEliminations.
From MetaRocq.SafeChecker Require PCUICRaiseLift PCUICRaiseInterpolation TemplateLNKernelTyping TemplateConversionLazyDeltaCorrectness.
From MetaRocq.Export Require TemplateContract.
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
Import PCUICCases PCUICCtxInst PCUICEquality PCUICAnnotatedSpine PCUICRenameTyp TemplateCaseTyping Lia.
Import utils config BasicAst Universes PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICToTemplate
  TemplateConversion TemplateConversionFoundations TemplateBidirectional TemplateRecursiveTyping
  TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectConversionModel
  TemplateConversionEnvironmentModel TemplateConversionTwoContexts Util Partial Equations ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

From MetaRocq.SafeChecker Require Import TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace TemplateDirectCheckEliminationsTrace.

Module DirectReconstruction.

Section Derivation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

Local Abbreviation run := (template_direct_infer_terms declarations (template_universes Σ)
  valid_sort valid_instance guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

(** The cached product or inductive application comes from the inferred
    type, either directly or after head reduction. Erasure also strips
    any universe lifts around the exposed head. *)
Definition head_exposure Γ F P :=
  ∑ H, TypingCertificates.whred Σ Γ F H *
       (TemplateConversionSimulations.TemplateConversionReduction.source_surface_core H = P).

Lemma product_exposure_refl Γ na sa sb A B :
  head_exposure Γ (tProd na sa sb A B) (tProd na sa sb A B).
Proof. exists (tProd na sa sb A B). split; [constructor|reflexivity]. Qed.

Inductive annotation_derivation : elaboration_judgment -> Type :=
| global Γ src t T :
    run src (trans_local Γ) ↦ Some (trans T) ->
    trans t = view src ->
    Σ ⨾ Γ ⊢ t : T ->
    (direct_global_eta_trace (Σ := Σ) src t T +
      direct_global_application_trace (Σ := Σ) (fun _ _ _ => unit) src [] t T) ->
    annotation_derivation (ej_infer Γ src t T)
| leaf Γ src t T :
    direct_leaf_origin (Σ := Σ) src t T ->
    annotation_derivation (ej_infer Γ src t T)
| relative Γ n d :
    nth_error Γ n = Some d ->
    annotation_derivation (ej_infer Γ (Ast.tRel n) (tRel n) (lift0 (S n) d.(decl_type)))
| universe Γ s :
    annotation_derivation (ej_infer Γ (Ast.tSort s) (tSort s) (tSort (Sort.super s)))
| projection Γ p raw c F u pars s T :
    annotation_derivation (ej_infer Γ raw c F) ->
    head_exposure Γ F (tInd p.(proj_ind) u pars) ->
    Σ ⨾ Γ ⊢ tProj p u pars s c : T ->
    TemplateAnnotationSearch.principal_type Σ Γ (tProj p u pars s c) = Some T ->
    annotation_derivation (ej_infer Γ (Ast.tProj p raw) (tProj p u pars s c) T)
| array Γ u raw_values raw_default raw_type xs d A T :
    annotation_derivation (ej_check Γ raw_type A (tSort (sType u))) ->
    annotation_derivation (ej_check Γ raw_default d A) ->
    All2 (fun r x => annotation_derivation (ej_check Γ r x A)) raw_values xs ->
    Σ ⨾ Γ ⊢ array_node u A d xs : T ->
    TemplateAnnotationSearch.principal_type Σ Γ (array_node u A d xs) = Some T ->
    annotation_derivation (ej_infer Γ (Ast.tArray u raw_values raw_default raw_type)
      (array_node u A d xs) T)
| string Γ n p raw x T :
    annotation_derivation (ej_infer Γ
      (Ast.tCast raw Cast (Ast.tInd n.(sn_string) [])) x T) ->
    view (Ast.tInd n.(sn_string) []) = Ast.tInd n.(sn_string) [] ->
    Σ ⨾ Γ ⊢ tStr n p x : PCUICEraseAnnotations.string_type n ->
    annotation_derivation (ej_infer Γ (Ast.tStr n p raw)
      (tStr n p x) (PCUICEraseAnnotations.string_type n))
| product Γ na X Y A B sa sb :
    annotation_derivation (ej_sort Γ X A sa) ->
    annotation_derivation (ej_sort (Γ ,, vass na sa A) Y B sb) ->
    annotation_derivation (ej_infer Γ (Ast.tProd na X Y)
      (tProd na sa sb A B) (tSort (Sort.sort_of_product sa sb)))
| abstraction Γ na X y A b B sa sb :
    annotation_derivation (ej_sort Γ X A sa) ->
    annotation_derivation (ej_infer (Γ ,, vass na sa A) y b B) ->
    annotation_derivation (ej_infer Γ (Ast.tLambda na X y)
      (tLambda na sa sb A B b) (tProd na sa sb A B))
| binding Γ na x X y a A b B sa :
    annotation_derivation (ej_sort Γ X A sa) ->
    annotation_derivation (ej_check Γ x a A) ->
    annotation_derivation (ej_infer (Γ ,, vdef na sa a A) y b B) ->
    annotation_derivation (ej_infer Γ (Ast.tLetIn na x X y)
      (tLetIn na sa a A b B) (subst0 [a] B))
| cast Γ x k X a A s :
    annotation_derivation (ej_sort Γ X A s) ->
    trans A = view X ->
    annotation_derivation (ej_check Γ x a A) ->
    annotation_derivation (ej_infer Γ (Ast.tCast x k X) a A)
| application Γ x y f a F na sa sb A B :
    annotation_derivation (ej_infer Γ x f F) ->
    annotation_derivation (ej_check Γ y a A) ->
    direct_product_view declarations (template_universes Σ) (trans_local Γ)
      (trans F) ↦ Some (trans (tProd na sa sb A B)) ->
    head_exposure Γ F (tProd na sa sb A B) ->
    annotation_derivation (ej_infer Γ (Ast.mkApps x [y])
      (tApp na sa sb A B f a) (subst0 [a] B))
| saturated Γ x ys t T :
    direct_saturated declarations x #|ys| = true ->
    direct_global_application_trace (Σ := Σ)
      (fun r a A => annotation_derivation (ej_check Γ r a A)) x ys t T ->
    annotation_derivation (ej_infer Γ (Ast.tApp x ys) t T)
| branches_nil Γ ci p ps md id ptm n :
    annotation_derivation (ej_branches Γ ci p ps md id ptm n [] [] [])
| branches_cons Γ ci p ps md id ptm n cd cds rb raw br brs :
    Ast.bcontext rb = forget_types br.(bcontext) ->
    let cbty := case_branch_type ci.(ci_ind) md id p br ptm n cd in
    annotation_derivation (ej_check (Γ ,,, cbty.1) (Ast.bbody rb) br.(bbody) cbty.2) ->
    annotation_derivation (ej_branches Γ ci p ps md id ptm (S n) cds raw brs) ->
    annotation_derivation (ej_branches Γ ci p ps md id ptm n (cd :: cds) (rb :: raw) (br :: brs))
| elimination Γ ci rawp rawc rawbrs p c brs md id :
    declared_inductive Σ ci.(ci_ind) md id ->
    rawp.(Ast.pcontext) = forget_types p.(pcontext) ->
    let Δ := case_predicate_context ci.(ci_ind) md id p in
    annotation_derivation (ej_sort (Γ ,,, Δ) rawp.(Ast.preturn) p.(preturn) p.(psort)) ->
    annotation_derivation (ej_check Γ rawc c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) ->
    annotation_derivation (ej_branches Γ ci p p.(psort) md id (case_motive Δ p)
      0 id.(ind_ctors) rawbrs brs) ->
    direct_argument_trace (fun r a A => annotation_derivation (ej_check Γ r a A))
      (rawp.(Ast.pparams) ++ option_default (fun xs => xs) rawp.(Ast.pinvert) [])
      (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope md id p.(puinst))) ->
    annotation_derivation (ej_infer Γ (Ast.tCase ci rawp rawc rawbrs) (tCase ci p c brs)
      (case_type Δ p p.(pindices) c))
| sorting Γ x t T s :
    annotation_derivation (ej_infer Γ x t T) ->
    Σ ⨾ Γ ⊢ t : tSort s ->
    annotation_derivation (ej_sort Γ x t s)
| checking Γ x t T t' A :
    annotation_derivation (ej_infer Γ x t T) ->
    ((t' = t) + (∑ P b, t' = up_at P b t)) ->
    Σ ⨾ Γ ⊢ t' : A ->
    annotation_derivation (ej_check Γ x t' A)
| block_nil Γ Ξ : annotation_derivation (ej_mfix Γ Ξ [] [])
| block_cons Γ Ξ r rs d ds :
    TemplateBasicAst.dname r = d.(dname) ->
    TemplateBasicAst.rarg r = d.(rarg) ->
    annotation_derivation (ej_sort Γ (TemplateBasicAst.dtype r) d.(dtype) d.(dsort)) ->
    annotation_derivation (ej_check (Γ ,,, Ξ) (TemplateBasicAst.dbody r) d.(dbody)
      (lift0 #|Ξ| d.(dtype))) ->
    annotation_derivation (ej_mfix Γ Ξ rs ds) ->
    annotation_derivation (ej_mfix Γ Ξ (r :: rs) (d :: ds))
| recursive Γ (co : bool) rs ds n d :
    annotation_derivation (ej_mfix Γ (fix_context ds) rs ds) ->
    nth_error ds n = Some d ->
    Σ ⨾ Γ ⊢ (if co then tCoFix ds n else tFix ds n) : d.(dtype) ->
    annotation_derivation (ej_infer Γ (if co then Ast.tCoFix rs n else Ast.tFix rs n)
      (if co then tCoFix ds n else tFix ds n) d.(dtype)).

Definition result_spec Γ src erased result : Prop :=
  match result with
  | None => True
  | Some A => ∥ ∑ t T, ((Σ ⨾ Γ ⊢ t : T) * (trans t = erased) * (trans T = A)) *
      annotation_derivation (ej_infer Γ src t T) ∥
  end.
Definition inference_spec Γ src := result_spec Γ src (view src).

Definition inferred_at Γ src erased (p : partial (option Ast.term)) : Prop :=
  exists result, p ↦ result /\ result_spec Γ src erased result.
Definition inferred Γ src (p : partial (option Ast.term)) : Prop :=
  exists result, p ↦ result /\ inference_spec Γ src result.
Definition checked Γ src (check : Ast.term -> partial (option unit)) : Prop :=
  forall A s, Σ ⨾ Γ ⊢ A : tSort s ->
    exists result, check (trans A) ↦ result /\
      match result with
      | None => True
      | Some _ => ∥ ∑ t, ((Σ ⨾ Γ ⊢ t : A) * (trans t = view src)) *
          annotation_derivation (ej_check Γ src t A) ∥
      end.

Lemma forget_inference Γ src p :
  inferred Γ src p -> direct_inference_correct (Σ := Σ) Γ (view src) p.
Proof.
  intros [[A|] [exec spec]]; eexists; split; [exact exec| |exact exec|exact I].
  destruct spec as [[t [T [h _]]]]. apply sq. now exists t, T.
Qed.

Lemma forget_check Γ src check :
  checked Γ src check -> direct_check_contract (Σ := Σ) Γ (view src) check.
Proof.
  intros correct A s sorted. destruct (correct A s sorted) as [[u|] [exec spec]];
    eexists; split; [exact exec| |exact exec|exact I].
  destruct spec as [[t [h _]]]. apply sq. now exists t.
Qed.

(** Soundness for the proof-relevant judgments above. *)
Context (wfΣ : wf Σ) {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    (translated : direct_environment_contract Σ declarations signature_backend)
    (conversion : direct_conversion_contract Σ declarations backend)
    (head_reduction : direct_head_reduction_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation sort_of := (direct_sort declarations universes).
Local Abbreviation check := (direct_check declarations universes).
Import PCUICConversionBoundary TemplateConversionAgreements TemplateAnnotationSearch TemplateConversionSimulations.
Set Default Goal Selector "1".

Lemma sort_correct Γ raw p
    (correct : inferred Γ raw p) :
  exists result, sort_of (trans_local Γ) p ↦ result /\
    match result with
    | None => True
    | Some s => ∥ ∑ A, (Σ ⨾ Γ ⊢ A : tSort s) * (trans A = view raw) * annotation_derivation (ej_sort Γ raw A s) ∥
    end.
Proof.
  destruct correct as [[A|] [computed sound]].
  - destruct sound as [[t [X [[[typed erased] type_erased] trace]]]]. subst A.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
    destruct (direct_head_total wfΣ hInj hNorm hComparison translated conversion _ _ _ sorted) as [H [exposed [[typedH converted]]]].
    destruct (trans H) eqn:shape;
      try solve [exists None; split; [eapply direct_bind_some; [exact computed|];
        eapply direct_bind_some; [exact exposed|apply hasdef_ret]|exact I]].
    apply template_trans_sort_inv in shape.
    exists (Some s0). split.
    + eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposed|apply hasdef_ret].
    + apply sq. exists t. assert (hs : Σ ⨾ Γ ⊢ t : tSort s0).
      { rw -shape.
      eapply (typing_source_surface_core wfΣ hInj hNorm); [|exact typedH].
      eapply type_Conv; [exact typed|exact typedH|exact converted]. }
      split; [now split|]. eapply sorting; eassumption.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma check_correct Γ src p (correct : inferred Γ src p) :
  checked Γ src (check (trans_local Γ) p).
Proof.
  intros A s sorted.
  destruct correct as [[B|] [computed sound]].
  - destruct sound as [[t [X [[[typed erased] type_erased] trace]]]]. subst B.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sx sortedX].
    destruct (@direct_model_conv_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
      sortedX sorted) as [[plan|] compared].
    + exists (Some tt). split.
      * eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact compared|apply hasdef_ret].
      * destruct (@direct_model_conv_sound cf gc pc pst Σ declarations backend conversion _ _ _ _ _ _
          sortedX sorted compared) as [_ [raised]].
        destruct (PCUICRaiseLift.raise_lift wfΣ hNorm hInj hComparison typed sorted raised)
          as [t' [typed' shape]].
        apply sq. exists t'. split; [split; [exact typed'|]|eapply checking; [exact trace|exact shape|exact typed']].
        destruct shape as [->|[P [b ->]]]; [exact erased|now rw TemplateConversionSimulations.TemplateConversionReduction.trans_up_at].
    + exists None. split; [|exact I].
      eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact compared|apply hasdef_ret].
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma product_correct Γ na rawA rawB domain codomain
    (domain_correct : inferred Γ rawA domain)
    (codomain_correct : forall sa A,
      Σ ⨾ Γ ⊢ A : tSort sa -> trans A = view rawA ->
      isSortRel sa na.(binder_relevance) ->
      inferred (Γ ,, vass na sa A) rawB (codomain tt)) :
  inferred Γ (Ast.tProd na rawA rawB)
    (direct_product declarations universes (trans_local Γ) na (view rawA) domain codomain).
Proof.
  destruct (sort_correct _ _ _ domain_correct) as [[sa|] [sortedA soundA]].
  - destruct soundA as [[A [[typedA erasedA] traceA]]].
    destruct (eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:relevant.
    + pose proof (rel := eqb_eq _ _ relevant).
      destruct (sort_correct _ _ _ (codomain_correct sa A typedA erasedA rel))
        as [[sb|] [sortedB soundB]].
      * destruct soundB as [[B [[typedB erasedB] traceB]]].
        exists (Some (Ast.tSort (Sort.sort_of_product sa sb))). split.
        -- unfold direct_product. eapply direct_bind_some; [exact sortedA|].
           rw relevant. eapply direct_bind_some; [|apply hasdef_ret].
           now rw trans_local_assumption erasedA in sortedB.
        -- apply sq. exists (tProd na sa sb A B), (tSort (Sort.sort_of_product sa sb)).
           split; [|eapply product; eassumption].
           repeat split; try now cbn; rw ?erasedA ?erasedB.
           apply type_Prod; [|exact typedB].
           split; [exact tt|]. exists sa. split; [exact typedA|].
           constructor; split; [reflexivity|exact rel].
      * exists None. split; [|exact I].
        unfold direct_product. eapply direct_bind_some; [exact sortedA|].
        rw relevant. apply direct_bind_none.
        now rw trans_local_assumption erasedA in sortedB.
    + exists None. split; [|exact I]. unfold direct_product.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma lambda_correct Γ na rawA rawb domain body
    (domain_correct : inferred Γ rawA domain)
    (body_correct : forall sa A,
      Σ ⨾ Γ ⊢ A : tSort sa -> trans A = view rawA ->
      isSortRel sa na.(binder_relevance) ->
      inferred (Γ ,, vass na sa A) rawb (body tt)) :
  inferred Γ (Ast.tLambda na rawA rawb)
    (direct_lambda declarations universes (trans_local Γ) na (view rawA) domain body).
Proof.
  destruct (sort_correct _ _ _ domain_correct) as [[sa|] [sortedA soundA]].
  - destruct soundA as [[A [[typedA erasedA] traceA]]].
    destruct (eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:relevant.
    + pose proof (rel := eqb_eq _ _ relevant).
      destruct (body_correct sa A typedA erasedA rel) as [[rawB|] [inferred soundb]].
      * destruct soundb as [[b [B [[[typedb erasedb] erasedB] traceb]]]].
        destruct (annotated_typing_boundary (wfΣ := wfΣ) typedb) as [sb sortedB].
        exists (Some (Ast.tProd na (view rawA) rawB)). split.
        -- unfold direct_lambda. eapply direct_bind_some; [exact sortedA|].
           rw relevant. eapply direct_bind_some; [exact inferred|apply hasdef_ret].
        -- apply sq. exists (tLambda na sa sb A B b), (tProd na sa sb A B).
           split; [|eapply abstraction; eassumption].
           split; [split|]; try now cbn; rw ?erasedA ?erasedb ?erasedB.
           apply type_Lambda; [|exact sortedB|exact typedb].
           split; [exact tt|]. exists sa. split; [exact typedA|].
           constructor; split; [reflexivity|exact rel].
      * exists None. split; [|exact I]. unfold direct_lambda.
        eapply direct_bind_some; [exact sortedA|]. rw relevant.
        now apply direct_bind_none.
    + exists None. split; [|exact I]. unfold direct_lambda.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma let_correct Γ na rawb rawA rawt declared_type bound body
    (type_correct : inferred Γ rawA declared_type)
    (bound_correct : checked Γ rawb bound)
    (body_correct : forall s b A,
      Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ b : A ->
      trans A = view rawA -> trans b = view rawb -> isSortRel s na.(binder_relevance) ->
      inferred (Γ ,, vdef na s b A) rawt (body tt)) :
  inferred Γ (Ast.tLetIn na rawb rawA rawt)
    (direct_let declarations universes (trans_local Γ) na (view rawb) (view rawA) declared_type bound body).
Proof.
  destruct (sort_correct _ _ _ type_correct) as [[s|] [sortedA soundA]].
  - destruct soundA as [[A [[typedA erasedA] traceA]]].
    destruct (eqb (relevance_of_sort s) na.(binder_relevance)) eqn:relevant.
    + pose proof (rel := eqb_eq _ _ relevant).
      destruct (bound_correct _ _ typedA)
        as [[[]|] [checked soundb]].
      * destruct soundb as [[b [[typedb erasedb] traceb]]].
        destruct (body_correct s b A typedA typedb erasedA erasedb rel)
          as [[rawB|] [inferred soundt]].
        -- destruct soundt as [[t [B [[[typedt erasedt] erasedB] tracet]]]].
           destruct (annotated_typing_boundary (wfΣ := wfΣ) typedt) as [sb sortedB].
           exists (Some (Ast.subst0 [view rawb] rawB)). split.
           ++ unfold direct_let. eapply direct_bind_some; [exact sortedA|].
              rw relevant -erasedA. eapply direct_bind_some; [exact checked|].
              eapply direct_bind_some; [exact inferred|apply hasdef_ret].
           ++ apply sq. exists (tLetIn na s b A t B), (subst0 [b] B).
           split; [|eapply binding; eassumption].
              split; [split|].
              ** eapply type_LetIn; [|exact sortedB|exact typedt].
                 split; [exact typedb|]. exists s. split; [exact typedA|].
                 constructor; split; [reflexivity|exact rel].
              ** cbn [trans]. now rw erasedb erasedA erasedt.
              ** rw trans_subst. cbn. now rw erasedb erasedB.
        -- exists None. split; [|exact I]. unfold direct_let.
           eapply direct_bind_some; [exact sortedA|]. rw relevant -erasedA.
           eapply direct_bind_some; [exact checked|]. now apply direct_bind_none.
      * exists None. split; [|exact I]. unfold direct_let.
        eapply direct_bind_some; [exact sortedA|]. rw relevant -erasedA.
        now apply direct_bind_none.
    + exists None. split; [|exact I]. unfold direct_let.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma cast_view_correct Γ rawt k rawA declared_type operand
    (type_correct : inferred Γ rawA declared_type)
    (operand_correct : checked Γ rawt operand) :
  inferred Γ (Ast.tCast rawt k rawA)
    (direct_cast declarations universes (trans_local Γ) (view rawA) declared_type operand).
Proof.
  destruct (sort_correct _ _ _ type_correct)
    as [[s|] [sorted soundA]].
  - destruct soundA as [[A [[typedA erasedA] traceA]]].
    destruct (operand_correct _ _ typedA) as [[[]|] [checked soundt]].
    + exists (Some (view rawA)). split.
      * unfold direct_cast. eapply direct_bind_some; [exact sorted|].
        rw -erasedA. eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * destruct soundt as [[t [[typed erased] trace]]]. apply sq. exists t, A.
        split; [|eapply cast; eassumption].
        split; [now split|exact erasedA].
    + exists None. split; [|exact I]. unfold direct_cast.
      eapply direct_bind_some; [exact sorted|]. rw -erasedA. now apply direct_bind_none.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.


(** The typing passes use the adapted signatures and bodies. The guard
    checks the original recursive block. *)
Definition block_input (i : direct_recursive_input) : direct_recursive_input :=
  (TemplateBasicAst.map_def view view i.1, i.2).

Definition signature_trace Γ r (d : def sort term) :=
  annotation_derivation (ej_sort Γ (TemplateBasicAst.dtype r) d.(dtype) d.(dsort)).

(** The guard sees the original block. The reconstruction links it to
    the typed definitions checked using the adapted view. *)
Definition guard_spec_on (domain : TemplateBasicAst.mfixpoint Ast.term -> Prop) : Prop :=
  forall co Γ src ds,
    domain src ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ->
    annotation_derivation (ej_mfix Γ (fix_context ds) src ds) ->
    map (TemplateBasicAst.map_def view view) src = map template_erased_definition ds ->
    guard co (trans_local Γ) src = true ->
    if co then cofix_guard Σ Γ ds /\ wf_cofixpoint Σ ds
    else fix_guard Σ Γ ds /\ wf_fixpoint Σ ds /\
      ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ ds) ∥.

Definition guard_spec := guard_spec_on (fun _ => True).

(** Both signatures and bodies must be cast-free in the original syntax.
    [tFix] and [tCoFix] have the same [term_forall] clause, independent
    of the index. No restriction is imposed on the erased view alone. *)
Definition cast_free_block (src : TemplateBasicAst.mfixpoint Ast.term) :=
  TemplateContract.cast_free (Ast.tFix src 0) = true.

Definition cast_free_guard_spec := guard_spec_on cast_free_block.

Lemma restrict_guard :
  direct_recursive_guard_spec (Σ := Σ) view guard -> guard_spec.
Proof. intros h co Γ src ds _ wf types bodies _ erased accepted. exact (h co Γ src ds wf types bodies erased accepted). Qed.

Definition signature_correct Γ raw position (required : bool)
    (inference : partial (option (Ast.term * option sort))) : Prop :=
  exists result, inference ↦ result /\
    match result with
    | None => True
    | Some (ty, residual) =>
        ∥ ∑ t T, (Σ ⨾ Γ ⊢ t : T) * (trans t = view raw) * (trans T = ty) *
          (if required then exists r, residual = Some r /\
             fix_result_sort position t = Some r else True) *
          annotation_derivation (ej_infer Γ raw t T) ∥
    end.

(** Signature inference follows products, let binders and casts until it
    reaches the structural argument. The callbacks retain a trace for each
    invocation of ordinary inference along that traversal. *)
Fixpoint traced_signature_callbacks (raw : Ast.term) : Prop :=
  (forall Γ, wf_local Σ Γ -> inferred Γ raw (run raw (trans_local Γ))) /\
  match raw with
  | Ast.tProd _ A B => traced_signature_callbacks A /\ traced_signature_callbacks B
  | Ast.tLetIn _ b A t =>
      traced_signature_callbacks b /\ traced_signature_callbacks A /\ traced_signature_callbacks t
  | Ast.tCast t _ A => traced_signature_callbacks t /\ traced_signature_callbacks A
  | _ => True
  end.

Lemma traced_signature_callback_here raw :
  traced_signature_callbacks raw ->
  forall Γ, wf_local Σ Γ -> inferred Γ raw (run raw (trans_local Γ)).
Proof. destruct raw; cbn [traced_signature_callbacks]; intros [here _]; exact here. Qed.

Local Ltac finish_signature_failure :=
  exists None; split; [|exact I];
  first [now apply direct_bind_none | apply hasdef_ret].

Lemma traced_infer_signature_correct raw :
  traced_signature_callbacks raw ->
  use_cumulativity = false ->
  forall Γ position depth, wf_local Σ Γ ->
  exists result,
    direct_infer_signature declarations universes (fun _ => view) (fun _ => run) raw (trans_local Γ) position depth ↦ result /\
    match result with
    | None => True
    | Some (ty, r) =>
        ∥ ∑ t T, (Σ ⨾ Γ ⊢ t : T) * (trans t = view raw) *
          (trans T = ty) * (fix_result_sort position t = Some r) *
          annotation_derivation (ej_infer Γ raw t T) ∥
    end.
Proof.
  revert raw. fix ih 1.
  intros raw callbacks disabled Γ position depth wfΓ.
  destruct raw; cbn [direct_infer_signature traced_signature_callbacks] in *;
    try solve [finish_signature_failure].
  - destruct callbacks as [_ [ct cA]].
    destruct (sort_correct _ _ _
      (traced_signature_callback_here _ cA Γ wfΓ)) as [[sA|] [sorted okA]];
      [|finish_signature_failure].
    destruct okA as [[A [[typedA eraseA] traceA]]].
    destruct (ih _ ct disabled Γ position depth wfΓ) as [[[ty r]|] [operand ok]];
      [|exists None; split; [eapply direct_bind_some; [exact sorted|now apply direct_bind_none]|exact I]].
    destruct ok as [[t [T [[[[typed erase] type_erase] residual] trace]]]].
    destruct (direct_check_value_noncumulative_correct wfΣ hInj hNorm hComparison conversion
      _ _ _ _ _ disabled typed typedA) as [[[]|] [checked ok]].
    + destruct ok as [checked_term].
      exists (Some (trans A, r)). split.
      * eapply direct_bind_some; [exact sorted|].
        eapply direct_bind_some; [exact operand|].
        eapply direct_bind_some; [now rw -type_erase -eraseA|].
        rw -eraseA. apply hasdef_ret.
      * apply sq. exists t, A. split; [now repeat split|].
        eapply cast; [exact traceA|exact eraseA|].
        eapply checking; [exact trace|now left|exact checked_term].
    + exists None. split; [|exact I].
      eapply direct_bind_some; [exact sorted|].
      eapply direct_bind_some; [exact operand|].
      apply direct_bind_none. now rw -type_erase -eraseA.
  - destruct callbacks as [_ [cA cB]].
    destruct (sort_correct _ _ _
      (traced_signature_callback_here _ cA Γ wfΓ)) as [[sa|] [sortedA okA]];
      [|finish_signature_failure].
    destruct okA as [[A [[typedA eraseA] traceA]]].
    destruct (eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:relevant;
      [|exists None; split; [eapply direct_bind_some; [exact sortedA|rw relevant; apply hasdef_ret]|exact I]].
    pose proof (rel := eqb_eq _ _ relevant).
    assert (domain : lift_typing typing Σ Γ (j_vass_s na A sa)).
    { split; [exact tt|]. exists sa. split; [exact typedA|]. constructor; split; [reflexivity|exact rel]. }
    assert (inner : wf_local Σ (Γ ,, vass na sa A)).
    { apply All_local_env_snoc; [exact wfΓ|exact domain]. }
    destruct position as [|position].
    + destruct (sort_correct _ _ _
        (traced_signature_callback_here _ cB _ inner)) as [[sb|] [sortedB okB]].
      * destruct okB as [[B [[typedB eraseB] traceB]]].
        exists (Some (Ast.tSort (Sort.sort_of_product sa sb), sb)). split.
        -- eapply direct_bind_some; [exact sortedA|]. rw relevant.
           eapply direct_bind_some; [|apply hasdef_ret].
           now rw trans_local_assumption eraseA in sortedB.
        -- apply sq. exists (tProd na sa sb A B), (tSort (Sort.sort_of_product sa sb)).
           split; [|now constructor].
           split; [split; [split; [now apply type_Prod|]|reflexivity]|reflexivity].
           cbn [trans view]. now rw eraseA eraseB.
      * exists None. split; [|exact I].
        eapply direct_bind_some; [exact sortedA|]. rw relevant.
        apply direct_bind_none. now rw trans_local_assumption eraseA in sortedB.
    + destruct (ih _ cB disabled _ position (S depth) inner) as [[[ty r]|] [inferred ok]].
      * destruct ok as [[B [T [[[[typed eraseB] type_erase] residual] traceB]]]].
        destruct (direct_sort_value_correct wfΣ hInj hNorm hComparison translated conversion _ _ _
          typed) as [[sb|] [sortedB okB]].
        -- destruct okB as [typedB].
           exists (Some (Ast.tSort (Sort.sort_of_product sa sb), r)). split.
           ++ eapply direct_bind_some; [exact sortedA|]. rw relevant.
              eapply direct_bind_some; [now rw trans_local_assumption eraseA in inferred|].
              eapply direct_bind_some; [|apply hasdef_ret].
              rw -type_erase. now rw trans_local_assumption eraseA in sortedB.
           ++ apply sq. exists (tProd na sa sb A B), (tSort (Sort.sort_of_product sa sb)).
              split; [|eapply product; [exact traceA|]].
              2: { eapply sorting; eassumption. }
              split; [split; [split; [now apply type_Prod|]|reflexivity]|exact residual].
              cbn [trans view]. now rw eraseA eraseB.
        -- exists None. split; [|exact I].
           eapply direct_bind_some; [exact sortedA|]. rw relevant.
           eapply direct_bind_some; [now rw trans_local_assumption eraseA in inferred|].
           apply direct_bind_none. rw -type_erase.
           now rw trans_local_assumption eraseA in sortedB.
      * exists None. split; [|exact I].
        eapply direct_bind_some; [exact sortedA|]. rw relevant.
        apply direct_bind_none. now rw trans_local_assumption eraseA in inferred.
  - destruct callbacks as [_ [cb [cA ct]]].
    destruct (sort_correct _ _ _
      (traced_signature_callback_here _ cA Γ wfΓ)) as [[sa|] [sortedA okA]];
      [|finish_signature_failure].
    destruct okA as [[A [[typedA eraseA] traceA]]].
    destruct (eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:relevant;
      [|exists None; split; [eapply direct_bind_some; [exact sortedA|rw relevant; apply hasdef_ret]|exact I]].
    pose proof (rel := eqb_eq _ _ relevant).
    destruct (check_correct _ _ _ (traced_signature_callback_here _ cb Γ wfΓ)
      _ _ typedA) as [[[]|] [checked okb]].
    + destruct okb as [[b [[typedb eraseb] traceb]]].
      assert (local_definition : lift_typing typing Σ Γ
          (Judge (Some b) A (Some sa) (Some na.(binder_relevance)))).
      { split; [exact typedb|]. exists sa. split; [exact typedA|].
        constructor; split; [reflexivity|exact rel]. }
      assert (inner : wf_local Σ (Γ ,, vdef na sa b A)).
      { apply All_local_env_snoc; [exact wfΓ|exact local_definition]. }
      destruct (ih _ ct disabled _ position (S depth) inner) as [[[ty r]|] [inferred ok]].
      * destruct ok as [[t [T [[[[typed erase_t] erase_T] result_sort] trace_t]]]].
        destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sT sortedT].
        exists (Some (Ast.subst0 [trans b] ty, r)). split.
        -- eapply direct_bind_some; [exact sortedA|]. rw relevant.
           eapply direct_bind_some; [now rw eraseA in checked|].
           eapply direct_bind_some; [now rw trans_local_definition eraseA eraseb in inferred|].
           rw -eraseb. apply hasdef_ret.
        -- apply sq. exists (tLetIn na sa b A t T), (subst0 [b] T).
           split; [|eapply binding; eassumption].
           split; [split; [split; [now eapply type_LetIn|]|]|exact result_sort].
           ++ cbn [trans view]. now rw eraseA eraseb erase_t.
           ++ rw trans_subst. cbn. now rw erase_T.
      * exists None. split; [|exact I].
        eapply direct_bind_some; [exact sortedA|]. rw relevant.
        eapply direct_bind_some; [now rw eraseA in checked|].
        apply direct_bind_none. now rw trans_local_definition eraseA eraseb in inferred.
    + exists None. split; [|exact I].
      eapply direct_bind_some; [exact sortedA|]. rw relevant.
      apply direct_bind_none. now rw eraseA in checked.
Qed.

Lemma traced_infer_recursive_signature_correct raw Γ position depth require_common_sort :
  traced_signature_callbacks raw ->
  (require_common_sort = true -> use_cumulativity = false) ->
  wf_local Σ Γ ->
  signature_correct Γ raw position require_common_sort
    (direct_infer_recursive_signature declarations universes (fun _ => view) (fun _ => run)
      require_common_sort raw (trans_local Γ) position depth).
Proof.
  intros callbacks mode wfΓ.
  destruct require_common_sort; cbn [direct_infer_recursive_signature].
  - destruct (traced_infer_signature_correct raw callbacks (mode eq_refl) Γ position depth wfΓ)
      as [[[ty r]|] [computed ok]]; [|finish_signature_failure].
    exists (Some (ty, Some r)). split.
    + eapply direct_bind_some; [exact computed|apply hasdef_ret].
    + destruct ok as [[t [T [[[[typed erase] type_erase] residual] trace]]]].
      apply sq. exists t, T. split; [|exact trace].
      split; [now repeat split|]. exists r. now split.
  - destruct (traced_signature_callback_here _ callbacks Γ wfΓ) as [[ty|] [computed ok]];
      [|finish_signature_failure].
    exists (Some (ty, None)). split.
    + eapply direct_bind_some; [exact computed|apply hasdef_ret].
    + destruct ok as [[t [T [[[typed erase] type_erase] trace]]]].
      apply sq. exists t, T. split; [|exact trace]. split; [now repeat split|exact I].
Qed.

Lemma block_types_correct Γ inputs (require_common_sort : bool) reference
    (correct : All (fun i => signature_correct Γ i.1.(TemplateBasicAst.dtype)
      i.1.(TemplateBasicAst.rarg) require_common_sort (i.2.1 tt)) inputs) :
  exists result, direct_recursive_types declarations universes (trans_local Γ)
      require_common_sort reference (map block_input inputs) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ ds, All2 direct_recursive_signature (direct_recursive_definitions (map block_input inputs)) ds *
        All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
        checked_fix_result_sorts (Σ := Σ) require_common_sort reference ds *
        All2 (signature_trace Γ) (direct_recursive_definitions inputs) ds ∥
    end.
Proof.
  induction correct as [|[raw [inferred body]] rest head tail ih] in reference |- *.
  - exists (Some tt). split; [apply hasdef_ret|].
    apply sq. exists []. split; [split; [split; constructor|]|constructor].
    destruct require_common_sort; [|exact I].
    destruct reference; [constructor|exists sProp; constructor].
  - cbn [direct_recursive_types map block_input fst snd TemplateBasicAst.map_def].
    destruct head as [[[ty residual]|] [inferred_ok head]];
      [|exists None; split; [now apply direct_bind_none|exact I]].
    destruct head as [[A [T [[[[typed erased] ty_eq] read] trace]]]].
    subst ty.
    destruct (direct_sort_value_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ typed)
      as [[s|] [sorted ok]];
      [|exists None; split; [eapply direct_bind_some; [exact inferred_ok|now apply direct_bind_none]|exact I]].
    destruct (eqb (relevance_of_sort s) raw.(TemplateBasicAst.dname).(binder_relevance)) eqn:rel;
      [|exists None; split; [eapply direct_bind_some; [exact inferred_ok|];
        eapply direct_bind_some; [exact sorted|rw rel; apply hasdef_ret]|exact I]].
    destruct ok as [sortedA].
    set (member := {| dname := raw.(TemplateBasicAst.dname); dtype := A;
      dsort := s; dbody := tRel 0; rarg := raw.(TemplateBasicAst.rarg) |}).
    assert (same_member : direct_recursive_signature (TemplateBasicAst.map_def view view raw) member).
    { apply box. split; [reflexivity|]. split; [symmetry; exact erased|reflexivity]. }
    assert (typed_member : on_def_type (lift_typing1 (typing Σ)) Γ member).
    { exact (recovered_assumption sortedA (eqb_eq _ _ rel)). }
    have trace_member : signature_trace Γ raw member := sorting _ _ _ _ _ trace sortedA.
    destruct require_common_sort.
    + destruct read as [r [-> read]].
      destruct (template_check_fix_result_sort universes reference r) as [s'|] eqn:compared;
        [|exists None; split; [eapply direct_bind_some; [exact inferred_ok|];
          eapply direct_bind_some; [exact sorted|rw rel compared; apply hasdef_ret]|exact I]].
      destruct (ih (Some s')) as [result [continued certificate]].
      exists result. split.
      * eapply direct_bind_some; [exact inferred_ok|].
        eapply direct_bind_some; [exact sorted|now rw rel compared].
      * destruct result; [|exact I].
        destruct certificate as [[ds [[[same types] sorts] traces]]].
        apply sq. exists (member :: ds). split; [split; [split; now constructor|]|now constructor].
        destruct reference as [refsort|].
        -- cbn [template_check_fix_result_sort] in compared.
           destruct (template_sort_compare universes refsort r) as [[|]|] eqn:cmp; try discriminate.
           injection compared as <-. cbn [checked_fix_result_sorts] in *.
           constructor; [|exact sorts].
           exists r. split; [exact read|].
           symmetry. exact (template_sort_compare_sound Σ _ _ cmp).
        -- cbn [template_check_fix_result_sort] in compared. injection compared as <-.
           exists r. constructor; [exists r; split; [exact read|reflexivity]|exact sorts].
    + destruct (ih reference) as [result [continued certificate]].
      exists result. split.
      * eapply direct_bind_some; [exact inferred_ok|].
        eapply direct_bind_some; [exact sorted|now rw rel].
      * destruct result; [|exact I].
        destruct certificate as [[ds [[[same types] _] traces]]].
        apply sq. exists (member :: ds). split; [split; [split; now constructor|exact I]|now constructor].
Qed.

Lemma block_bodies_correct Γ Ξ inputs ds
    (wfΞ : wf_local Σ (Γ ,,, Ξ))
    (same : All2 direct_recursive_signature (direct_recursive_definitions (map block_input inputs)) ds)
    (traces : All2 (signature_trace Γ) (direct_recursive_definitions inputs) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (correct : All (fun i : direct_recursive_input => checked (Γ ,,, Ξ)
      i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  exists result, direct_recursive_bodies declarations universes (trans_local Γ) (trans_local Ξ) (map block_input inputs) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ out, ProofProduct
        (map template_erased_definition out = direct_recursive_definitions (map block_input inputs))
        (All2 recursive_signature ds out *
          (All (on_def_type (lift_typing1 (typing Σ)) Γ) out *
           All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) out) *
          annotation_derivation (ej_mfix Γ Ξ (direct_recursive_definitions inputs) out)) ∥
    end.
Proof.
  induction inputs as [|[raw [inferred body]] rest ih] in ds, same, traces, types, correct |- *.
  - depelim same. exists (Some tt). split; [apply hasdef_ret|].
    apply sq. exists []. split; [reflexivity|]. repeat split; constructor.
  - depelim same. depelim types. depelim correct. depelim traces.
    destruct d as [[names [erased argument]]].
    pose proof (sorted := recursive_lifted_type wfΣ wfΞ o).
    destruct (c _ _ sorted)
      as [result [computed sound]].
    cbn [direct_recursive_bodies map block_input fst snd TemplateBasicAst.map_def] in *.
    assert (ctx : trans_local (Γ ,,, Ξ) = trans_local Ξ ++ trans_local Γ).
    { apply map_app. }
    rw ctx trans_lift in computed. rw trans_local_length erased.
    destruct result as [accepted|].
    + destruct (ih _ same traces types correct) as [result [executed spec]].
      exists result. split; [eapply direct_bind_some; eassumption|].
      destruct result; [|exact I]. destruct sound as [[b [[typed erasedb] traceb]]].
      destruct spec as [[out [erasedout [[signatures [outTypes outBodies]] traceout]]]].
      apply sq. exists ({| dname := y.(dname); dtype := y.(dtype); dsort := y.(dsort);
        dbody := b; rarg := y.(rarg) |} :: out).
      split.
      * cbn [map direct_recursive_definitions]. rw erasedout.
        f_equal. unfold template_erased_definition. destruct raw; cbn in *.
        now rw -names -erased -argument erasedb.
      * split; [|eapply block_cons; eassumption].
        split; [constructor; [apply box; repeat split; reflexivity|exact signatures]|].
        split; constructor; try assumption.
        exact (recovered_body sorted (recursive_declaration_relevance o) typed).
    + exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma block_correct
    {domain} (guard_sound : guard_spec_on domain) Γ is_cofix inputs n
    (allowed : domain (direct_recursive_definitions inputs))
    (wfΓ : wf_local Σ Γ)
    (types_correct : All (fun i : direct_recursive_input => signature_correct Γ
      i.1.(TemplateBasicAst.dtype) i.1.(TemplateBasicAst.rarg)
      (negb is_cofix && negb universes.(template_use_cumulativity)) (i.2.1 tt)) inputs)
    (bodies_correct : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i : direct_recursive_input => checked (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  inferred Γ
    (if is_cofix then Ast.tCoFix (direct_recursive_definitions inputs) n
     else Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations universes guard (trans_local Γ) is_cofix (direct_recursive_definitions inputs) (map block_input inputs) n).
Proof.
  unfold direct_recursive.
  destruct (block_types_correct _ _ _ None types_correct) as [[accepted|] [computed sound]].
  - destruct sound as [[ds [[[same types] sorts] traces]]].
    pose proof (wfΞ := recursive_context_certificate wfΣ Γ ds types wfΓ).
    pose proof (ctx := direct_recursive_context _ _ same). rw ctx.
    destruct (block_bodies_correct _ _ _ _ wfΞ same traces types (bodies_correct _ wfΞ))
      as [[checked|] [executed spec]].
    + destruct spec as [[out [erased [[signature [outTypes outBodies]] trace]]]].
      assert (body_types : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
      { now rw -(recursive_signature_context _ _ signature). }
      assert (reconstructed : annotation_derivation
        (ej_mfix Γ (fix_context out) (direct_recursive_definitions inputs) out)).
      { now rw -(recursive_signature_context _ _ signature). }
      assert (erased_view : map (TemplateBasicAst.map_def view view)
        (direct_recursive_definitions inputs) = map template_erased_definition out).
      { rw erased. unfold direct_recursive_definitions. now rw !map_map. }
      destruct (guard is_cofix (trans_local Γ) (direct_recursive_definitions inputs)) eqn:guarded.
      * exists (option_map TemplateBasicAst.dtype (nth_error (direct_recursive_definitions (map block_input inputs)) n)).
        split.
        -- eapply direct_bind_some; [exact computed|].
           eapply direct_bind_some; [exact executed|]. try rw guarded; apply hasdef_ret.
        -- rw -erased nth_error_map.
           destruct (nth_error out n) as [d|] eqn:selected; [|exact I]. cbn [option_map].
           pose proof (valid := guard_sound is_cofix Γ _ out allowed wfΓ outTypes body_types reconstructed erased_view guarded).
           assert (typed : ∥ Σ ⨾ Γ ⊢ (if is_cofix then tCoFix out n else tFix out n) : d.(dtype) ∥).
           { destruct is_cofix.
             - destruct valid as [g shape]. apply sq. eapply type_CoFix; first [eassumption|eauto].
             - destruct valid as [g [shape [obs]]]. apply sq. eapply type_Fix; try eassumption; try solve [eauto].
               split; [exact shape|]. intros disabled.
               apply (recursive_signature_result_sort _ _ signature).
               cbn [negb andb] in sorts.
               change (checked_fix_result_sorts (Σ := Σ) (negb use_cumulativity) None ds) in sorts.
               now rw disabled in sorts. }
           destruct typed as [typed]. apply sq. exists (if is_cofix then tCoFix out n else tFix out n), d.(dtype).
           split; [split; [split; [exact typed|]|reflexivity]|exact (recursive Γ is_cofix _ out n d reconstructed selected typed)].
           destruct is_cofix; cbn [direct_cast_view]; rw erased_view; reflexivity.
      * exists None. split; [|exact I].
        eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact executed|]. try rw guarded; apply hasdef_ret.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      now apply direct_bind_none.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

(** Partial application spines have separate source and erased heads.
    Saturation is decided once, on the whole spine. *)
Definition argument_view (i : direct_argument) : direct_argument := (view i.1, i.2).

Lemma apply_correct Γ src rawf rawa function_type argument
    (function_correct : inferred_at Γ src rawf function_type)
    (argument_correct : checked Γ rawa argument) :
  inferred_at Γ (Ast.mkApps src [rawa]) (Ast.mkApps rawf [view rawa])
    (direct_apply declarations universes (trans_local Γ) (view rawa) function_type argument).
Proof.
  destruct function_correct as [[F|] [computed sound]].
  - destruct sound as [[f [X [[[typed erased] type_erased] trace]]]]. subst F rawf.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sx sortedX].
    destruct (direct_product_view_total_with_reduction head_reduction _ _ _ sortedX)
      as [H [exposed [[[typedH converted] reduced]]]].
    destruct (trans H) eqn:shape;
      try solve [exists None; split; [unfold direct_apply; apply direct_bind_none;
        unfold direct_application; eapply direct_bind_some; [exact computed|];
        eapply direct_bind_some; [exact exposed|apply hasdef_ret]|exact I]].
    destruct (template_trans_product_inv _ _ _ _ shape)
      as [sa [sb [A [B [[shapeH erasedA] erasedB]]]]].
    assert (typedf : typing Σ Γ f (tProd na sa sb A B)).
    { rw -shapeH. eapply (typing_source_surface_core wfΣ hInj hNorm); [|exact typedH].
      eapply type_Conv; [exact typed|exact typedH|exact converted]. }
    destruct (source_surface_core_typing_sort wfΣ hInj hNorm typedH) as [sc typedC]. rw shapeH in typedC.
    destruct (inversion_tProd typedC) as [domain sortedB].
    destruct (argument_correct _ _ (unlift_TypUniv domain))
      as [[[]|] [checked sounda]].
    + destruct sounda as [[a [[typeda eraseda] tracea]]].
      exists (Some (Ast.subst0 [view rawa] (trans B))). split.
      * unfold direct_apply. eapply direct_bind_some; [|apply hasdef_ret].
        unfold direct_application. eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact exposed|].
        rw -erasedA -erasedB.
        eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * apply sq.
        eexists (tApp _ sa sb A B f a), (subst0 [a] B).
        split.
        2: { eapply application; [exact trace|exact tracea| |].
             - cbn [trans]. now rw erasedA erasedB.
             - exists H. now split. }
        split; [split|].
        -- eapply type_App; [exact domain|exact sortedB|exact typedf|exact typeda].
        -- cbn [trans]. now rw eraseda.
        -- rw trans_subst. cbn. now rw eraseda.
    + exists None. split; [|exact I].
      unfold direct_apply. apply direct_bind_none.
      unfold direct_application. eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposed|]. rw -erasedA.
      now apply direct_bind_none.
  - exists None. split; [|exact I]. unfold direct_apply. apply direct_bind_none.
    unfold direct_application. now apply direct_bind_none.
Qed.

Lemma spine_correct Γ src rawf arguments function_type
    (function_correct : inferred_at Γ src rawf function_type)
    (arguments_correct : All (fun a =>
      checked Γ a.1 a.2) arguments) :
  inferred_at Γ (Ast.mkApps src (map fst arguments))
    (Ast.mkApps rawf (map (fun i : direct_argument => view i.1) arguments))
    (direct_spine declarations universes (trans_local Γ) (map argument_view arguments) function_type).
Proof.
  induction arguments as [|[a inferred] rest ih] in src, rawf, function_type,
      function_correct, arguments_correct |- *.
  - exact function_correct.
  - depelim arguments_correct. cbn [direct_spine map argument_view fst snd] in *.
    rw -(AstUtils.mkApps_app src [a] (map fst rest))
       -(AstUtils.mkApps_app rawf [view a] (map (fun i : direct_argument => view i.1) rest)).
    apply ih; [now apply apply_correct|assumption].
Qed.


Definition branch_input (i : direct_case_branch) : direct_case_branch :=
  (Ast.map_branch view i.1, i.2).

Lemma branches_correct Γ ci md id p rawmd rawid cds (k : nat) inputs
    (wfΓ : wf_local Σ Γ)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
    (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
    (returns : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p ⊢ p.(preturn) : tSort p.(psort))
    (constructors : forall j cd, nth_error cds j = Some cd -> declared_constructor Σ (ci.(ci_ind), Nat.add k j) md id cd)
    (correct : All (fun i : direct_case_branch => forall Δ, wf_local Σ (Γ ,,, Δ) ->
      checked (Γ ,,, Δ) i.1.(Ast.bbody) (i.2 (trans_local (Γ ,,, Δ)))) inputs) :
  exists result,
    direct_case_branches declarations universes (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
      (map (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes)))) cds) k (map branch_input inputs) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ brs,
        (All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs *
         All2 (fun cd br => wf_branch cd br) cds brs) *
        (map template_erased_branch brs = map fst (map branch_input inputs)) *
        annotation_derivation (ej_branches Γ ci p p.(psort) md id
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cds (map fst inputs) brs) ∥
    end.
Proof.
  induction cds as [|cd cds ih] in k, inputs, constructors, correct |- *;
    destruct inputs as [|[rawbr infer] inputs]; cbn [map direct_case_branches branch_input Ast.map_branch Ast.bcontext fst snd];
    try solve [exists None; split; [apply hasdef_ret|exact I]].
  - exists (Some tt). split; [apply hasdef_ret|]. apply sq. exists []. repeat split; constructor.
  - depelim correct.
    destruct (direct_case_names rawbr.(Ast.bcontext)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_instance md.(ind_universes)) cd).(Ast.Env.cstr_args)) eqn:names;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (direct_branch_names_certificate ci.(ci_ind) md cd _ names) as [[cache erased_names] shape].
    pose (br := {| bcontext := map2 set_binder_name rawbr.(Ast.bcontext) (cstr_branch_context ci.(ci_ind) md cd);
      bbody := tRel 0 |}).
    pose proof (parameters := template_case_parameters wfΣ declared side).
    pose proof side as side0. destruct side0 as [_ predicate_shape instance _ predcache _ _ _ _ _ _ _].
    assert (declared_cd : declared_constructor Σ (ci.(ci_ind), k) md id cd).
    { replace k with (Nat.add k 0) by lia. apply constructors. reflexivity. }
    pose proof (wfBranch := recovered_constructor_context_wf wfΣ wfΓ declared_cd instance parameters (br := br) cache).
    pose proof (sorted := direct_branch_type_sorting wfΣ Γ ci md id p k cd br wfΓ declared_cd
      predicate_shape instance predcache parameters returns cache wfBranch).
    pose proof (computed := template_case_branch_application wfΣ declared_cd side block body (br := br) cache).
    change (forget_types br.(bcontext) = rawbr.(Ast.bcontext)) in erased_names.
    change (template_branch_application ci rawmd rawid (template_erased_predicate p)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_instance md.(ind_universes)) cd) k (forget_types br.(bcontext)) = Some (trans_local (inst_case_branch_context p br),
        trans (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2)) in computed.
    rw erased_names -(case_branch_context_eq (p := p) (br := br) cache) in computed.
    rw computed. cbn.
    destruct (c _ wfBranch _ _ sorted) as [[[]|] [checked typed]].
    + rw /trans_local /app_context !map_app in checked.
      destruct typed as [[b [[typed erased] trace]]].
      assert (constructors_tail : forall j cd', nth_error cds j = Some cd' ->
        declared_constructor Σ (ci.(ci_ind), Nat.add (S k) j) md id cd').
      { intros j cd' found. replace (Nat.add (S k) j) with (Nat.add k (S j)) by lia. exact (constructors (S j) cd' found). }
      destruct (ih (S k) inputs constructors_tail correct) as [result [tail tail_spec]].
      exists result. split.
      * eapply direct_bind_some; [exact checked|exact tail].
      * destruct result; [|exact I]. destruct tail_spec as [[brs [[[conditions shapes] erased_brs] traces]]].
        apply sq. exists ({| bcontext := br.(bcontext); bbody := b |} :: brs).
        split; [|eapply branches_cons; [symmetry; exact erased_names|exact trace|exact traces]].
        split; [split|].
        -- constructor; [split; [exact cache|split; [exact wfBranch|split; assumption]]|exact conditions].
        -- constructor; [change (wf_branch_gen cd (forget_types br.(bcontext))); now rw erased_names|exact shapes].
        -- change ({| Ast.bcontext := forget_types br.(bcontext); Ast.bbody := trans b |} :: map template_erased_branch brs =
          Ast.map_branch view rawbr :: map fst (map branch_input inputs)).
          rw erased erased_names erased_brs. now destruct rawbr.
    + rw /trans_local /app_context !map_app in checked.
      exists None. split; [now apply direct_bind_none|exact I].
Qed.

Context
  (valid_instance_spec : forall univs inst,
    valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst).

Theorem case_correct Γ ci srcp srcc rawp rawc params indices motive scrutinee branches
    (wfΓ : wf_local Σ Γ)
    (samep : rawp = Ast.map_predicate (fun u => u) view view srcp)
    (samec : rawc = view srcc)
    (params_erased : map fst params = rawp.(Ast.pparams))
    (indices_erased : forall inversion, rawp.(Ast.pinvert) = Some inversion -> map fst indices = inversion)
    (arguments_correct : All2 (fun r (i : direct_argument) => direct_check_with_trace_contract (Σ := Σ) Γ
      (fun a A => annotation_derivation (ej_check Γ r a A)) i.1 i.2)
      (srcp.(Ast.pparams) ++ option_default (fun xs => xs) srcp.(Ast.pinvert) []) (params ++ indices))
    (motive_correct : forall Δ, wf_local Σ (Γ ,,, Δ) ->
      inferred (Γ ,,, Δ) srcp.(Ast.preturn) (motive (trans_local (Γ ,,, Δ))))
    (scrutinee_correct : inferred Γ srcc scrutinee)
    (branch_checks : All (fun i : direct_case_branch => forall Δ, wf_local Σ (Γ ,,, Δ) ->
      checked (Γ ,,, Δ) i.1.(Ast.bbody) (i.2 (trans_local (Γ ,,, Δ)))) branches) :
  inferred Γ (Ast.tCase ci srcp srcc (map fst branches))
    (direct_case declarations universes valid_instance (trans_local Γ) ci rawp rawc params indices motive scrutinee (map branch_input branches)).
Proof.
  unfold direct_case.
  destruct (template_inductive declarations ci.(ci_ind)) as [[rmd rid]|] eqn:lookup;
    destruct rawp.(Ast.pinvert) as [inversion|] eqn:inverted;
    try solve [exists None; split; [apply hasdef_ret|exact I]].
  destruct (_ && _ && _) eqn:prechecked;
    [|exists None; split; [apply hasdef_ret|exact I]].
  move/andP: prechecked=> [prechecked names]. move/andP: prechecked=> [valid count].
  destruct (direct_inductive_lookup translated _ _ _ lookup) as [md [id [[declared block] body]]].
  rw (direct_translated_universes _ _ _ block) in valid. apply valid_instance_spec in valid.
  rw (template_translated_npars _ _ _ block) in count. apply Nat.eqb_eq in count.
  pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared valid).1).
  assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (ind_telescope md id rawp.(Ast.puinst)))))).
  { now rw subst_telescope_empty List.rev_involutive. }
  destruct (direct_arguments_with_trace_correct wfΣ _ _ [] _ _ _ wfΔ arguments_correct)
    as [[[]|] [checked_arguments arguments_sound]].
  2: { exists None. split; [|exact I]. apply direct_bind_none.
       rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments. }
  destruct arguments_sound as [[args [[typed_args erased_args] args_trace]]].
  rw subst_telescope_empty in typed_args args_trace.
  rw map_app params_erased (indices_erased _ eq_refl) in erased_args.
  destruct (direct_case_arguments wfΣ declared typed_args erased_args count)
    as [pars [inds [[[args_split erased_pars] erased_inds] typed_pars]]].
  destruct (direct_predicate_names_certificate ci.(ci_ind) md id rid rawp.(Ast.pcontext) Sort.type0
    _ _ _ _ body names) as [cache erased_names].
  pose (p0 := {| pparams := pars; pindices := inds; psort := Sort.type0; puinst := rawp.(Ast.puinst);
    pcontext := map2 set_binder_name rawp.(Ast.pcontext) (ind_predicate_context ci.(ci_ind) md id);
    preturn := tRel 0 |}).
  pose proof (wfPred := recovered_cached_predicate_context_wf wfΣ
    (direct_predicate_context_wf wfΣ Γ ci.(ci_ind) md id rawp.(Ast.puinst) pars wfΓ declared valid typed_pars) cache).
  change (wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p0)) in wfPred.
  pose proof (computed_context := direct_predicate_context_trans declared (p := p0) valid cache typed_pars block body).
  assert (same_context : template_predicate_context ci rmd rid rawp =
    template_predicate_context ci rmd rid (template_erased_predicate p0)).
  { unfold template_predicate_context. cbn [p0 template_erased_predicate Ast.pparams Ast.puinst Ast.pcontext pparams puinst pcontext].
    unfold forget_types in erased_names. now rw erased_pars erased_names. }
  rw same_context computed_context.
  destruct (sort_correct _ _ _ (motive_correct _ wfPred))
    as [[s|] [sorted_motive motive_sound]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some.
       - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
       - apply direct_bind_none. rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive. }
  destruct motive_sound as [[P [[typed_motive erased_motive] motive_trace]]].
  change (trans P = (Ast.map_predicate (fun u => u) view view srcp).(Ast.preturn)) in erased_motive. rw -samep in erased_motive.
  pose (p := {| pparams := pars; pindices := inds; psort := s; puinst := rawp.(Ast.puinst);
    pcontext := p0.(pcontext); preturn := P |}).
  assert (erased_p : template_erased_predicate p = rawp).
  { unfold template_erased_predicate. cbn [p p0 pparams pindices psort puinst pcontext preturn].
    change (forget_types p0.(pcontext) = rawp.(Ast.pcontext)) in erased_names.
    change ({| Ast.puinst := rawp.(Ast.puinst); Ast.pparams := map trans pars;
      Ast.pcontext := forget_types p0.(pcontext); Ast.preturn := trans P; Ast.pinvert := Some (map trans inds) |} = rawp).
    rw erased_pars erased_names erased_motive erased_inds -inverted. now destruct rawp. }
  destruct (direct_case_shape ci rmd rid rawp s) eqn:shape.
  2: { exists None. split; [|exact I]. eapply direct_bind_some.
       - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
       - eapply direct_bind_some.
         + rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive.
         + rw shape. apply hasdef_ret. }
  assert (annotations : case_annotation_constraints (Σ := Σ) ci p s md id inds).
  { eapply direct_case_shape_sound; [exact block|exact body|exact valid|exact cache|]. now rw erased_p. }
  assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s md id inds
    (case_predicate_context ci.(ci_ind) md id p)).
  { destruct annotations. constructor; try assumption. cbn [p pparams]. now rw -args_split. }
  assert (sorted_head : typing Σ Γ (tInd ci.(ci_ind) rawp.(Ast.puinst) (pars ++ inds))
    (tSort (subst_instance_sort rawp.(Ast.puinst) id.(ind_sort)))).
  { eapply type_Ind; try first [eassumption|apply wf_local_c_of_wf_local; eassumption]. now rw -args_split. }
  destruct (check_correct _ _ _ scrutinee_correct _ _ sorted_head)
    as [[[]|] [checked_scrutinee scrutinee_sound]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some.
       - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
       - eapply direct_bind_some.
         + rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive.
         + rw shape. apply direct_bind_none. cbn [trans] in checked_scrutinee. rw map_app erased_pars erased_inds in checked_scrutinee. exact checked_scrutinee. }
  destruct scrutinee_sound as [[c [[typed_scrutinee erased_c] scrutinee_trace]]]. rw -samec in erased_c.
  assert (constructors : forall j cd, nth_error id.(ind_ctors) j = Some cd ->
    declared_constructor Σ (ci.(ci_ind), j) md id cd).
  { intros j cd found. split; assumption. }
  destruct (branches_correct Γ ci md id p rmd rid id.(ind_ctors) 0 branches wfΓ declared side
    block body typed_motive constructors branch_checks) as [result [checked_branches branches_sound]].
  assert (run : forall result_type,
    (direct_bind (direct_case_branches declarations universes (trans_local Γ) ci rmd rid rawp rid.(Ast.Env.ind_ctors) 0 (map branch_input branches))
      (fun _ => p_ret (template_motive_application ci rmd rid rawp inversion rawc))) ↦ result_type ->
    direct_bind (direct_arguments declarations universes (trans_local Γ)
      (template_inductive_telescope rawp.(Ast.puinst) rmd rid) [] (params ++ indices))
      (fun _ => direct_bind (direct_sort declarations universes
        (trans_local (case_predicate_context ci.(ci_ind) md id p0) ++ trans_local Γ)
        (motive (trans_local (case_predicate_context ci.(ci_ind) md id p0) ++ trans_local Γ)))
        (fun s0 => if direct_case_shape ci rmd rid rawp s0 then
          direct_bind (direct_check declarations universes (trans_local Γ) scrutinee
            (Ast.mkApps (Ast.tInd ci.(ci_ind) rawp.(Ast.puinst)) (rawp.(Ast.pparams) ++ inversion)))
            (fun _ => direct_bind (direct_case_branches declarations universes (trans_local Γ) ci rmd rid rawp rid.(Ast.Env.ind_ctors) 0 (map branch_input branches))
              (fun _ => p_ret (template_motive_application ci rmd rid rawp inversion rawc)))
          else p_ret None)) ↦ result_type).
  { intros result_type done. eapply direct_bind_some.
    - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
    - eapply direct_bind_some.
      + rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive.
      + rw shape. eapply direct_bind_some; [|exact done].
        cbn [trans] in checked_scrutinee. now rw map_app erased_pars erased_inds in checked_scrutinee. }
  rw erased_p in checked_branches.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) in run |- *.
  destruct result as [[]|].
  - destruct branches_sound as [[brs [[[typed_branches shapes] erased_branches] branch_trace]]].
    pose proof (result_type := template_case_motive_application wfΣ declared (p := p) (indices := inds) typed_scrutinee side block body).
    rw erased_p erased_inds erased_c in result_type.
    exists (Some (trans (case_type (case_predicate_context ci.(ci_ind) md id p) p inds c))). split.
    + apply run. eapply direct_bind_some; [exact checked_branches|]. rw result_type. apply hasdef_ret.
    + apply sq. exists (tCase ci p c brs), (case_type (case_predicate_context ci.(ci_ind) md id p) p inds c).
      split.
      2: { assert (predicate_names : srcp.(Ast.pcontext) = forget_types p.(pcontext)).
           { pose proof (f_equal (@Ast.pcontext Ast.term) erased_p) as names_equal.
             rw samep in names_equal.
             symmetry. exact names_equal. }
           eapply elimination; [eassumption|exact predicate_names|eassumption|eassumption|eassumption|].
           cbn [p p0 pparams pindices puinst]. now rw -args_split. }
      split; [split|reflexivity].
      * eapply type_Case; try first [eassumption|apply case_side_conditions_c_of; eassumption].
        -- apply case_branch_typing_c_of. constructor; [|exact typed_branches].
           unfold wf_branches, wf_branches_gen. eapply All2_Forall2; [exact shapes|exact (fun _ _ shape => shape)].
        -- exact (case_type_sorting (wfΣ := wfΣ) (p := p) declared typed_motive side typed_scrutinee).
      * cbn [direct_cast_view]. rw -samep -samec.
        change (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
          Ast.tCase ci rawp rawc (map (Ast.map_branch view) (map fst branches))).
        now rw erased_p erased_c erased_branches !map_map.
  - exists None. split; [apply run; now apply direct_bind_none|exact I].
Qed.

Import PCUICPrimitiveFree.
Context {retro : RetroknowledgeWellformed Σ}
  (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s).

Local Lemma global_correct Γ src (wfΓ : wf_local Σ Γ)
    (same_view : view src = direct_global_checked_view declarations valid_instance src)
    (same_run : run src (trans_local Γ) =
      direct_global_infer declarations universes valid_instance (trans_local Γ) src) :
  inferred Γ src (run src (trans_local Γ)).
Proof.
  destruct (direct_global_infer_with_trace_correct wfΣ translated valid_instance valid_instance_spec Γ src wfΓ)
    as [[A|] [exec spec]]; eexists; split; try now rw same_run.
  2: exact I.
  destruct spec as [[t [T [[[typed erased] returned] origin]]]]. subst A.
  have view_t : trans t = view src by now rw same_view.
  have computed : run src (trans_local Γ) ↦ Some (trans T) by now rw same_run.
  apply sq. exists t, T.
  exact (((typed, view_t), eq_refl), global _ _ _ _ computed view_t typed origin).
Qed.

Local Lemma leaf_correct Γ src
    (same : view src = src)
    (correct : direct_inference_with_trace_correct (Σ := Σ) Γ src (direct_leaf_origin (Σ := Σ) src)
      (run src (trans_local Γ))) :
  inferred Γ src (run src (trans_local Γ)).
Proof.
  destruct correct as [[A|] [exec spec]]; eexists; split; [exact exec| |exact exec|exact I].
  destruct spec as [[t [T [[[typed erased] returned] origin]]]].
  apply sq. exists t, T. rewrite /inference_spec /result_spec same.
  exact (((typed, erased), returned), leaf _ _ _ _ origin).
Qed.

Local Abbreviation argument_trace Γ :=
  (fun r a A => annotation_derivation (ej_check Γ r a A)).

Local Lemma checked_arguments_with_trace Γ raw (check : Ast.term -> Ast.term -> partial (option unit)) :
  All (fun r => checked Γ r (check r)) raw ->
  All2 (fun r (i : direct_argument) => direct_check_with_trace_contract (Σ := Σ) Γ
    (argument_trace Γ r) i.1 i.2) raw (map (fun r => (view r, check r)) raw).
Proof.
  induction 1; cbn; constructor; assumption.
Qed.

Lemma projection_correct Γ p raw inferred_c (correct : inferred Γ raw inferred_c) :
  inferred Γ (Ast.tProj p raw)
    (direct_projection declarations universes (trans_local Γ) p (view raw) inferred_c).
Proof.
  destruct correct as [[A|] [computed sound]].
  - destruct sound as [[c [F [[[typed erased] returned] trace]]]]. subst A.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
    destruct (direct_head_total_with_reduction head_reduction _ _ _ sorted)
      as [H [exposed [[[typedH converted] reduced]]]].
    exists (direct_projection_result declarations p (trans c) (trans H)). split.
    + unfold direct_projection. rw -erased. eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposed|apply hasdef_ret].
    + destruct (direct_projection_result declarations p (trans c) (trans H)) as [returned_type|] eqn:result;
        [|exact I].
      assert (typed_c : Σ ⨾ Γ ⊢ c : H) by (eapply type_Conv; eassumption).
      destruct (direct_projection_result_with_trace_sound wfΣ hInj hNorm translated Γ p c H s _
        typed_c typedH result) as [[u [pars [sP [T [[shape projection_typed] returned]]]]]].
      destruct (inversion_tProj projection_typed)
        as (md & id & cd & pd & declared & instance_ok & subject & count & parameters & sorted_type & sort_eq).
      set (exact_type := subst0 (c :: List.rev pars) pd.(proj_type)@[u]).
      have typed_exact : Σ ⨾ Γ ⊢ tProj p u pars sP c : exact_type.
      { eapply type_Proj; eassumption. }
      have type_origin : TemplateAnnotationSearch.principal_type Σ Γ (tProj p u pars sP c) = Some exact_type.
      { pose proof (declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
        apply declared_projection_lookup_gen in found.
        change (PCUICAst.PCUICLookup.lookup_projection Σ p = Some (md, id, cd, pd)) in found.
        cbn [TemplateAnnotationSearch.principal_type]. now rw found. }
      have exact_result : direct_projection_result declarations p (trans c)
          (trans (tInd p.(proj_ind) u pars)) = Some (trans exact_type).
      { unfold exact_type. eapply direct_projection_result_complete; eassumption. }
      have exact_returned : trans exact_type = returned_type.
      { rw -shape TemplateConversionReduction.source_surface_core_trans in exact_result.
        rw result in exact_result. now inversion exact_result. }
      apply sq. exists (tProj p u pars sP c), exact_type.
      split; [split; [split|]|]; try assumption.
      * cbn [trans direct_cast_view]. now rw erased.
      * eapply projection; [exact trace| |exact typed_exact|exact type_origin].
        exists H. now split.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Local Lemma direct_bind_result {X Y} (input : partial (option X))
    (continue : X -> partial (option Y)) result :
  direct_bind input continue ↦ Some result ->
  exists x, continue x ↦ Some result.
Proof.
  unfold direct_bind.
  intros execution.
  destruct (TemplateConversionLazyDeltaCorrectness.TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ execution)
    as [[x|] [_ rest]].
  - now exists x.
  - apply TemplateConversionLazyDeltaCorrectness.TemplateLazyDeltaCorrectness.hasdef_ret_inv in rest. discriminate.
Qed.

Local Lemma direct_array_result u raw_type type_check default_check values name result :
  primitive_constant Σ primArray = Some name ->
  direct_array_literal declarations universes valid_sort u raw_type type_check default_check
    values ↦ Some result ->
  Ast.mkApps (Ast.tConst name [u]) [raw_type] = result.
Proof.
  intros primitive execution. unfold direct_array_literal in execution.
  change (universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_array))
    with (primitive_constant Σ primArray) in execution.
  rw primitive in execution.
  destruct (template_lookup declarations name) as [[constant|inductive]|];
    try (apply TemplateConversionLazyDeltaCorrectness.TemplateLazyDeltaCorrectness.hasdef_ret_inv in execution; discriminate).
  destruct (valid_sort (sType u));
    [|apply TemplateConversionLazyDeltaCorrectness.TemplateLazyDeltaCorrectness.hasdef_ret_inv in execution; discriminate].
  apply direct_bind_result in execution as [? execution].
  apply direct_bind_result in execution as [? execution].
  apply direct_bind_result in execution as [? execution].
  now apply TemplateConversionLazyDeltaCorrectness.TemplateLazyDeltaCorrectness.hasdef_ret_inv in execution; injection execution.
Qed.

Local Abbreviation test := (direct_check_with declarations universes valid_instance run).

Lemma apps_correct Γ x a args (wfΓ : wf_local Σ Γ)
    (head_correct : inferred Γ x (run x (trans_local Γ)))
    (args_correct : All (fun y => checked Γ y (test y (trans_local Γ))) (a :: args))
    (canonical : Ast.isApp x = false) :
  inferred Γ (Ast.tApp x (a :: args)) (run (Ast.tApp x (a :: args)) (trans_local Γ)).
Proof.
  pose (inputs := map (fun y => (y, test y (trans_local Γ))) (a :: args)).
  destruct (direct_saturated declarations x #|a :: args|) eqn:sat.
  - pose proof (arguments := checked_arguments_with_trace Γ _ _ args_correct).
    pose proof (ok := direct_global_application_with_trace_correct wfΣ translated valid_instance
      valid_instance_spec Γ x _ _ _ wfΓ arguments).
    destruct ok as [[A|] [exec spec]]; eexists; split;
      try (cbn [template_direct_infer_terms]; now rw canonical sat).
    2: exact I.
    destruct spec as [[t [T [[[typed erased] returned] trace]]]]. subst A.
    apply sq. exists t, T. split; [repeat split; try assumption|now apply saturated].
    cbn [direct_cast_view]. rw canonical sat. now rw map_map in erased.
  - assert (arguments : All (fun i : direct_argument => checked Γ i.1 i.2) inputs).
    { unfold inputs. apply All_map. exact args_correct. }
    pose proof (ok := spine_correct Γ x (view x) inputs _ head_correct arguments).
    assert (shape : Ast.mkApps x (a :: args) = Ast.tApp x (a :: args)).
    { destruct x; try reflexivity; discriminate. }
    unfold inputs in ok. rw !map_map in ok.
    cbn [fst] in ok.
    rw map_id shape in ok. unfold inferred, inference_spec. cbn [direct_cast_view template_direct_infer_terms].
    rw canonical sat. exact ok.
Qed.

Definition recursive_input Γ (co : bool) (d : TemplateBasicAst.def Ast.term) : direct_recursive_input :=
  (d, ((fun _ : unit => direct_infer_recursive_signature declarations universes (fun _ => view) (fun _ => run)
      (negb co && negb universes.(template_use_cumulativity)) d.(TemplateBasicAst.dtype)
      (trans_local Γ) d.(TemplateBasicAst.rarg) 0),
    test d.(TemplateBasicAst.dbody))).

Lemma recursive_correct {domain} (guard_sound : guard_spec_on domain)
    Γ (co : bool) ds n (allowed : domain ds) (wfΓ : wf_local Σ Γ)
    (types : All (fun d => traced_signature_callbacks d.(TemplateBasicAst.dtype)) ds)
    (bodies : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun d => checked (Γ ,,, Ξ) d.(TemplateBasicAst.dbody)
        (test d.(TemplateBasicAst.dbody) (trans_local (Γ ,,, Ξ)))) ds) :
  let src := if co then Ast.tCoFix ds n else Ast.tFix ds n in
  inferred Γ src (run src (trans_local Γ)).
Proof.
  unshelve epose proof (ok := block_correct guard_sound Γ co (map (recursive_input Γ co) ds) n _ wfΓ
    _ _).
  { unfold direct_recursive_definitions. rw map_map. cbn [recursive_input fst]. now rw map_id. }
  { apply All_map. eapply All_impl; [exact types|].
    intros d callbacks. cbn [recursive_input fst snd].
    eapply traced_infer_recursive_signature_correct; [exact callbacks| |exact wfΓ].
    destruct co; cbn; try discriminate.
    change (negb use_cumulativity = true -> use_cumulativity = false).
    now destruct use_cumulativity. }
  { intros Ξ w. apply All_map. exact (bodies Ξ w). }
  unfold direct_recursive_definitions in ok. rw !map_map in ok.
  cbn [recursive_input fst] in ok.
  rw map_id in ok. destruct co; exact ok.
Qed.

(** A single induction handles the unrestricted and cast-free statements.
    In the latter the hypothesis must follow the original subterms, before
    [direct_cast_view] can erase any evidence of a source cast. *)
Section Fragment.
Variable restricted : bool.
Local Definition permits (b : bool) := restricted = true -> b = true.
Local Definition permitted (t : Ast.term) := permits (TemplateContract.cast_free t).
Local Definition permitted_block ds := restricted = true -> cast_free_block ds.
Context (guard_sound : guard_spec_on permitted_block).

Local Lemma permits_and a b : permits (a && b) -> permits a /\ permits b.
Proof.
  intros h. split; intro r; specialize (h r); apply andb_true_iff in h; tauto.
Qed.

Local Ltac decompose_free :=
  repeat match goal with
  | h : permits (_ && _) |- _ => apply permits_and in h as [? ?]
  end.
Local Ltac inf ih := eapply (fun p w => proj1 (ih _ _ p w)); [assumption|].
Local Ltac chk ih := eapply (fun p w => proj2 (ih _ _ p w)); [assumption|].
Local Ltac free_list xs h :=
  let elt := fresh "elt" in revert h; induction xs as [|elt rest tail]; intro h; [constructor|];
  cbn [forallb] in h; decompose_free; constructor; [|now apply tail].

Local Ltac traced_callbacks_from_ih ih :=
  lazymatch goal with
  | |- traced_signature_callbacks ?subject =>
    let source_free := fresh "source_free" in
    assert (source_free : permitted subject) by assumption;
    revert source_free; generalize subject;
    let walk := fresh "signature_walk" in
    let signature := fresh "signature_term" in
    let free := fresh "signature_free" in
    fix walk 1; intros signature free;
    let here := fresh "signature_here" in
    assert (here : forall Δ, wf_local Σ Δ ->
      inferred Δ signature (run signature (trans_local Δ))) by (intros; now inf ih);
    destruct signature; (cbn [traced_signature_callbacks];
    split; [exact here|]);
    unfold permitted, TemplateContract.cast_free in free;
    cbn [TemplateContract.term_forall andb] in free;
    decompose_free; repeat split; try reflexivity; apply walk;
    first [assumption|unfold permitted; intros mode; specialize (free mode); discriminate]
  end.

(** Full structural inference with reconstruction evidence. Guard validation
    is used only after both recursive passes have produced [ej_mfix]. *)
Local Theorem fragment_correct raw : forall Γ, permitted raw -> wf_local Σ Γ ->
  inferred Γ raw (run raw (trans_local Γ)) /\
  checked Γ raw (test raw (trans_local Γ)).
Proof.
  revert raw. fix ih 1. intros raw Γ free wfΓ.
  assert (result : inferred Γ raw (run raw (trans_local Γ))).
  { unfold permitted, TemplateContract.cast_free in free. destruct raw;
      cbn [TemplateContract.term_forall andb] in free; decompose_free;
      try solve [eexists; split; [apply hasdef_ret|exact I]];
      try solve [apply leaf_correct; [reflexivity|];
        cbn [template_direct_infer_terms template_direct_infer];
        first [now apply (direct_constant_with_trace_correct translated valid_instance valid_instance_spec)
              |now apply (direct_Int_literal_with_trace_correct translated)
              |now apply (direct_Float_literal_with_trace_correct translated)
              |now apply (direct_String_literal_with_trace_correct translated)
              |now apply (direct_nat_literal_with_trace_correct wfΣ hInj hNorm translated)]].
    - cbn [template_direct_infer_terms template_direct_infer].
      rw /trans_local nth_error_map.
      destruct (nth_error Γ n) as [d|] eqn:found.
      + eexists. split; [apply hasdef_ret|]. apply sq.
        exists (tRel n), (lift0 (S n) d.(decl_type)). split; [split; [split|]|].
        * now eapply type_Rel.
        * reflexivity.
        * apply trans_lift.
        * now eapply relative.
      + exists None. now split; [apply hasdef_ret|].
    - cbn [template_direct_infer_terms template_direct_infer].
      destruct (valid_sort s) eqn:valid.
      + eexists. split; [apply hasdef_ret|]. apply sq.
        exists (tSort s), (tSort (Sort.super s)). split; [split; [split|]|]; try reflexivity.
        * apply type_Sort; [exact wfΓ|now apply (proj1 (valid_sort_spec s))].
        * apply universe.
      + exists None. now split; [apply hasdef_ret|].
    - cbn [template_direct_infer_terms direct_cast_view].
      have impossible : restricted = true -> False by intro r; specialize (free r); discriminate.
      have any : forall t, permitted t by intros t r; destruct (impossible r).
      apply cast_view_correct; [apply (proj1 (ih _ _ (any _) wfΓ))|apply (proj2 (ih _ _ (any _) wfΓ))].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply product_correct; [now inf ih|].
      intros sa A typedA erasedA rel.
      rw -erasedA -(trans_local_assumption na sa A Γ).
      inf ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact tt|]. exists sa. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply lambda_correct; [now inf ih|].
      intros sa A typedA erasedA rel.
      rw -erasedA -(trans_local_assumption na sa A Γ).
      inf ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact tt|]. exists sa. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    - cbn [template_direct_infer_terms direct_cast_view].
      apply let_correct; [now inf ih|now chk ih|].
      intros s b A typedA typedb erasedA erasedb rel.
      rw -erasedA -erasedb -(trans_local_definition na s b A Γ).
      inf ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact typedb|]. exists s. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    - cbn [template_direct_infer_terms direct_cast_view].
      destruct (Ast.isApp raw) eqn:canonical;
        [exists None; split; [apply hasdef_ret|exact I]|].
      destruct args as [|a args]; [exists None; split; [apply hasdef_ret|exact I]|].
      pose proof (app := apps_correct Γ raw a args wfΓ (proj1 (ih raw Γ ltac:(assumption) wfΓ))).
      cbn [template_direct_infer_terms] in app. rw canonical in app.
      apply app; [|reflexivity]. clear app.
      lazymatch goal with h : permits (forallb _ (a :: args)) |- _ =>
        free_list (a :: args) h end. now chk ih.
    - now apply global_correct.
    - now apply global_correct.
    - pose (inputs := map (fun b : Ast.branch Ast.term => (b, test b.(Ast.bbody))) branches).
      assert (same : map fst inputs = branches).
      { unfold inputs. rw map_map. apply map_id. }
      pose proof (cases := case_correct Γ ci type_info raw
        (Ast.map_predicate (fun u => u) view view type_info) (view raw)
        (map (fun y => (view y, test y (trans_local Γ))) type_info.(Ast.pparams))
        (match type_info.(Ast.pinvert) with
         | Some indices => map (fun y => (view y, test y (trans_local Γ))) indices
         | None => [] end)
        (run type_info.(Ast.preturn)) (run raw (trans_local Γ)) inputs wfΓ eq_refl eq_refl).
      rw same in cases. unfold inputs in cases. rw (map_map _ branch_input) in cases.
      apply cases; clear cases same inputs.
      + now rw map_map.
      + cbn [Ast.map_predicate Ast.pinvert]. destruct type_info.(Ast.pinvert) as [indices|];
          intros inversion same_indices; [inversion same_indices; now rw map_map|discriminate].
      + apply All2_app.
        * apply checked_arguments_with_trace.
          lazymatch goal with h : permits (forallb _ (Ast.pparams _)) |- _ =>
            free_list (Ast.pparams type_info) h end. now chk ih.
        * destruct type_info.(Ast.pinvert) as [indices|]; [|constructor].
          apply checked_arguments_with_trace.
          lazymatch goal with h : permits (forallb _ indices) |- _ =>
            free_list indices h end. now chk ih.
      + intros Δ wfΔ. now inf ih.
      + now inf ih.
      + apply All_map. lazymatch goal with h : permits (forallb _ branches) |- _ =>
          free_list branches h end. intros Δ wfΔ. now chk ih.
    - cbn [template_direct_infer_terms]. apply projection_correct. now inf ih.
    - apply (recursive_correct guard_sound Γ false mfix idx free wfΓ).
      + free_list mfix free. traced_callbacks_from_ih ih.
      + intros Ξ wfΞ. free_list mfix free. now chk ih.
    - apply (recursive_correct guard_sound Γ true mfix idx free wfΓ).
      + free_list mfix free. traced_callbacks_from_ih ih.
      + intros Ξ wfΞ. free_list mfix free. now chk ih.
    - cbn [template_direct_infer_terms].
      rename arr into xs; rename raw1 into d; rename raw2 into A.
      have typeC : checked Γ A (test A (trans_local Γ)) by now chk ih.
      have defaultC : checked Γ d (test d (trans_local Γ)) by now chk ih.
      have itemsC : All (fun x => checked Γ x (test x (trans_local Γ))) xs
        by (lazymatch goal with h : permits (forallb _ xs) |- _ => free_list xs h end; now chk ih).
      have valuesC : All2 (fun (item : Ast.term * Ast.term) run =>
        direct_check_with_trace_contract (Σ := Σ) Γ (argument_trace Γ item.1) item.2 run)
        (map (fun r => (r, view r)) xs) (map (fun r => test r (trans_local Γ)) xs)
        by (clear -itemsC; induction itemsC; cbn; constructor; assumption).
      pose proof (ok := direct_array_literal_with_trace_correct translated valid_sort valid_sort_spec
        Γ wfΓ u (view A) (view d) _ _ _ _ _ _ (argument_trace Γ) typeC defaultC valuesC).
      destruct ok as [[B|] [computed sound]]; eexists; split; [exact computed| |exact computed|exact I].
      destruct sound as [[A' [d' [xs' [T [[[typed erased] returned] [[Atrace dtrace] xstrace]]]]]]].
      destruct (inversion_tPrim typed)
        as (name & declaration & local & primitive & declared & invariant & contents).
      set (exact_type := prim_type (primArray; primArrayModel
        {| array_universe := u; array_type := A'; array_default := d'; array_value := xs' |}) name).
      have typed_exact : Σ ⨾ Γ ⊢ array_node u A' d' xs' : exact_type.
      { exact (type_Prim _ _ _ _ _ local primitive declared invariant contents). }
      have type_origin : TemplateAnnotationSearch.principal_type Σ Γ (array_node u A' d' xs') = Some exact_type.
      { cbn [TemplateAnnotationSearch.principal_type array_node]. now rw primitive. }
      have element_erasure : trans A' = view A.
      { exact (f_equal (fun t => match t with Ast.tArray _ _ _ X => X | _ => Ast.tRel 0 end) erased). }
      have exact_returned : trans exact_type = B.
      { unfold exact_type. rw prim_type_equation_4. cbn [trans array_type array_universe].
        rw element_erasure. now eapply direct_array_result; eassumption. }
      apply sq. exists (array_node u A' d' xs'), exact_type.
      rw map_map map_id in xstrace. rw map_map in erased.
      exact (((typed_exact, erased), exact_returned),
        array _ _ _ _ _ _ _ _ _ Atrace dtrace xstrace typed_exact type_origin).
    - cbn [template_direct_infer_terms].
      destruct (TemplateSyntaxEquality.eqb_template_term_spec (direct_cast_view declarations valid_instance raw) raw)
        as [viewx|]; [|exists None; split; [apply hasdef_ret|exact I]].
      set (S := Ast.tInd (sn_string names) []).
      destruct (TemplateSyntaxEquality.eqb_template_term_spec (direct_global_checked_view declarations valid_instance S) S)
        as [viewS|]; [|exists None; split; [apply hasdef_ret|exact I]].
      cbn [andb].
      assert (known : forall ind, (match direct_signature_lookup ind with Some _ => true | None => false end) = true ->
        registered_inductive Σ.1 ind = true).
      { intros ind hk. destruct (direct_signature_lookup ind) as [[sm sb]|] eqn:found; [|discriminate].
        destruct (direct_signature_reflection ind sm sb found) as [md [id [declared _]]].
        unshelve eapply declared_inductive_to_gen in declared; tea.
        destruct declared as [hl hn]. unfold declared_minductive_gen in hl.
        unfold registered_inductive. rw hl hn. reflexivity. }
      have sort_source : inferred Γ S (direct_global_infer declarations universes valid_instance (trans_local Γ) S).
      { now apply global_correct. }
      have operand : checked Γ raw (test raw (trans_local Γ)) by now chk ih.
      pose proof (casted := cast_view_correct Γ raw Cast S _ _ sort_source operand).
      change (view S = S) in viewS. rw viewS in casted.
      unfold inferred, inferred_at, inference_spec in casted.
      change (view (Ast.tCast raw Cast S)) with (view raw) in casted.
      rw viewx in casted.
      pose proof (ok := direct_string_literal_with_trace_correct wfΣ hInj hNorm Γ names payload raw _ _ wfΓ known
        (fun t T => annotation_derivation (ej_infer Γ (Ast.tCast raw Cast S) t T)) casted).
      destruct ok as [[B|] [computed sound]]; eexists; split; [exact computed| |exact computed|exact I].
      destruct sound as [[x [T [[[typed erased] returned] trace]]]].
      apply sq. exists (tStr names payload x), (PCUICEraseAnnotations.string_type names).
      exact (((typed, erased), returned), string _ _ _ _ _ _ trace viewS typed).
  }
  split; [exact result|now apply check_correct].
Qed.

End Fragment.

Theorem terms_correct (guard_sound : guard_spec) raw Γ (wfΓ : wf_local Σ Γ) :
  inferred Γ raw (run raw (trans_local Γ)) /\ checked Γ raw (test raw (trans_local Γ)).
Proof.
  eapply (fragment_correct false); [|discriminate|exact wfΓ].
  intros co Δ src ds _. exact (guard_sound co Δ src ds I).
Qed.

Theorem cast_free_terms_correct (guard_sound : cast_free_guard_spec) raw Γ
    (free : TemplateContract.cast_free raw = true) (wfΓ : wf_local Σ Γ) :
  inferred Γ raw (run raw (trans_local Γ)) /\ checked Γ raw (test raw (trans_local Γ)).
Proof.
  eapply (fragment_correct true); [|now intros _|exact wfΓ].
  intros co Δ src ds ok. exact (guard_sound co Δ src ds (ok eq_refl)).
Qed.

(** A client that already has the successful run gets a witness for that
    result, including the source-indexed derivation inside the squash. *)
Local Lemma from_success Γ src A (correct : inferred Γ src (run src (trans_local Γ)))
    (accepted : run src (trans_local Γ) ↦ Some A) :
  ∥ ∑ t T, ((Σ ⨾ Γ ⊢ t : T) * (trans t = view src) * (trans T = A)) *
      annotation_derivation (ej_infer Γ src t T) ∥.
Proof.
  destruct correct as [result [exec spec]].
  have same := direct_hasdef_unique _ _ _ exec accepted.
  subst result. exact spec.
Qed.

Corollary infer_success (guard_sound : guard_spec) Γ src A (wfΓ : wf_local Σ Γ)
    (accepted : run src (trans_local Γ) ↦ Some A) :
  ∥ ∑ t T, ((Σ ⨾ Γ ⊢ t : T) * (trans t = view src) * (trans T = A)) *
      annotation_derivation (ej_infer Γ src t T) ∥.
Proof. exact (from_success Γ src A (proj1 (terms_correct guard_sound src Γ wfΓ)) accepted). Qed.

Corollary cast_free_infer_success (guard_sound : cast_free_guard_spec) Γ src A
    (free : TemplateContract.cast_free src = true) (wfΓ : wf_local Σ Γ)
    (accepted : run src (trans_local Γ) ↦ Some A) :
  ∥ ∑ t T, ((Σ ⨾ Γ ⊢ t : T) * (trans t = view src) * (trans T = A)) *
      annotation_derivation (ej_infer Γ src t T) ∥.
Proof.
  exact (from_success Γ src A (proj1 (cast_free_terms_correct guard_sound src Γ free wfΓ)) accepted).
Qed.

Corollary translated_infer_success (guard_sound : cast_free_guard_spec) Γ x A
    (wfΓ : wf_local Σ Γ) (accepted : run (trans x) (trans_local Γ) ↦ Some A) :
  ∥ ∑ t T, ((Σ ⨾ Γ ⊢ t : T) * (trans t = view (trans x)) * (trans T = A)) *
      annotation_derivation (ej_infer Γ (trans x) t T) ∥.
Proof.
  exact (cast_free_infer_success guard_sound Γ (trans x) A
    (TemplateLNKernelTyping.TemplateLNKernelTyping.translated_term_cast_free x) wfΓ accepted).
Qed.

End Derivation.
End DirectReconstruction.
