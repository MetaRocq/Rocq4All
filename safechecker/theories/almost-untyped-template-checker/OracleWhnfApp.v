From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses
  PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalForms PCUICComputationalNormalComparison.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionSplitNeutrals TemplateConversionTwoContexts.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionFoundations.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRelevance
  UntypedConversionSoundness UntypedRecordSoundness UntypedNeutralSoundness UntypedCaseSoundness
  UntypedSpineNormal.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes TemplateConversionVerdicts.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICChainCollapse PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICProductChains.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICQuotReductRetyping PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC Require PCUICLiftTower.
Import TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSyntactic.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement.

(** * Soundness of a weak head answer under an oracle: applications

    docs/nat-whnf-rule.md, section 9.3. The head atom of a Template spine is
    replaced by the oracle's answer through the application nodes and the
    lifts of its source ([spine_head]); a lambda at the head of the answer
    contracts with the first argument ([beta_spine]). *)
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfAtoms.
From MetaRocq.PCUIC.Conversion Require PCUICErasureNormalDeterminism.

Ltac trans_shape e :=
 cbn in e; try discriminate e;
 try (match type of e with context [trans ?f] => destruct (trans f) end; discriminate e);
 try (match type of e with context [map trans ?args] => destruct args end; discriminate e);
 try (match goal with prim : prim_val |- _ => destruct prim as [? []]; discriminate e end).

Section App.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).

(** A source at which the oracle's answers are sound. *)
(** ** Template spines *)

Lemma atom_mkApps H L : Ast.isApp H = false -> L <> [] -> Ast.mkApps H L = Ast.tApp H L.
Proof. intros atom nonempty. destruct L; [contradiction|]. destruct H; try reflexivity. discriminate atom. Qed.

Lemma trans_not_empty_app t h : trans t <> Ast.tApp h [].
Proof.
 induction t; cbn; try discriminate; try assumption.
 all: try (destruct args; cbn; discriminate).
 all: try (destruct prim as [? []]; cbn; discriminate).
 match goal with |- context [match trans ?f with _ => _ end] => destruct (trans f) end; cbn; try discriminate.
 intro e. injection e as _ e. destruct args; discriminate e.
Qed.

Lemma mkApps_last_inv g x f l : (forall h, g <> Ast.tApp h []) -> Ast.isApp f = false ->
 Ast.mkApps g [x] = Ast.mkApps f l -> exists l', l = l' ++ [x] /\ g = Ast.mkApps f l'.
Proof.
 intros wf atom. destruct l as [|y l _] using rev_ind.
 - cbn. intro e. subst f. destruct g; discriminate atom.
 - rewrite <- AstUtils.mkApps_app. destruct l as [|z l0].
   + change (Ast.mkApps f []) with f. rewrite (atom_mkApps f [y] atom ltac:(discriminate)).
     destruct g; cbn; intro e; try (injection e as <- <-; exists []; split; reflexivity).
     injection e as -> e. destruct args as [|? [|? ?]]; try discriminate e. exfalso. exact (wf _ eq_refl).
   + rewrite (atom_mkApps f (z :: l0) atom ltac:(discriminate)). cbn [Ast.mkApps].
     destruct g; cbn; intro e; try (injection e as _ _ e; destruct l0; discriminate e).
     injection e as -> e. apply (app_inj_tail args (z :: l0)) in e. destruct e as [-> ->].
     exists (z :: l0). split; [reflexivity|symmetry; apply atom_mkApps; [exact atom|discriminate]].
Qed.

(** ** Composition and application congruence *)

Lemma reaches_trans Γ t w1 w : typed_relevant (Σ := Σ) Γ t -> reaches (Σ := Σ) Γ t w1 ->
 (forall t0, typed_relevant (Σ := Σ) Γ t0 -> trans t0 = w1 -> reaches (Σ := Σ) Γ t0 w) -> reaches (Σ := Σ) Γ t w.
Proof.
 intros (A & s & typed & sorted & relevant) first next B typedB.
 destruct (first A typed) as [[t0 [e conversion]]].
 destruct (conv_typing wfΣ _ _ _ _ conversion) as [_ right].
 refine (reaches_conv wfΣ _ _ _ _ _ conversion (next t0 _ e) B typedB).
 exists A, s. repeat split; assumption.
Qed.

Lemma reaches_app Γ na sA sB A B f a w : reaches (Σ := Σ) Γ f w ->
 reaches (Σ := Σ) Γ (tApp na sA sB A B f a) (Ast.mkApps w [trans a]).
Proof.
 intros reached T typed.
 destruct (PCUICAlphaAdmissible.inversion_tApp typed) as [hj [hB [hf ha]]].
 destruct (reached _ hf) as [[f0 [e conversion]]]. constructor.
 exists (tApp na sA sB A B f0 a). split; [cbn [trans]; rewrite e; reflexivity|].
 exact (ComputationalSoundness.app_head_comparison_sound wfΣ typed conversion).
Qed.

Lemma typed_relevant_app_fun Γ na sA sB A B f a : typed_relevant (Σ := Σ) Γ (tApp na sA sB A B f a) ->
 typed_relevant (Σ := Σ) Γ f.
Proof.
 intros (T & s & typed & sorted & relevant).
 destruct (PCUICAlphaAdmissible.inversion_tApp typed) as [hj [hB [hf ha]]].
 assert (rel : is_relevant typing Σ Γ T).
 { exists s. split; [exact sorted|constructor]. destruct s; try reflexivity; discriminate relevant. }
 destruct (PCUICErasureNormalDeterminism.app_function_relevant wfΣ hNorm hInj typed rel) as [sP [hP [rP]]].
 exists (tProd na sA sB A B), sP. repeat split; [exact hf|exact hP|].
 destruct sP; try reflexivity; discriminate rP.
Qed.

(** ** The head of a spine replaced by its answer *)

Definition head_answer Γ (f f' : Ast.term) : Prop :=
 (forall t, typed_relevant (Σ := Σ) Γ t -> trans t = f -> reaches (Σ := Σ) Γ t f') /\
 match f with Ast.tInd _ _ | Ast.tConstruct _ _ _ => f' = f | _ => True end.

Lemma spine_head Γ f f' : Ast.isApp f = false -> head_answer Γ f f' ->
 forall t l, typed_relevant (Σ := Σ) Γ t -> trans t = Ast.mkApps f l -> reaches (Σ := Σ) Γ t (Ast.mkApps f' l).
Proof.
 intros atom [answer stable].
 induction t; intros spine relevant e;
 lazymatch type of relevant with
 | typed_relevant _ (tUp _ _ _) =>
   pose proof (typed := relevant.π2.π2.1);
   eapply reaches_up; try eassumption;
   apply IHt; [eapply typed_relevant_up; eassumption|exact e]
 | typed_relevant _ (tUpA _ _ _) =>
   pose proof (typed := relevant.π2.π2.1);
   eapply reaches_upA; try eassumption;
   match goal with IH : forall l, typed_relevant _ ?g -> _ |- reaches _ ?g _ =>
     apply IH; [eapply typed_relevant_upA; eassumption|exact e] end
 | typed_relevant _ (tApp _ _ _ _ _ _ _) =>
   cbn [trans] in e;
   destruct (mkApps_last_inv _ _ _ _ (trans_not_empty_app _) atom e) as [l' [-> e']];
   rewrite <- AstUtils.mkApps_app;
   eapply reaches_app; try eassumption;
   match goal with IH : forall l, typed_relevant _ ?g -> _ |- reaches _ ?g _ =>
     apply IH; [eapply typed_relevant_app_fun; eassumption|exact e'] end
 | _ =>
   destruct spine as [|x0 spine]; [exact (answer _ relevant e)|];
   rewrite (atom_mkApps f (x0 :: spine) atom ltac:(discriminate)) in e; trans_shape e
 end.
 all: destruct args as [|a0 args]; [discriminate e|]; cbn in e; injection e as ef e1 e2; subst f x0 spine; cbn in stable; subst f'.
 all: intros T typed; constructor; eexists; split; [|apply conv_Refl; exact typed]; reflexivity.
Qed.

End App.
