(* Distributed under the terms of the MIT license. *)
(** * WP-E1: the direct Template driver on the lazy engine

    [safechecker/theories/TemplateConversionEngine.v] defines the direct
    conversion block with the weak-head reducer replaced by an engine
    [reduce] (a Section variable); [TemplateConversionEngineVerdict.v]
    proves its verdict theorems from one fact per operation and level.
    The facts about the block's own steps are [TemplateConversionLevel*.v];
    the two facts about the engine wrapper ([engine_heads_step],
    [engine_strong_step]) are proved here, from the engine's specification
    alone ([EngineSpec.LAZY_ENGINE], clause L1 [reduce_origin]):
    - the engine's answer is the erasure of a convertible [whnf_s] term;
    - [whnf_s] is [whnf] except for a driver head at the bottom of the
      neutral spine ([ws_case_irrel], [ws_proj_cofix]); the wrapper's
      [engine_focus] finds exactly that head (Part 1, by induction on
      [whne_s]): when it finds none, or the head does not step, the term is
      [whnf] ([engine_focus_stuck_whne]); when the head steps, plugging the
      reduct back is a [cumulSpec0] step of the whole term
      ([engine_focus_step_sound]).
    [EngineDriver] is a functor over [LAZY_ENGINE].  Its instance on the
    M2 engine ([EngineDriverM] over [LazyEngineImpl.LazyEngineM]) was
    deleted in W3a-0 (off the final-theorem path); its section-level
    lemmas (e.g. [isFixApp_mkApps_fix]) are used by [ValueDriverCompleteA2]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations TemplateConversionVerdicts TemplateFixpointCompleteness
  PCUICSafeConversionComplete.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateConversionVerdictsFuel TemplateConversionLevelSpec
  TemplateConversionEngine TemplateConversionEngineHeads TemplateConversionEngineVerdict.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionVerdicts.TemplateConversionWhnfSimulation
  TemplateConversionVerdictsFuel.TemplateConversionWhnfSimulation
  TemplateConversionVerdicts.TemplateConversionWhnfApplication
  TemplateConversionVerdictsFuel.TemplateConversionWhnfApplication
  TemplateConversionVerdicts.TemplateConversionProjectionRelevance
  TemplateConversionVerdictsFuel.TemplateConversionProjectionRelevance
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateFixpointCompleteness TemplateConversionLevelSpec TemplateConversionEngine
  TemplateConversionEngineHeads TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison PCUICSafeConversionComplete
  TemplateConversionEngineVerdict.
From MetaRocq.Lazy Require EngineSpec.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.

(** ** Part 1: the spine of a [whne_s] term and [engine_focus] *)

(** The Template shape of the erasure of a neutral that is not a fixpoint
    application: an application spine with a head that is neither an
    application nor a fixpoint, or no application at all. *)
Definition template_spine_shape (t : Ast.term) : Prop :=
 match t with
 | Ast.tApp g xs => Ast.isApp g = false /\ (match g with Ast.tFix _ _ => False | _ => True end) /\ xs <> []
 | Ast.tFix _ _ => False
 | _ => True
 end.

Lemma isFixApp_mkApps_fix mfix idx args : PCUICNormalSyntax.isFixApp (mkApps (tFix mfix idx) args) = true.
Proof. unfold PCUICNormalSyntax.isFixApp. now rw head_mkApps. Qed.

Lemma isFixApp_app na sA sB A B f a : PCUICNormalSyntax.isFixApp (tApp na sA sB A B f a) = PCUICNormalSyntax.isFixApp f.
Proof.
 unfold PCUICNormalSyntax.isFixApp. change (tApp na sA sB A B f a) with (mkApps f [mk_app_annot na sA sB A B a]).
 now rw head_mkApps.
Qed.

Lemma trans_snoc_shape f a : template_spine_shape f ->
 template_spine_shape (Ast.mkApps f [a]).
Proof.
 destruct f; cbn; try solve [intros; repeat split; discriminate].
 - intros [notapp [notfix nonempty]]. repeat split; try assumption.
   destruct args; discriminate.
 - intros [].
Qed.

Lemma whne_s_spine_shape {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {Γ f} :
 EngineSpec.whne_s Σ Γ f -> PCUICNormalSyntax.isFixApp f = false -> template_spine_shape (trans f).
Proof.
 induction 1; intro ordinary; cbn [trans]; try exact I.
 all: try (rw isFixApp_mkApps_fix in ordinary; discriminate ordinary).
 all: try (unfold PCUICNormalSyntax.isFixApp in ordinary; cbn in ordinary; discriminate ordinary).
 all: try (match goal with |- context [trans ?c] => destruct (trans c); exact I end).
 rw isFixApp_app in ordinary. exact (trans_snoc_shape _ _ (IHX ordinary)).
Qed.

Section Focus.
Context (declarations : Ast.Env.global_declarations).

Lemma engine_focus_app g ys : (match g with Ast.tFix _ _ => False | _ => True end) ->
 engine_focus declarations (Ast.tApp g ys) =
 option_map (fun '(h, K) => (h, ef_app ys :: K)) (engine_focus declarations g).
Proof. destruct g; try contradiction; reflexivity. Qed.

Lemma engine_focus_snoc f a : template_spine_shape f ->
 (engine_focus declarations (Ast.mkApps f [a]) = None -> engine_focus declarations f = None) *
 (forall h K, engine_focus declarations (Ast.mkApps f [a]) = Some (h, K) ->
   ∑ K', (engine_focus declarations f = Some (h, K')) *
     (forall x, engine_plug K x = Ast.mkApps (engine_plug K' x) [a])).
Proof.
 intro shape.
 destruct (Ast.isApp f) eqn:isapp.
 - destruct f; try discriminate isapp. rename f into g, args into xs.
   destruct shape as [notapp [notfix nonempty]].
   change (Ast.mkApps (Ast.tApp g xs) [a]) with (Ast.tApp g (xs ++ [a])).
   rw !(engine_focus_app g _ notfix).
   split.
   + destruct (engine_focus declarations g) as [[h K]|]; [discriminate|reflexivity].
   + intros h K some. destruct (engine_focus declarations g) as [[h' K0]|]; [|discriminate some].
     cbn in some. injection some as <- <-. exists (ef_app xs :: K0). split; [reflexivity|].
     intro x. cbn [engine_plug engine_fill]. now rw AstUtils.mkApps_app.
 - assert (notfix : match f with Ast.tFix _ _ => False | _ => True end).
   { destruct f; try exact I; contradiction. }
   assert (single : Ast.mkApps f [a] = Ast.tApp f [a]).
   { destruct f; try discriminate isapp; reflexivity. }
   rw single (engine_focus_app f _ notfix).
   split.
   + destruct (engine_focus declarations f) as [[h K]|]; [discriminate|reflexivity].
   + intros h K some. destruct (engine_focus declarations f) as [[h' K0]|]; [|discriminate some].
     cbn in some. injection some as <- <-. exists K0. split; [reflexivity|].
     intro x. reflexivity.
Qed.
(** WP-Q Q4: the wrapper's quotient decline ([engine_quot_bottom]) along a spine. *)
Lemma engine_quot_snoc f a : template_spine_shape f ->
 engine_quot_bottom declarations (Ast.mkApps f [a]) = false -> engine_quot_bottom declarations f = false.
Proof.
 intro shape.
 destruct (Ast.isApp f) eqn:isapp.
 - destruct f; try discriminate isapp. rename f into g, args into xs.
   destruct shape as [notapp [notfix nonempty]].
   change (Ast.mkApps (Ast.tApp g xs) [a]) with (Ast.tApp g (xs ++ [a])).
   destruct g; try contradiction; cbn [engine_quot_bottom]; try (intro h; exact h).
   match goal with |- context [template_lookup declarations ?c] =>
     destruct (template_lookup declarations c) as [[cb|]|] end; try (intro; reflexivity).
   destruct (Ast.Env.cst_quot cb) as [[]|]; try (intro; reflexivity);
     rw length_app; cbn [length]; intro h; apply Nat.ltb_ge in h; apply Nat.ltb_ge; lia.
 - assert (single : Ast.mkApps f [a] = Ast.tApp f [a]) by (destruct f; try discriminate isapp; reflexivity).
   rw single. destruct f; try contradiction; cbn [engine_quot_bottom]; try (intro h; exact h); reflexivity.
Qed.
End Focus.

Lemma trans_fix_app mfix idx args : args <> [] ->
 trans (mkApps (tFix mfix idx) args) =
 Ast.tApp (Ast.tFix (map template_erased_definition mfix) idx) (map (fun a => trans a.(aa_arg)) args).
Proof. intro nonempty. rw trans_mkApps. destruct args; [contradiction|reflexivity]. Qed.

Lemma engine_focus_fix declarations mfix idx args narg fn :
 unfold_fix mfix idx = Some (narg, fn) -> args <> [] ->
 engine_focus declarations (trans (mkApps (tFix mfix idx) args)) =
 match template_fix_relevance (map template_erased_definition mfix) idx with
 | Some Relevant =>
   match nth_error args narg with
   | Some a => option_map (fun '(h, K) => (h, ef_fix (Ast.tFix (map template_erased_definition mfix) idx)
       (firstn narg (map (fun a => trans a.(aa_arg)) args))
       (skipn (S narg) (map (fun a => trans a.(aa_arg)) args)) :: K))
       (engine_focus declarations (trans a.(aa_arg)))
   | None => None
   end
 | _ => None
 end.
Proof.
 intros unfolded nonempty. rw (trans_fix_app _ _ _ nonempty).
 cbn [engine_focus]. rw trans_unfold_fix unfolded. cbn [option_map fst].
 destruct (template_fix_relevance _ idx) as [[|]|]; try reflexivity.
 rw !nth_error_map. destruct (nth_error args narg) as [a|]; [|reflexivity].
 cbn. destruct (engine_focus declarations (trans a.(aa_arg))) as [[h K]|]; reflexivity.
Qed.

Lemma engine_quot_fix declarations mfix idx args narg fn :
 unfold_fix mfix idx = Some (narg, fn) -> args <> [] ->
 engine_quot_bottom declarations (trans (mkApps (tFix mfix idx) args)) =
 match template_fix_relevance (map template_erased_definition mfix) idx with
 | Some Relevant =>
   match nth_error args narg with
   | Some a => engine_quot_bottom declarations (trans a.(aa_arg))
   | None => false
   end
 | _ => false
 end.
Proof.
 intros unfolded nonempty. rw (trans_fix_app _ _ _ nonempty).
 cbn [engine_quot_bottom]. rw trans_unfold_fix unfolded. cbn [option_map fst].
 destruct (template_fix_relevance _ idx) as [[|]|]; try reflexivity.
 rw !nth_error_map. destruct (nth_error args narg); reflexivity.
Qed.

Lemma split_at_nth {X} (l : list X) n x : nth_error l n = Some x -> l = firstn n l ++ x :: skipn (S n) l.
Proof.
 induction l as [|y l ih] in n |- *; destruct n; cbn; intro found; try discriminate.
 - injection found as ->. reflexivity.
 - f_equal. exact (ih _ found).
Qed.

Lemma firstn_length_nth {X} (l : list X) n x : nth_error l n = Some x -> #|firstn n l| = n.
Proof.
 intro found. rw length_firstn. apply nth_error_Some_length in found. lia.
Qed.

(** A [whnf_s] term is neutral, or it is [whnf] and its erasure has no driver head. *)
Lemma whnf_s_split {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} declarations {Γ u} :
 EngineSpec.whnf_s Σ Γ u ->
 EngineSpec.whne_s Σ Γ u + (∥ D.whnf Σ Γ u ∥ * (engine_focus declarations (trans u) = None)).
Proof.
 destruct 1 as [t ne| | | | | | |].
 - now left.
 - right. split; [sq; apply D.dn_whnf_sort|reflexivity].
 - right. split; [sq; apply D.dn_whnf_prod|reflexivity].
 - right. split; [sq; apply D.dn_whnf_lambda|reflexivity].
 - right. split; [sq; apply D.dn_whnf_ind|]. cbn [trans]. destruct args; reflexivity.
 - right. split; [sq; apply D.dn_whnf_construct|]. cbn [trans]. destruct args; reflexivity.
 - right. split; [sq; apply D.dn_whnf_cofix|reflexivity].
 - right. split; [sq; apply D.dn_whnf_cofix_app|]. rw trans_mkApps. destruct args; reflexivity.
Qed.

Section Spine.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Hypothesis at_sort : forall Γ s A B,
 template_compare_types compare Γ A B = compare Γ (Ast.tSort s) (Sort.super s) A B.
Hypothesis comparisons : level_terms Σ compare.

(** A driver head that steps, plugged back: a [cumulSpec0] step of the whole term. *)
Theorem engine_focus_step_sound {Γ u} (neutral : EngineSpec.whne_s Σ Γ u) :
 forall T h K h', typing Σ Γ u T ->
 engine_focus declarations (trans u) = Some (h, K) ->
 engine_driver_step declarations compare (trans_local Γ) h = Some (Some h') ->
 ∥ ∑ u', (trans u' = engine_plug K h') * cumulSpec0 typing Σ Γ Conv u u' T ∥.
Proof.
 induction neutral; intros T h K h' typed focus step.
 - discriminate focus.
 - discriminate focus.
 - (* application *)
   change (engine_focus declarations (Ast.mkApps (trans f) [trans a]) = Some (h, K)) in focus.
   destruct (snd (engine_focus_snoc declarations (trans f) (trans a) (whne_s_spine_shape neutral e)) _ _ focus)
     as [K' [focus_f plug]].
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   destruct (IHneutral _ _ _ _ function focus_f step) as [[f' [erased converted]]].
   sq. exists (tApp na sA sB A B f' a). split.
   + change (Ast.mkApps (trans f') [trans a] = engine_plug K h'). now rw erased plug.
   + exact (ComputationalSoundness.app_head_comparison_sound wfΣ typed converted).
 - (* relevant case *)
   destruct (StagedAgree.agree_case_inductive wfΣ translated typed d) as [rawmd [rawid [[block body] lookup]]].
   change (engine_focus declarations (Ast.tCase ci (template_erased_predicate p) (trans c)
     (map template_erased_branch brs)) = Some (h, K)) in focus.
   cbn [engine_focus] in focus. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e in focus.
   destruct (engine_focus declarations (trans c)) as [[h0 K0]|] eqn:focus_c; [|discriminate focus].
   cbn in focus. injection focus as <- <-.
   destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
   destruct (IHneutral _ _ _ _ scrutinee eq_refl step) as [[c' [erased converted]]].
   sq. exists (tCase ci p c' brs). split.
   + change (Ast.tCase ci (template_erased_predicate p) (trans c') (map template_erased_branch brs) =
       engine_plug (ef_case ci (template_erased_predicate p) (map template_erased_branch brs) :: K0) h').
     cbn [engine_plug engine_fill]. now rw erased.
   + exact (ComputationalSoundness.case_scrutinee_comparison_sound wfΣ typed
       (fun A atA => conv_retarget (wfΣ := wfΣ) converted atA)).
 - (* irrelevant case: the driver head *)
   destruct (StagedAgree.agree_case_inductive wfΣ translated typed d) as [rawmd [rawid [[block body] lookup]]].
   pose proof (focus' := focus).
   change (engine_focus declarations (Ast.tCase ci (template_erased_predicate p) (trans c)
     (map template_erased_branch brs)) = Some (h, K)) in focus'.
   cbn [engine_focus] in focus'. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e in focus'.
   injection focus' as <- <-.
   exact (engine_irrelevant_case_step_sound wfΣ translated compare at_sort comparisons typed d e step).
 - (* projection *)
   change (engine_focus declarations (Ast.tProj p (trans c)) = Some (h, K)) in focus.
   cbn [engine_focus] in focus.
   destruct (AstUtils.decompose_app (trans c)) as [hd args] eqn:decomposed.
   destruct hd; try solve [injection focus as <- <-;
     exact (engine_cofix_projection_step_sound wfΣ compare typed step)].
   all: destruct (engine_focus declarations (trans c)) as [[h0 K0]|] eqn:focus_c; [|discriminate focus].
   all: cbn in focus; injection focus as <- <-.
   all: destruct (inversion_tProj typed) as [md0 [id0 [cd0 [pd0 [declared [cu [scrutinee rest]]]]]]].
   all: destruct (IHneutral _ _ _ _ scrutinee eq_refl step) as [[c' [erased converted]]].
   all: sq; exists (tProj p u pars s c'); split;
     [change (Ast.tProj p (trans c') = engine_plug (ef_proj p :: K0) h'); cbn [engine_plug engine_fill]; now rw erased
     |exact (ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ typed
       (fun A atA => conv_retarget (wfΣ := wfΣ) converted atA))].
 - (* projection of a cofixpoint: the driver head *)
   change (engine_focus declarations (Ast.tProj p (trans (mkApps (tCoFix mfix idx) args))) = Some (h, K)) in focus.
   cbn [engine_focus] in focus. rw trans_mkApps AstUtils.decompose_app_mkApps // in focus.
   injection focus as <- <-.
   assert (step' : engine_driver_step declarations compare (trans_local Γ)
     (trans (tProj p u pars s (mkApps (tCoFix mfix idx) args))) = Some (Some h')).
   { cbn [trans]. rw trans_mkApps. exact step. }
   exact (engine_cofix_projection_step_sound wfΣ compare typed step').
 - discriminate focus.
 - (* fixpoint, short *)
   destruct args as [|x xs]; [cbn in focus; discriminate focus|].
   rw (engine_focus_fix _ _ _ (x :: xs) _ _ e ltac:(discriminate)) in focus.
   rw nth_error_map in e0. destruct (nth_error (x :: xs) narg); [discriminate e0|].
   destruct (template_fix_relevance _ idx) as [[|]|]; discriminate focus.
 - (* fixpoint, stuck on a neutral recursive argument *)
   destruct args as [|x xs]; [cbn in focus; discriminate focus|].
   rw (engine_focus_fix _ _ _ (x :: xs) _ _ e ltac:(discriminate)) in focus.
   rw nth_error_map in e0.
   destruct (nth_error (x :: xs) narg) as [y|] eqn:selected; [|discriminate e0].
   cbn in e0. injection e0 as same. subst a.
   destruct (template_fix_relevance _ idx) as [[|]|]; try discriminate focus.
   destruct (engine_focus declarations (trans y.(aa_arg))) as [[h0 K0]|] eqn:focus_a; [|discriminate focus].
   cbn in focus. injection focus as <- <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument domain].
   destruct (IHneutral _ _ _ _ argument focus_a step) as [[a' [erased converted]]].
   set (args := x :: xs) in *.
   pose proof (split := split_at_nth _ _ _ selected).
   pose proof (prefix := firstn_length_nth _ _ _ selected).
   rw split in typed.
   pose proof (cv := ComputationalSoundness.mkApps_argument_comparison_sound wfΣ typed
     (fun A atA => conv_retarget (wfΣ := wfΣ) converted atA)).
   rw -split in cv.
   sq. eexists. split; [|exact cv].
   rw trans_fix_app. 1: now destruct (firstn narg args).
   cbn [engine_plug engine_fill]. rw map_app. cbn [map]. f_equal. f_equal.
   + rw -firstn_map. reflexivity.
   + f_equal; [exact erased|]. rw -map_skipn. reflexivity.
 - (* fixpoint, irrelevant recursive argument: no driver head *)
   destruct args as [|x xs]; [cbn in focus; discriminate focus|].
   rw (engine_focus_fix _ _ _ (x :: xs) _ _ e ltac:(discriminate)) in focus.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed e0) as [argument domain].
   rw (template_fix_relevance_typed wfΣ hInj typed e e0 argument domain) in focus.
   match goal with irrelevant : relevance_of_family _ = Irrelevant |- _ => rw irrelevant in focus end.
   discriminate focus.
Qed.
End Spine.

Lemma relevant_sort_nonproof (s : sort) : relevance_of_sort s = Relevant -> Sort.is_sprop s = false.
Proof. destruct s; cbn; intro h; try reflexivity; discriminate h. Qed.

Lemma engine_cofix_step_not_stuck declarations compare Γ p c :
 engine_driver_step declarations compare Γ (Ast.tProj p c) <> Some None.
Proof.
 unfold engine_driver_step. destruct (AstUtils.decompose_app c) as [hd args].
 destruct hd; try discriminate.
 destruct (template_unfold true mfix idx) as [[]|]; discriminate.
Qed.

Section Stuck.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Hypothesis at_sort : forall Γ s A B,
 template_compare_types compare Γ A B = compare Γ (Ast.tSort s) (Sort.super s) A B.
Hypothesis complete : level_complete Σ compare.

Definition engine_stuck Γ (t : Ast.term) : Prop :=
 engine_focus declarations t = None \/
 exists h K, engine_focus declarations t = Some (h, K) /\
   engine_driver_step declarations compare (trans_local Γ) h = Some None.

(** An eliminator spine waiting for its matched node, applied to it: the
    wrapper's quotient decline sees it. *)
Lemma quot_headb_bottom {na sA sB A B f a} :
 PCUICNormalSyntax.quot_eliminator_headb Σ f = true ->
 engine_quot_bottom declarations (trans (tApp na sA sB A B f a)) = true.
Proof.
 unfold PCUICNormalSyntax.quot_eliminator_headb.
 destruct (decompose_app f) as [h args] eqn:dec.
 pose proof (decompose_app_inv dec) as ->.
 destruct h; cbn [PCUICNormalSyntax.quot_kind_of]; try discriminate.
 match goal with |- context [tConst ?c ?v] => rename c into kn; rename v into ui end.
 unfold lookup_constant, lookup_constant_gen.
 destruct (lookup_env Σ kn) as [[d|]|] eqn:le; try discriminate.
 assert (dc : declared_constant Σ kn d) by (apply declared_constant_from_gen; exact le).
 intro k.
 change (tApp na sA sB A B (mkApps (tConst kn ui) args) a)
   with (mkApps (mkApps (tConst kn ui) args) [mk_app_annot na sA sB A B a]).
 rw -mkApps_app trans_mkApps.
 destruct (map (fun x => trans x.(aa_arg)) (args ++ [mk_app_annot na sA sB A B a])) as [|y ys] eqn:em.
 { apply (f_equal (@List.length _)) in em. rw length_map length_app in em. cbn in em. lia. }
 cbn [trans Ast.mkApps engine_quot_bottom].
 rw (StagedAgree.agree_declared_constant wfΣ translated kn d dc). cbn [trans_constant_body Ast.Env.cst_quot].
 apply (f_equal (@List.length _)) in em. rw length_map length_app in em. cbn [length] in em.
 destruct (cst_quot d) as [[]|]; try discriminate k; apply Nat.eqb_eq in k; apply Nat.ltb_lt; cbn [length] in *; lia.
Qed.

(** No driver head, or one that does not step, and no quotient eliminator
    spine at the bottom (the wrapper declines there): the term is neutral. *)
Theorem engine_focus_stuck_whne {Γ u} (neutral : EngineSpec.whne_s Σ Γ u) :
 forall T s, typing Σ Γ u T -> typing Σ Γ T (tSort s) -> Sort.is_sprop s = false ->
 engine_stuck Γ (trans u) -> engine_quot_bottom declarations (trans u) = false -> ∥ D.whne Σ Γ u ∥.
Proof.
 induction neutral; intros T s0 typed sorted nonproof stuck qfree.
 - sq. now apply D.dn_whne_rel.
 - sq. eapply D.dn_whne_const; eassumption.
 - (* application *)
   destruct (engine_focus_snoc declarations (trans f) (trans a) (whne_s_spine_shape neutral e)) as [none some].
   assert (stuck_f : engine_stuck Γ (trans f)).
   { destruct stuck as [none_u|[h [K [focus step]]]].
     - left. exact (none none_u).
     - right. destruct (some _ _ focus) as [K' [focus_f _]]. exists h, K'. now split. }
   pose proof (qfree_f := engine_quot_snoc declarations (trans f) (trans a) (whne_s_spine_shape neutral e) qfree).
   destruct (PCUICNormalSyntax.quot_eliminator_headb Σ f) eqn:qe.
   { exfalso. rw (quot_headb_bottom qe) in qfree. discriminate qfree. }
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   destruct (template_relevant_application_head wfΣ hNorm hInj typed sorted nonproof) as [sf [product relevant]].
   destruct (IHneutral _ _ function product relevant stuck_f qfree_f) as [whne_f].
   sq. apply D.dn_whne_app; [assumption|assumption|exact qe].
 - (* relevant case *)
   destruct (StagedAgree.agree_case_inductive wfΣ translated typed d) as [rawmd [rawid [[block body] lookup]]].
   assert (stuck_c : engine_stuck Γ (trans c)).
   { unfold engine_stuck in stuck.
     change (engine_focus declarations (Ast.tCase ci (template_erased_predicate p) (trans c)
       (map template_erased_branch brs))) with (engine_focus declarations (trans (tCase ci p c brs))) in stuck.
     cbn [trans engine_focus] in stuck.
     rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e in stuck.
     destruct (engine_focus declarations (trans c)) as [[h0 K0]|] eqn:focus_c.
     - right. destruct stuck as [none|[h [K [focus step]]]]; [discriminate none|].
       cbn in focus. injection focus as <- <-. exists h0, K0. now split.
     - now left. }
   destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
   destruct (declared_inductive_inj
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [-> ->].
   assert (sortedI : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
     (tSort idecl.(ind_sort)@[p.(puinst)])).
   { eapply type_Ind; [exact (typing_wf_local scrutinee)|exact d| |]; destruct side; assumption. }
   assert (relevantI : Sort.is_sprop idecl.(ind_sort)@[p.(puinst)] = false).
   { pose proof (compat := ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) d).2).
     rw e in compat. destruct idecl.(ind_sort); cbn in compat |- *; try contradiction; try discriminate; reflexivity. }
   assert (qfree_c : engine_quot_bottom declarations (trans c) = false).
   { change (engine_quot_bottom declarations (Ast.tCase ci (template_erased_predicate p) (trans c)
       (map template_erased_branch brs)) = false) in qfree.
     cbn [engine_quot_bottom] in qfree. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e in qfree.
     exact qfree. }
   destruct (IHneutral _ _ scrutinee sortedI relevantI stuck_c qfree_c) as [whne_c].
   sq. eapply D.dn_whne_case; eassumption.
 - (* irrelevant case *)
   destruct (StagedAgree.agree_case_inductive wfΣ translated typed d) as [rawmd [rawid [[block body] lookup]]].
   destruct stuck as [none|[h [K [focus step]]]].
   + change (engine_focus declarations (Ast.tCase ci (template_erased_predicate p) (trans c)
       (map template_erased_branch brs)) = None) in none.
     cbn [engine_focus] in none. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e in none.
     discriminate none.
   + pose proof (focus' := focus).
     change (engine_focus declarations (Ast.tCase ci (template_erased_predicate p) (trans c)
       (map template_erased_branch brs)) = Some (h, K)) in focus'.
     cbn [engine_focus] in focus'. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e in focus'.
     injection focus' as <- <-.
     exact (engine_irrelevant_case_stuck_whne wfΣ hInj hNorm hComparison translated compare at_sort complete
       typed sorted nonproof d e step).
 - (* projection *)
   destruct (AstUtils.decompose_app (trans c)) as [hd args] eqn:decomposed.
   assert (stuck_c : engine_stuck Γ (trans c)).
   { unfold engine_stuck in stuck.
     change (engine_focus declarations (Ast.tProj p (trans c))) with (engine_focus declarations (trans (tProj p u pars s c))) in stuck.
     cbn [trans engine_focus] in stuck. rw decomposed in stuck.
     destruct hd.
     all: try (destruct stuck as [none|[h [K [focus step]]]]; [discriminate none|];
       injection focus as <- <-; exfalso; exact (engine_cofix_step_not_stuck _ _ _ _ _ step)).
     all: destruct (engine_focus declarations (trans c)) as [[h0 K0]|] eqn:focus_c; [|now left].
     all: right; destruct stuck as [none|[h [K [focus step]]]]; [discriminate none|].
     all: cbn in focus; injection focus as <- <-; exists h0, K0; now split. }
   destruct (inversion_tProj typed) as [md0 [id0 [cd0 [pd0 [declared [cu [scrutinee rest]]]]]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) scrutinee) as [old_sort sortedI].
   pose proof (canonicalI := template_source_head_typing wfΣ sortedI
     (head_Ind Σ Γ p.(proj_ind) u pars md0 id0 (proj1 (proj1 declared)))).
   pose proof (relevantI := template_relevant_projection_scrutinee wfΣ hNorm hInj typed sorted nonproof declared).
   destruct (IHneutral _ _ scrutinee canonicalI relevantI stuck_c qfree) as [whne_c].
   sq. now apply D.dn_whne_proj.
 - (* projection of a cofixpoint *)
   exfalso. destruct stuck as [none|[h [K [focus step]]]].
   + change (engine_focus declarations (Ast.tProj p (trans (mkApps (tCoFix mfix idx) args))) = None) in none.
     cbn [engine_focus] in none. rw trans_mkApps AstUtils.decompose_app_mkApps // in none.
   + change (engine_focus declarations (Ast.tProj p (trans (mkApps (tCoFix mfix idx) args))) = Some (h, K)) in focus.
     cbn [engine_focus] in focus. rw trans_mkApps AstUtils.decompose_app_mkApps // in focus.
     injection focus as <- <-. exact (engine_cofix_step_not_stuck _ _ _ _ _ step).
 - sq. now apply D.dn_whne_fix_undef.
 - sq. eapply D.dn_whne_fix_short; eassumption.
 - (* fixpoint stuck on its recursive argument *)
   pose proof (selected_a := e0). rw nth_error_map in selected_a.
   destruct (nth_error args narg) as [y|] eqn:selected; [|discriminate selected_a].
   cbn in selected_a. injection selected_a as same. subst a.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument domain].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj typed e selected argument domain).
   destruct (relevance_of_sort y.(aa_sdom)) eqn:relevant.
   + assert (stuck_a : engine_stuck Γ (trans y.(aa_arg))).
     { destruct args as [|x xs]; [destruct narg; discriminate selected|].
       unfold engine_stuck in stuck. rw (engine_focus_fix _ _ _ (x :: xs) _ _ e ltac:(discriminate)) relevance selected in stuck.
       destruct (engine_focus declarations (trans y.(aa_arg))) as [[h0 K0]|] eqn:focus_a; [|now left].
       right. destruct stuck as [none|[h [K [focus step]]]]; [discriminate none|].
       cbn in focus. injection focus as <- <-. exists h0, K0. now split. }
     assert (qfree_a : engine_quot_bottom declarations (trans y.(aa_arg)) = false).
     { destruct args as [|x xs]; [destruct narg; discriminate selected|].
       rw (engine_quot_fix _ _ _ (x :: xs) _ _ e ltac:(discriminate)) relevance selected in qfree. exact qfree. }
     destruct (IHneutral _ _ argument domain (relevant_sort_nonproof _ relevant) stuck_a qfree_a) as [whne_a].
     sq. eapply D.dn_whne_fix_stuck; eassumption.
   + sq. eapply D.dn_whne_fix_irrel; eassumption.
 - sq. eapply D.dn_whne_fix_irrel; eassumption.
Qed.
End Stuck.

(** ** Part 2: the two level facts of the wrapper, for an engine meeting L1 *)
Module EngineDriver (L : EngineSpec.LAZY_ENGINE).

Section Steps.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation ewhnf := (engine_whnf L.reduce declarations universes).
Local Abbreviation ecompare n := (template_compare_with n (engine_compare_worker L.reduce declarations universes n)).

Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).

Lemma engine_trans_chain {Γ t u v A}
 (first : cumulSpec0 typing Σ Γ Conv t u A) (second : cumulSpec0 typing Σ Γ Conv u v A) :
 cumulSpec0 typing Σ Γ Conv t v A.
Proof.
 eapply cumul_Trans; [|exact first|exact second].
 exact (typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ first).1).
Qed.

Theorem engine_heads_step n :
 level_heads Σ (ewhnf n) -> level_terms Σ (ecompare n) -> level_heads Σ (ewhnf (S n)).
Proof.
 intros heads terms Γ t A raw typed read.
 rw engine_whnf_next in read.
 destruct (engine_whnf_step_inv _ _ _ _ _ _ _ _ read) as [[_ ->]|[t' [reduced [_ cases]]]].
 { now apply template_head_origin_self. }
 destruct (L.reduce_origin env n Γ t A t' typed reduced) as [[u [erased [converted normal]]]].
 destruct cases as [[_ ->]|[[h [K [_ [_ ->]]]]|[h [K [h' [focus [step next]]]]]]].
 1,2: sq; exists u; exact (erased, converted).
 rw -erased in focus.
 destruct (whnf_s_split declarations normal) as [neutral|[_ none]]; [|congruence].
 pose proof (typed_u := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 destruct (engine_focus_step_sound wfΣ hInj translated _
   (engine_compare_types_at_sort L.reduce declarations universes n) terms neutral A h K h' typed_u focus step)
   as [[u' [erased' converted']]].
 pose proof (typed_u' := (cumul_typing wfΣ _ Conv _ _ _ converted').2).
 rw -erased' in next.
 destruct (heads _ _ _ _ typed_u' next) as [[v [erased_v converted_v]]].
 sq. exists v. split; [exact erased_v|].
 exact (engine_trans_chain converted (engine_trans_chain converted' converted_v)).
Qed.

Theorem engine_strong_step n :
 level_terms Σ (ecompare n) -> level_complete Σ (ecompare n) ->
 level_strong_heads Σ (ewhnf n) -> level_strong_heads Σ (ewhnf (S n)).
Proof.
 intros terms complete heads Γ t A s raw typed sorted nonproof read.
 rw engine_whnf_next in read.
 destruct (engine_whnf_step_inv _ _ _ _ _ _ _ _ read) as [[[r shape] ->]|[t' [reduced [qfree cases]]]].
 { pose proof (same := shape). apply template_trans_sort_inv in same. subst t.
   apply (template_whnf_origin_self typed); [apply D.dn_whnf_sort|reflexivity]. }
 destruct (L.reduce_origin env n Γ t A t' typed reduced) as [[u [erased [converted normal]]]].
 pose proof (typed_u := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 destruct cases as [[none ->]|[[h [K [focus [step ->]]]]|[h [K [h' [focus [step next]]]]]]].
 - destruct (whnf_s_split declarations normal) as [neutral|[[whnf_u] _]].
   + rw -erased in none. rw -erased in qfree.
     destruct (engine_focus_stuck_whne wfΣ hInj hNorm hComparison translated _
       (engine_compare_types_at_sort L.reduce declarations universes n) complete neutral
       A s typed_u sorted nonproof (or_introl none) qfree) as [whne_u].
     sq. exists u. exact (erased, (converted, D.dn_whnf_ne _ _ _ whne_u)).
   + sq. exists u. exact (erased, (converted, whnf_u)).
 - rw -erased in focus. rw -erased in qfree.
   destruct (whnf_s_split declarations normal) as [neutral|[_ none]]; [|congruence].
   destruct (engine_focus_stuck_whne wfΣ hInj hNorm hComparison translated _
     (engine_compare_types_at_sort L.reduce declarations universes n) complete neutral
     A s typed_u sorted nonproof (or_intror (ex_intro _ h (ex_intro _ K (conj focus step)))) qfree) as [whne_u].
   sq. exists u. exact (erased, (converted, D.dn_whnf_ne _ _ _ whne_u)).
 - rw -erased in focus.
   destruct (whnf_s_split declarations normal) as [neutral|[_ none]]; [|congruence].
   destruct (engine_focus_step_sound wfΣ hInj translated _
     (engine_compare_types_at_sort L.reduce declarations universes n) terms neutral A h K h' typed_u focus step)
     as [[u' [erased' converted']]].
   pose proof (typed_u' := (cumul_typing wfΣ _ Conv _ _ _ converted').2).
   rw -erased' in next.
   destruct (heads _ _ _ _ _ typed_u' sorted nonproof next) as [[v [erased_v [converted_v whnf_v]]]].
   sq. exists v. split; [exact erased_v|]. split; [|exact whnf_v].
   exact (engine_trans_chain converted (engine_trans_chain converted' converted_v)).
Qed.
End Steps.

(** ** The verdict theorems for the engine-driven driver, with the
    statements of [TemplateConversionCompleteness.template_direct_verdict],
    [template_direct_certified_agreement] and [template_direct_fuel_consistent]. *)
Section Verdicts.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation universes := (template_universes Σ).

Theorem template_direct_verdict_engine fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct_engine L.reduce declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 exact (TemplateConversionEngineVerdict.template_direct_verdict_engine wfΣ hInj hNorm hComparison
   translated L.reduce
   (engine_heads_step wfΣ hInj translated) (engine_strong_step wfΣ hInj hNorm hComparison translated)
   fuel sorted left right computed).
Qed.

Theorem template_direct_certified_agreement_engine fuel {Γ A s t u answer}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : isconv_template_direct_engine L.reduce declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) :
 answer = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq (lazy_heads _)) (sq hNorm) (sq hComparison) left right sorted).
Proof.
 exact (TemplateConversionEngineVerdict.template_direct_certified_agreement_engine wfΣ hInj hNorm hComparison
   translated L.reduce
   (engine_heads_step wfΣ hInj translated) (engine_strong_step wfΣ hInj hNorm hComparison translated)
   fuel left right sorted computed).
Qed.

Corollary template_direct_fuel_consistent_engine fuel other_fuel {Γ A s t u answer other_answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct_engine L.reduce declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer)
 (other_computed : isconv_template_direct_engine L.reduce declarations universes other_fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some other_answer) : answer = other_answer.
Proof.
 exact (TemplateConversionEngineVerdict.template_direct_fuel_consistent_engine wfΣ hInj hNorm hComparison
   translated L.reduce
   (engine_heads_step wfΣ hInj translated) (engine_strong_step wfΣ hInj hNorm hComparison translated)
   fuel other_fuel sorted left right computed other_computed).
Qed.
End Verdicts.
End EngineDriver.
