(* Distributed under the terms of the MIT license. *)
(** * ValueTreeEntriesTypes.v — the type-agreement entry: definedness and verdict (WP-LIM-9 entry)

    [LAZY_URP_NOFUEL.md] §2.15 item 10, §3 WP-LIM-9.  Gate [lazy/gates/WP-urp-lim910.md].

    [ValueTreeEntries.value_types_pw delta oracle] answers, on two typed
    types [A : tSort s], [B : tSort r], only the conversion [A ≡ B : tSort s]
    ([types_verdict_pw]), and is defined there ([value_types_pw_total]):
    - §1 the fuelled verdict of the path [load [A; B; hyps]; vtypes]
      ([NosTypes.types_verdict_nos], for every [VALUE_ENGINE]): the
      acceptance half is the block's [vtypes] soundness (the [types]
      component of [ValueDriverVerdict.vsound_all], heterogeneous: the two
      sides at their own types), the rejection half its completeness
      ([vc_types] of [ValueDriverCompleteB.vcomplete_all], [lc_types]);
    - §2 the transfer from the fuel-free entry to that path at a large
      fuel, as [ValueTreeLazy.template_direct_verdict_pw_lazy] /
      [ValueTreeEager.template_direct_verdict_pw_eager] do for
      [value_compare_pw] ([ValueDriverTreeEq]'s [types_fuel_eq] at mode
      [true] with the guard [guard1_eq]);
    - §3 definedness: the load's domain ([ValueTableSN.load_domain_typed]),
      then the [Dtypes] call's domain from the driver's domain induction
      ([ValueTreeRoot.dr_total_g]) at the root invariant of a [Dtypes]
      call (the two sides' own elements, kind 9, no [τ]);
    - §4 [types_verdict_lazy]/[_eager]: [ValueDirectEntries.types_verdict]
      under the engines' assumptions (as [ValueTreeRoot.lazy_verdicts_lazy]). *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts TemplateFixpointCompleteness PCUICSafeConversionComplete.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateConversionAgreementsFuel TemplateConversionVerdictsFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require Import ValueDriverComplete.
From MetaRocq.Lazy Require PartialLazy PartialLazyFuel ValueCall VGTree ValueDriverTree ValueDriverTreeEq
  ValueTreeEngine ValueTreeOps ValueLazyD ValueEager VGReduct TemplateSyntacticShortcut VGInstance ValueDirectModel
  ValueDirectEntries ValueTreeEntries ValueTreeLazy ValueTreeEager ValueTreeEntriesNos ValueTreeRoot ValueTreeGood ValueTreeGoodUnfold
  ValueTableSN ValueTreeDomain ValueTreeTotal ValueTreeMeasure ValueTreeVerdict ValueTree Red1aK.
From Partial Require Import Partial.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ValueCall ValueTreeEngine ValueTreeEntries ValueTreeEntriesNos.

(** ** 2. The fuel-free entry is that path at a large fuel *)

Definition value_types_tnos (f : forall c : ecall, PartialLazy.lorec ecall eresult (eresult c)) (delta : bool) (N : nat)
  (decls : Ast.Env.global_declarations) (U : template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) (Γ : Ast.Env.context) (A B : Ast.term) : option bool :=
  match PartialLazyFuel.f_fuel f ebot N N (Cload delta decls Γ (A :: B :: hyp_goals Γ)) with
  | Some (P, vA :: vB :: hyps) => PartialLazyFuel.f_fuel f ebot N N (Cdr U oracle true P (Dtypes hyps vA vB))
  | _ => None
  end.

Lemma types_tnos_lazy N decls U oracle Γ A B b : 3 <= N ->
  value_types_tnos ebody false N decls U oracle Γ A B = Some b -> NLT.value_types_nos decls U oracle N Γ A B = Some b.
Proof.
  intros HN. unfold value_types_tnos, NLT.value_types_nos.
  destruct (PartialLazyFuel.f_fuel ebody ebot N N (Cload false decls Γ (A :: B :: hyp_goals Γ))) as [r|] eqn:Et; [|discriminate].
  pose proof (ValueTreeLazy.lazy_load_some N decls Γ _ r HN Et) as El.
  change (ValueLazyD.LazyValueMD.load N decls Γ (A :: B :: hyp_goals Γ)) with
    (ValueDriverTreeEq.LazyValueOperationsD.load N decls Γ (A :: B :: hyp_goals Γ)).
  destruct (ValueDriverTreeEq.LazyValueOperationsD.load N decls Γ (A :: B :: hyp_goals Γ)) as [[P' vs]|] eqn:EL; [|discriminate].
  injection El as <-. cbn [fst snd].
  destruct vs as [|vA [|vB hyps]]; try discriminate.
  pose proof (Hag := ValueTreeLazy.lazy_load_prog N decls Γ _ P' _ HN EL).
  rewrite (ValueDriverTreeEq.TLD.S1.types_fuel_eq ebody otree strip_lazy N U oracle true P' Hag (fun _ => eq_refl)
    (ValueDriverTreeEq.TLD.guard1_eq ebody otree strip_lazy N U oracle P' Hag (fun _ => eq_refl)) N hyps vA vB).
  exact id.
Qed.

Lemma types_tnos_eager N decls U oracle Γ A B b : 3 <= N ->
  value_types_tnos ebody true N decls U oracle Γ A B = Some b -> NET.value_types_nos decls U oracle N Γ A B = Some b.
Proof.
  intros HN. unfold value_types_tnos, NET.value_types_nos.
  destruct (PartialLazyFuel.f_fuel ebody ebot N N (Cload true decls Γ (A :: B :: hyp_goals Γ))) as [r|] eqn:Et; [|discriminate].
  pose proof (ValueTreeEager.eager_load_some N decls Γ _ r HN Et) as El.
  change (ValueEager.EagerValueM.load N decls Γ (A :: B :: hyp_goals Γ)) with
    (ValueEager.EagerValueOperations.load N decls Γ (A :: B :: hyp_goals Γ)).
  destruct (ValueEager.EagerValueOperations.load N decls Γ (A :: B :: hyp_goals Γ)) as [[P' vs]|] eqn:EL; [|discriminate].
  injection El as <-. cbn [fst snd].
  destruct vs as [|vA [|vB hyps]]; try discriminate.
  pose proof (Hag := ValueTreeEager.eager_load_prog N decls Γ _ P' _ HN EL).
  rewrite (ValueDriverTreeEq.TE.S1.types_fuel_eq ebody otree strip_eager N U oracle true P' Hag (fun _ => eq_refl)
    (ValueDriverTreeEq.TE.guard1_eq ebody otree strip_eager N U oracle P' Hag (fun _ => eq_refl)) N hyps vA vB).
  exact id.
Qed.

Section Transfer.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation universes := (template_universes Σ).

(** The fuel of a [Some] answer of the pfix path. *)
Lemma types_pw_fuel delta oracle Γ A B answer :
  TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s A B = false ->
  value_types_pw delta oracle declarations universes Γ A B ↦ Some answer ->
  exists N0, forall N, N0 <= N -> value_types_tnos ebody delta N declarations universes oracle Γ A B = Some answer.
Proof.
  intros Es computed. unfold value_types_pw in computed. rewrite Es in computed.
  apply (PartialLazyFuel.pfix_fast_bind_fuel ebody ebot ev_sel ev_fast (Cload delta declarations Γ (A :: B :: hyp_goals Γ)) _
   (fun N r => match r with
      | Some (P, vA :: vB :: hyps) => PartialLazyFuel.f_fuel ebody ebot N N (Cdr universes oracle true P (Dtypes hyps vA vB))
      | _ => None end) _ computed).
  intros v Hv. destruct v as [[P vs]|]; [destruct vs as [|vA [|vB hyps]]|];
    try (apply ValueTreeLazy.hasdef_ret_inv in Hv; discriminate Hv).
  destruct (PartialLazyFuel.pfix_fast_fuel_exact ebody ebot ev_sel ev_fast _ _ Hv) as [N1 HN1].
  exists N1. intros N HN. apply HN1; assumption.
Qed.

Theorem types_verdict_pw (delta : bool) oracle {Γ A B s r answer}
 (sortedA : typing Σ Γ A (tSort s)) (sortedB : typing Σ Γ B (tSort r))
 (computed : value_types_pw delta oracle declarations universes (trans_local Γ) (trans A) (trans B) ↦ Some answer) :
 answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv A B (tSort s) ∥.
Proof.
 destruct (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s (trans A) (trans B)) eqn:Es.
 { unfold value_types_pw in computed. rewrite Es in computed.
   apply ValueTreeLazy.hasdef_ret_inv in computed. injection computed as <-. split; [intros _|reflexivity].
   destruct (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.syntax_equal_s_fuel _ _ Es) as [n0 Hn0].
   exact (template_syntactic_sound wfΣ hInj hNorm n0 Γ A B (Hn0 n0 (le_n _)) (tSort s) (tSort r) sortedA sortedB). }
 destruct (types_pw_fuel delta oracle _ _ _ answer Es computed) as [N0 HN0].
 set (N := Nat.max N0 3).
 specialize (HN0 N (Nat.le_max_l _ _)).
 destruct delta.
 - exact (NET.types_verdict_nos wfΣ hInj hNorm hComparison translated oracle N sortedA sortedB
     (types_tnos_eager N _ _ _ _ _ _ _ (Nat.le_max_r _ _) HN0)).
 - exact (NLT.types_verdict_nos wfΣ hInj hNorm hComparison translated oracle N sortedA sortedB
     (types_tnos_lazy N _ _ _ _ _ _ _ (Nat.le_max_r _ _) HN0)).
Qed.
End Transfer.

(** ** 3. Definedness *)

Section Total.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hNorm : TypingCertificates.DeepNormalizationIn Σ.
Hypothesis hInjA : forall φ, ∥ Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Hypothesis sn : EngineSpec.SN Σ.
Hypothesis hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ.
Hypothesis snk : Red1aK.SN_k Σ.
Context {hH : LazyHeads Σ}.
Local Abbreviation universes := (TemplateConversion.template_universes Σ).

(** The loaded problem: the values with their witnesses, the program an instance. *)
Lemma loaded_witnesses delta Γ ts As P vs :
  wf_local Σ Γ -> All2 (fun t A => typing Σ Γ t A) ts As ->
  PartialLazy.graph ebody (Cload delta declarations (trans_local Γ) (map trans ts)) (Some (P, vs)) ->
  exists Q, P = strip_lazy Q /\ ValueTreeVerdict.refuel Q /\
    (VGInstance.vp_delta Q = false \/ exists Pe, Q = ValueTree.to_vg Pe /\ ValueTreeVerdict.erefuel Pe) /\
    VGInstance.vctx_ok declarations Q Γ /\
    Forall2 (fun v t => exists r, ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q Γ v r /\ ∥ ∑ B, cumulSpec0 typing Σ Γ Conv r t B ∥) vs ts.
Proof.
  intros wfΓ typed h.
  destruct (ValueTreeGoodUnfold.load_gwit HS sn delta Γ ts As P vs wfΓ typed h) as (Q & EP & Hdl & Hpe & Hrf & Hc & Hw).
  exists Q. split; [symmetry; exact EP|]. split; [exact Hrf|]. split; [|split; [exact Hc|exact Hw]].
  destruct delta; [right|left; exact Hdl].
  destruct (Hpe eq_refl) as (Pe & EQ). destruct (ValueTreeVerdict.erefuel_of_load _ _ _ _ _ h) as (Pe' & E' & R').
  exists Pe. split; [exact EQ|]. apply (ValueTreeRoot.erefuel_strip (Pe' := Pe')); [|exact R'].
  rewrite E', <- EP, EQ. reflexivity.
Qed.

(** The context relation of the loaded hypotheses (as in [ValueTreeRoot.compare_call_dom]). *)
Lemma loaded_ctx_rel Q Γ hyps : wf_local Σ Γ -> VGInstance.vctx_ok declarations Q Γ ->
  Forall2 (fun v t => exists r, ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q Γ v r /\ ∥ ∑ B, cumulSpec0 typing Σ Γ Conv r t B ∥) hyps
    (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ) ->
  ValueTreeDomain.ctx_rel (Σ := Σ) (declarations := declarations) Q (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q) hyps Γ.
Proof.
  intros wfΓ Hc Hw3. pose proof HS as (wfΣ & hInj & translated).
  split; [rewrite (Forall2_length Hw3), mapi_length; reflexivity|]. split; [exact Hc|]. split; [constructor; exact wfΓ|].
  intros i v decl e1 e2.
  assert (Ei : nth_error (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ) i = Some (lift0 (S i) decl.(decl_type)))
    by (rewrite nth_error_mapi, e2; reflexivity).
  destruct (ValueTreeRoot.Forall2_nth' _ _ _ _ _ _ Hw3 e1 Ei) as (r & wr & [(B & cr)]).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) (type_Rel Σ Γ i decl wfΓ e2)) as [s0 typed].
  exists r, s0. split; [exact wr|]. constructor. exact (ValueTreeRoot.conv_at HS cr typed).
Qed.

Theorem types_call_dom delta oracle Γ A B s r P vs :
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  PartialLazy.graph ebody (Cload delta declarations (trans_local Γ) (trans A :: trans B :: hyp_goals (trans_local Γ)))
    (Some (P, vs)) ->
  exists vA vB hyps, vs = vA :: vB :: hyps /\
    PartialLazy.domain ebody (Cdr universes oracle true P (Dtypes hyps vA vB)).
Proof.
  intros sortedA sortedB h. pose proof HS as (wfΣ & hInj & translated).
  rewrite trans_hyp_goals in h.
  change (trans A :: trans B :: map trans (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ))
    with (map trans (A :: B :: mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ)) in h.
  pose proof (wfΓ := typing_wf_local sortedA).
  destruct (ValueTreeRoot.hyps_typed HS Γ wfΓ) as [As typedH].
  destruct (loaded_witnesses delta Γ _ (tSort s :: tSort r :: As) P vs wfΓ
     (All2_cons sortedA (All2_cons sortedB typedH)) h) as (Q & -> & Hrf & Hinst & Hc & Hw).
  inversion Hw as [|vA ? vs1 ? HA Hw1]; subst. inversion Hw1 as [|vB ? hyps ? HB Hw2]; subst.
  exists vA, vB, hyps. split; [reflexivity|].
  destruct HA as (rA & wA & _). destruct HB as (rB & wB & _).
  set (E0 := fun _ : nat => false).
  refine (proj1 (ValueTreeRoot.dr_total_g HS hInjA snA Q Hrf Hinst sn hNorm hComparison snk oracle true
    (Dtypes hyps vA vB)
    (ValueTreeMeasure.mkGhost 1 (ValueTreeMeasure.cel Σ Γ E0 rA) (ValueTreeMeasure.cel Σ Γ E0 rB) None None 9 0) Γ E0 _ _)).
  - constructor; cbn.
    + apply ValueTreeMeasure.mu_good_iff. cbn.
      split; [exact (ValueTreeTotal.cel_good _ hNorm _ hComparison snk Γ E0 rA (VGReduct.rwit_typed (ValueTreeGood.gwit_rwit _ _ _ _ wA)))|].
      split; [exact (ValueTreeTotal.cel_good _ hNorm _ hComparison snk Γ E0 rB (VGReduct.rwit_typed (ValueTreeGood.gwit_rwit _ _ _ _ wB)))|].
      split; exact I.
    + reflexivity.
    + reflexivity.
    + intros i e. discriminate e.
    + intros _. reflexivity.
    + split; [reflexivity|]. split; [reflexivity|].
      split; [exists rA; split; [exact wA|apply ValueTreeMeasure.oele_refl]|].
      exists rB; split; [exact wB|apply ValueTreeMeasure.oele_refl].
  - split; [exact (loaded_ctx_rel Q Γ hyps wfΓ Hc Hw2)|exact I].
Qed.

Theorem value_types_pw_total delta oracle Γ A B s r :
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  exists result, value_types_pw delta oracle declarations universes (trans_local Γ) (trans A) (trans B) ↦ result.
Proof.
  intros sortedA sortedB. pose proof HS as (wfΣ & hInj & translated).
  unfold value_types_pw.
  destruct (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s (trans A) (trans B));
    [exists (Some true); apply hasdef_ret|].
  pose proof (wfΓ := typing_wf_local sortedA).
  destruct (ValueTreeRoot.hyps_typed HS Γ wfΓ) as [As typedH].
  pose proof (DL := ValueTableSN.load_domain_typed wfΣ hInjA snA translated delta Γ _ (tSort s :: tSort r :: As) wfΓ
     (All2_cons sortedA (All2_cons sortedB typedH))).
  change (map trans (A :: B :: mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ))
    with (trans A :: trans B :: map trans (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ)) in DL.
  rewrite <- trans_hyp_goals in DL.
  set (cl := Cload delta declarations (trans_local Γ) (trans A :: trans B :: hyp_goals (trans_local Γ))) in *.
  pose proof (GL := PartialLazy.computational_pfix_fast_graph ebody ev_sel ev_fast cl DL).
  set (rl := value (PartialLazy.computational_pfix_fast ebody ev_sel ev_fast cl) DL) in GL.
  pose proof (HL := proj1 (PartialLazy.computational_pfix_fast_graph_iff ebody ev_sel ev_fast cl rl) GL).
  destruct rl as [[P vs]|] eqn:Er.
  - destruct (types_call_dom delta oracle Γ A B s r P vs sortedA sortedB GL) as (vA & vB & hyps & -> & DC).
    set (cc := Cdr universes oracle true P (Dtypes hyps vA vB)) in *.
    pose proof (GC := PartialLazy.computational_pfix_fast_graph ebody ev_sel ev_fast cc DC).
    exists (value (PartialLazy.computational_pfix_fast ebody ev_sel ev_fast cc) DC).
    eapply hasdef_bind; [exact HL|].
    exact (proj1 (PartialLazy.computational_pfix_fast_graph_iff ebody ev_sel ev_fast cc _) GC).
  - exists None. eapply hasdef_bind; [exact HL|]. apply hasdef_ret.
Qed.
End Total.

(** ** 4. The entry's verdict under the engines' assumptions *)

Theorem types_verdict_value (delta : bool) {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (assumed : ValueTreeRoot.lazy_engine_assumptions cf gc Σ) declarations
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations) :
  ValueDirectEntries.types_verdict Σ
    (value_types_pw delta ValueDirectModel.kernel_oracle declarations (template_universes Σ)).
Proof.
  intros Γ A B s r sortedA sortedB.
  pose proof (Build_LazyHeads _ _ _ (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison)) as hH.
  destruct (ValueTreeRoot.engine_assumptions_split assumed) as [[[snA hInjA] [sn]] [snk]].
  destruct (value_types_pw_total (wfΣ, (hInj, translated)) hNorm hInjA snA sn hComparison snk delta
    ValueDirectModel.kernel_oracle Γ A B s r sortedA sortedB) as [result computed].
  exists result. split; [exact computed|]. intros answer ->.
  exact (types_verdict_pw wfΣ hInj hNorm hComparison translated delta _ sortedA sortedB computed).
Qed.
