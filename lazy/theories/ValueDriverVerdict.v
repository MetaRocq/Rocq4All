(* Distributed under the terms of the MIT license. *)
(** * WP-V4: the verdict of the value-level driver

    [vsound_at fuel] for every budget (by induction, from parts A to F),
    and the acceptance theorem of [value_compare], with the statement of
    [TemplateConversionPositiveSoundness.template_direct_acceptance_sound]
    and the Section context of [TemplateConversionCompleteness]'s verdict
    theorems.  The verdict theorem ([template_verdict], both directions)
    is stated with the completeness direction as a hypothesis: that
    direction is WP-V5. *)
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
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionVerdicts.TemplateConversionWorkerPositive
  TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine TemplateFixpointCompleteness
  PCUICSafeConversionComplete.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound ValueDriverSoundA
  ValueDriverSoundB ValueDriverSoundC ValueDriverSoundD ValueDriverSoundE ValueDriverSoundF ValueDriverSoundQ.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverVerdict (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module Import D := ValueDriverSound L G.
Module A := ValueDriverSoundA L G.
Module B := ValueDriverSoundB L G.
Module C := ValueDriverSoundC L G.
Module SD := ValueDriverSoundD L G.
Module SE := ValueDriverSoundE L G.
Module SF := ValueDriverSoundF L G.
Module SQ := ValueDriverSoundQ L G.

Section Levels.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation LTel := (@lv_telescope cf _ Σ declarations oracle P).
Local Abbreviation LF := (@lv_frames cf _ Σ declarations oracle P).
Local Abbreviation LB := (@B.lv_block cf _ Σ declarations oracle P).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).

(** [vneutral]: the heads (ARCH-S: the left side is a weak head, at the
    step's fuel too), dispatched to parts B, C and E. *)
Theorem lv_neutral_step n :
  LTel n -> LF n -> LB n ->
  @lv_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  @lv_neutrals cf _ Σ declarations P (vtypes universes oracle P n) ->
  @lv_views cf _ Σ declarations P (vneutral universes oracle P (S n)).
Proof.
  intros tels frames blocks compares types Γ Γv t0 u T U w0 w2 ok f0 f2 left0 right m0 m2 computed.
  vrows_in computed; simpl in computed.
  apply vreject_true in computed.
  (* ARCH-S: [w0] is a weak head ([is_whnf]), at this step's fuel too; no
     weak head re-taken *)
  pose proof (again := L.is_whnf_whnf n P w0 (whnfd_is_whnf P m0 f0)).
  destruct (L.whnf_holds env n P Γ t0 T w0 w0 left0 m0 again) as [[t [m1 [conv0 _]]]].
  pose proof (fixed1 := again).
  pose proof (f1 := f0).
  pose proof (left := (cumul_typing wfΣ _ Conv _ _ _ conv0).2).
  enough (rest : ∥ cumulSpec0 typing Σ Γ Conv t u T ∥).
  { destruct rest as [rest]. exact (sq (value_trans_chain wfΣ conv0 rest)). }
  clear m0 again left0 f0.
  rename w0 into w1.
  destruct (L.view P w1) as [h1 K1] eqn:view1, (L.view P w2) as [h2 K2] eqn:view2.
  destruct h1; destruct h2; try discriminate computed.
  all: try solve [destruct K1; try discriminate computed; destruct K2; discriminate computed].
  all: try solve [repeat match type of computed with context [match ?x with Some _ => _ | None => _ end] =>
    destruct x end; discriminate computed].
  - (* sorts *)
    destruct K1; [|discriminate]. destruct K2; [|discriminate].
    rw (A.vsort_view wfΣ hInj translated P m1 f1 view1) in left |- *. rw (A.vsort_view wfΣ hInj translated P m2 f2 view2) in right |- *.
    exact (template_compare_ready_sorts wfΣ left right computed).
  - (* inductives *)
    rw (vsame_or P w1 w2 _ K1 _ K2 (KInd i) (KInd i0) (eqb i i0) view1 view2 eq_refl eq_refl
      ltac:(intros [= <-]; apply eqb_refl)) in computed.
    destruct (eqb i i0) eqn:same; [|discriminate]. apply ReflectEq.eqb_eq in same. subst i0.
    match type of computed with context [if forallb2 ?f u0 u1 then _ else _] =>
      destruct (forallb2 f u0 u1) eqn:instb; [|discriminate] end.
    assert (inst : template_instance_compare universes u0 u1 = Some true) by (cbn; now rw instb).
    pose proof (tl := L.tele_ind P Γ w1 i u0 K1 (proj1 ok) view1). rw tl in computed.
    destruct (template_inductive declarations i) as [[md id]|] eqn:found; [|discriminate].
    cbn [option_map] in tl, computed.
    destruct (vsplit_args (vnorm K1)) as [a1|] eqn:s1; [|discriminate].
    destruct (vsplit_args (vnorm K2)) as [a2|] eqn:s2; [|discriminate].
    exact (B.vneutral_ind_sound wfΣ hInj translated oracle P n tels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ok f1 f2 left right m1 m2 view1 view2 inst found s1 s2 _ (dinject_ok P _ _ tl) computed).
  - (* constructors *)
    rw (vsame_or P w1 w2 _ K1 _ K2 (KCtor i k) (KCtor i0 k0) (eqb i i0 && Nat.eqb k k0) view1 view2 eq_refl eq_refl
      ltac:(intros [= <- <-]; now rw eqb_refl Nat.eqb_refl)) in computed.
    destruct (eqb i i0 && Nat.eqb k k0) eqn:same; [|discriminate].
    apply andb_true_iff in same as [same samek]. apply ReflectEq.eqb_eq in same. subst i0.
    apply Nat.eqb_eq in samek. subst k0.
    match type of computed with context [if forallb2 ?f u0 u1 then _ else _] =>
      destruct (forallb2 f u0 u1) eqn:instb; [|discriminate] end.
    assert (inst : template_instance_compare universes u0 u1 = Some true) by (cbn; now rw instb).
    pose proof (tl := L.tele_ctor P Γ w1 i k u0 K1 (proj1 ok) view1). rw tl in computed.
    destruct (template_constructor declarations i k) as [[md cd]|] eqn:found; [|discriminate].
    cbn [option_map] in tl, computed.
    destruct (vsplit_args (vnorm K1)) as [a1|] eqn:s1; [|discriminate].
    destruct (vsplit_args (vnorm K2)) as [a2|] eqn:s2; [|discriminate].
    exact (B.vneutral_construct_sound wfΣ hInj translated oracle P n tels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ok f1 f2 left right m1 m2 view1 view2 inst found s1 s2 _ (dinject_ok P _ _ tl) computed).
  - (* levels *)
    destruct (Nat.eqb l l0) eqn:same; [|discriminate]. apply Nat.eqb_eq in same. subst l0.
    destruct (level_type Γv l) as [ty|] eqn:lt; [|discriminate].
    exact (C.vneutral_level_sound wfΣ hInj translated oracle P n frames _ _ _ _ _ _ _ _ _ _ _ _ _
      ok fixed1 f2 left right m1 m2 view1 view2 lt computed).
  - (* constants *)
    rw (vsame_or P w1 w2 _ K1 _ K2 (KConst c) (KConst c0) (eqb c c0) view1 view2 eq_refl eq_refl
      ltac:(intros [= <-]; apply eqb_refl)) in computed.
    destruct (eqb c c0) eqn:same; [|discriminate]. apply ReflectEq.eqb_eq in same. subst c0.
    match type of computed with context [if forallb2 ?f u0 u1 then _ else _] =>
      destruct (forallb2 f u0 u1) eqn:instb; [|discriminate] end.
    assert (inst : template_instance_compare universes u0 u1 = Some true) by (cbn; now rw instb).
    destruct (L.decl_of_eq P Γ w1 _ K1 c (proj1 ok) view1 eq_refl) as [r ed]. rw ed in computed.
    destruct (template_lookup declarations c) as [[cb|]|] eqn:found; try discriminate.
    cbn [option_map] in computed.
    destruct (L.dinject P (DConstTy w1) 0 #|Γv| []) as [ty|] eqn:ity; [|discriminate].
    rw (L.dinject_const P Γ w1 c u0 K1 cb #|Γv| [] (proj1 ok) view1 found) in ity.
    exact (C.vneutral_const_sound wfΣ hInj translated oracle P n frames _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ok fixed1 f2 left right m1 m2 view1 view2 inst found ity computed).
  - (* fixpoints *)
    destruct (Nat.eqb idx idx0) eqn:same; [|discriminate]. apply Nat.eqb_eq in same. subst idx0.
    destruct (vblock universes oracle P n Γv mfix mfix0) as [[]|] eqn:blk; try discriminate.
    cbn [template_and] in computed.
    destruct (nth_error mfix idx) as [[[[na ty] r] b]|] eqn:comp; [|discriminate].
    exact (B.vneutral_fix_sound wfΣ hInj translated oracle P n blocks frames _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ok fixed1 f2 left right m1 m2 view1 view2 blk comp computed).
  - (* cofixpoints *)
    destruct (Nat.eqb idx idx0) eqn:same; [|discriminate]. apply Nat.eqb_eq in same. subst idx0.
    destruct (vblock universes oracle P n Γv mfix mfix0) as [[]|] eqn:blk; try discriminate.
    cbn [template_and] in computed.
    destruct (nth_error mfix idx) as [[[[na ty] r] b]|] eqn:comp; [|discriminate].
    exact (B.vneutral_cofix_sound wfΣ hInj translated oracle P n blocks frames _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ok fixed1 f2 left right m1 m2 view1 view2 blk comp computed).
  - (* cases with stored indices *)
    match type of view1 with _ = (HCase _ _ _ ?x _ _ _ _, _) => destruct x as [inv1|]; [|discriminate computed] end.
    match type of view2 with _ = (HCase _ _ _ ?x _ _ _ _, _) => destruct x as [inv2|]; [|discriminate computed] end.
    exact (SE.vcase_step_sound wfΣ hInj hNorm translated oracle P n tels compares types frames
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ok fixed1 f2 left right m1 m2 view1 view2 computed).
Qed.

Record vsound_at (fuel : nat) : Prop := {
  vs_reduce : @lv_reduce cf _ Σ declarations oracle P fuel;
  vs_compare : @lv_terms cf _ Σ declarations P (vcompare universes oracle P fuel);
  vs_types : @lv_neutrals cf _ Σ declarations P (vtypes universes oracle P fuel);
  vs_telescope : LTel fuel;
  vs_eqappr : @lv_rneutrals cf _ Σ declarations P (veqappr universes oracle P fuel);
  vs_eqwhnf : @lv_rviews cf _ Σ declarations P (veqwhnf universes oracle P fuel);
  vs_rigid : @lv_rviews cf _ Σ declarations P (vrigid universes oracle P fuel);
  vs_neutral : @lv_views cf _ Σ declarations P (vneutral universes oracle P fuel);
  vs_frames : LF fuel;
  vs_args : @lv_args cf _ Σ declarations oracle P fuel;
  vs_block : LB fuel;
  vs_singleton : @lv_singleton cf _ Σ declarations oracle P fuel;
  vs_quot : @lv_quot cf _ Σ declarations oracle P fuel
}.

Theorem vsound_all fuel : vsound_at fuel.
Proof.
  induction fuel as [|n [reduces compares types tels eqapprs eqwhnfs rigids neutrals frames args blocks singles quots]].
  - constructor; hnf; intros; match reverse goal with H : _ = Some _ |- _ => vrows_in H; cbn in H; discriminate H end.
  - constructor.
    + exact (A.lv_reduce_step wfΣ hInj translated oracle P n reduces quots singles).
    + exact (A.lv_compare_step wfΣ hInj hNorm translated oracle P n reduces compares eqapprs).
    + exact (A.lv_types_step wfΣ hInj hNorm oracle P n eqapprs).
    + exact (B.lv_telescope_step wfΣ hInj translated oracle P n compares tels).
    + exact (A.lv_eqappr_step wfΣ oracle P n reduces eqwhnfs).
    + exact (A.lv_eqwhnf_step wfΣ hInj translated oracle P n reduces eqwhnfs rigids neutrals
        (B.veta_sound wfΣ hInj translated oracle P n tels)).
    + exact (A.lv_rigid_step wfΣ hInj hNorm translated oracle P n types neutrals
        (B.veta_sound wfΣ hInj translated oracle P n tels)).
    + exact (lv_neutral_step n tels frames blocks compares types).
    + exact (SF.lv_frames_step_full wfΣ hInj hNorm translated oracle P n reduces args tels compares types frames).
    + exact (C.lv_args_step wfΣ hInj translated oracle P n reduces compares args).
    + exact (B.lv_block_step wfΣ hInj hNorm translated oracle P n compares types).
    + exact (SD.lv_singleton_step wfΣ hInj translated oracle P n reduces
        (G.guard_sound wfΣ hInj hNorm translated oracle P n)).
    + exact (SQ.lv_quot_step wfΣ hInj translated oracle P n reduces).
Qed.
End Levels.

(** ** The entry point *)
Lemma trans_mapi_types (Γ : context) k :
  mapi_rec (fun j d => Ast.lift (S j) 0 d.(TemplateBasicAst.decl_type)) (trans_local Γ) k =
  map trans (mapi_rec (fun j d => lift (S j) 0 d.(decl_type)) Γ k).
Proof.
  induction Γ as [|d Γ ih] in k |- *; cbn; [reflexivity|].
  rw ih trans_lift. reflexivity.
Qed.

Lemma trans_value_goals Γ A t u :
  value_goals (trans_local Γ) (trans A) (trans t) (trans u) =
  map trans (A :: t :: u :: mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ).
Proof. unfold value_goals, mapi. cbn [map]. now rw trans_mapi_types. Qed.

Lemma Forall2_nth {A B} (R : A -> B -> Prop) l l' i a b :
  Forall2 R l l' -> nth_error l i = Some a -> nth_error l' i = Some b -> R a b.
Proof.
  intro all. induction all in i |- *; destruct i; cbn; try discriminate.
  - now intros [= <-] [= <-].
  - apply IHall.
Qed.

Lemma hyps_ctx_ok {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) declarations P (Γ : context) hyps :
  wf_local Σ Γ -> L.ctx_ok declarations P Γ ->
  Forall2 (fun v t => @L.holds cf _ Σ declarations P Γ v t) hyps (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ) ->
  @vctx_ok cf _ Σ declarations P hyps Γ.
Proof.
  intros wf cok all. split; [exact cok|]. split.
  - rw (Forall2_length all). now rw mapi_length.
  - intros i v decl hv hd.
    assert (h : forall x, x = lift0 (S i) decl.(decl_type) -> @L.holds cf _ Σ declarations P Γ v x).
    { intros x ->. apply (Forall2_nth _ _ _ _ _ _ all hv). now rw nth_error_mapi hd. }
    destruct (annotated_typing_boundary (wfΣ := wfΣ) (type_Rel Σ Γ i decl wf hd)) as [s typed].
    sq. exists (lift0 (S i) decl.(decl_type)), s. split; [exact (h _ eq_refl)|].
    exact (cumul_Refl typing Σ Γ Conv _ (tSort s) typed).
Qed.

Lemma hyps_typed_rec {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (Γ : context) (l : context) k :
  (forall i d, nth_error l i = Some d -> ∑ A, typing Σ Γ (lift (S (k + i)) 0 d.(decl_type)) A) ->
  ∑ As, All2 (fun t A => typing Σ Γ t A) (mapi_rec (fun j d => lift (S j) 0 d.(decl_type)) l k) As.
Proof.
  induction l as [|d l ih] in k |- *; intro typed.
  - exists []. constructor.
  - destruct (typed 0 d eq_refl) as [A0 t0]. rw Nat.add_0_r in t0.
    destruct (ih (S k)) as [As all].
    { intros i e found. destruct (typed (S i) e found) as [A1 t1].
      exists A1. now rw (Nat.add_succ_r k i) in t1. }
    exists (A0 :: As). cbn. constructor; [exact t0|exact all].
Qed.

Lemma hyps_typed {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (Γ : context) (wf : wf_local Σ Γ) :
  ∑ As, All2 (fun t A => typing Σ Γ t A) (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ) As.
Proof.
  apply hyps_typed_rec. intros i d found.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) (type_Rel Σ Γ i d wf found)) as [s typed].
  exists (tSort s). exact typed.
Qed.

Section Verdict.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation universes := (template_universes Σ).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).

(** The statement of [template_direct_acceptance_sound], for the value
    driver with any unfolding oracle. *)
Theorem template_direct_acceptance_sound_value oracle fuel {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 unfold value_compare in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:shortcut.
 { exact (template_syntactic_sound wfΣ hInj hNorm fuel Γ t u shortcut A A left right). }
 destruct (Sort.is_sprop s) eqn:irrelevant.
 { sq. apply cumul_PI; [exact left|exact right|].
   exists s. split; [exact sorted|]. destruct s; try discriminate irrelevant; reflexivity. }
 rw trans_value_goals in computed.
 destruct (L.load fuel declarations (trans_local Γ) _) as [[P vs]|] eqn:loaded; [|discriminate].
 destruct (hyps_typed wfΣ Γ (typing_wf_local left)) as [As typedH].
 pose proof (all := L.load_holds env fuel Γ _ (tSort s :: A :: A :: As) P vs
   ltac:(constructor; [exact sorted|constructor; [exact left|constructor; [exact right|exact typedH]]]) loaded).
 pose proof (cok := L.ctx_ok_load fuel Γ _ P vs loaded).
 destruct vs as [|vA [|vt [|vu hyps]]]; try discriminate computed.
 inversion all as [|? ? ? ? mA all1]; subst. inversion all1 as [|? ? ? ? mt all2]; subst.
 inversion all2 as [|? ? ? ? mu all3]; subst.
 destruct (vsound_all wfΣ hInj hNorm translated oracle P fuel) as [_ compares].
 exact (compares Γ hyps A s s t u vA vt vu
   (hyps_ctx_ok wfΣ declarations P Γ hyps (typing_wf_local left) cok all3) sorted eq_refl left right mA mt mu computed).
Qed.

(** The statement of [template_direct_verdict]: the acceptance direction
    is the theorem above; the rejection direction is WP-V5's, taken here
    as the hypothesis [rejections]. *)
Theorem template_direct_verdict_value oracle fuel {Γ A s t u answer}
 (rejections : value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some false -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False)
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 split.
 - intros ->. exact (template_direct_acceptance_sound_value oracle fuel sorted left right computed).
 - intro converted. destruct answer; [reflexivity|]. exfalso. exact (rejections computed converted).
Qed.
End Verdict.
End ValueDriverVerdict.

(** WP-U7f3b (§2.6 D2): the guard of the entry block, the [vtypes] of the
    block over [VGuard0S] (the fast test), sound by that block's
    [vsound_all].  The extraction blocks use [ValueDriverBlock.VGuard1], the
    same text over [VALUE_OPS]. *)
Module VGuard1S (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) <: VGUARD_SOUND L.
Module G0 := VGuard0S L.
Module V0 := ValueDriverVerdict L G0.
Definition guard := V0.D.vtypes.
Lemma guard_sound {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog) (n : nat)
  (Γ : context) (Γv : list L.value) (t u T U : term) (vt vu : L.value) :
  (L.ctx_ok declarations P Γ /\ (#|Γv| = #|Γ|) /\
   (forall i v decl, nth_error Γv i = Some v -> nth_error Γ i = Some decl ->
     ∥ ∑ U s, @L.holds cf _ Σ declarations P Γ v U × cumulSpec0 typing Σ Γ Conv (lift0 (S i) decl.(decl_type)) U (tSort s) ∥)) ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  @L.holds cf _ Σ declarations P Γ vt t -> @L.holds cf _ Σ declarations P Γ vu u ->
  guard (template_universes Σ) oracle P n Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof. destruct (V0.vsound_all wfΣ hInj hNorm translated oracle P n) as [_ _ types]. exact (types Γ Γv t u T U vt vu). Qed.
End VGuard1S.

