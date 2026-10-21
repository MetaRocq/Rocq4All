(* Distributed under the terms of the MIT license. *)
(** * WP-V4, part A: soundness of the type-directed and untyped steps

    One level of [ValueDriverSound]'s block from the level below:
    [vreduce], [vcompare] (irrelevance, η at a product type, record η by
    a hypothesis proved in part B, else [veqappr]), [vtypes], [veqappr],
    [veqwhnf] (the lazy δ loop), [vfinal], [vrigid] (sorts, products). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionComparison TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionPositive TemplateConversionWorkerPositive TemplateConversionSyntactic
  TemplateFixpointCompleteness PCUICSafeConversionComplete TemplateSyntaxEquality TemplateConversionCorrectness
  TemplateElaborationCompleteness.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundA (L : VALUE_ENGINE).
Module Import D := ValueDriverSound L.
Arguments vsplit_args : simpl never.
Arguments vprojs : simpl never.
Arguments level_type : simpl never.
Arguments vflex : simpl never.
Arguments vkey_eqb : simpl never.

Section A.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ))
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation origin := (@L.origin cf Σ declarations).
Local Abbreviation holds := (@L.holds cf Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf Σ declarations).
Local Abbreviation LR := (@lv_reduce cf Σ declarations oracle P).
Local Abbreviation LT := (@lv_terms cf Σ declarations P).
Local Abbreviation LN := (@lv_neutrals cf Σ declarations P).
Local Abbreviation LW := (@lv_wneutrals cf Σ declarations P).
Local Abbreviation LV := (@lv_views cf Σ declarations P).

(** [vreduce]: the engine's weak head (VL1), then at δ off the driver's
    own step ([vsingleton], part D's [lv_singleton_step]). *)
Theorem lv_reduce_step n : LR n -> @lv_singleton cf Σ declarations oracle P n -> LR (S n).
Proof.
  intros reduces singles delta Γ Γv t A v v' ok typed held computed.
  simpl in computed.
  destruct (L.whnf n P v) as [w|] eqn:wh; [|discriminate].
  pose proof (fixed := L.whnf_idem P Γ t n v w held wh).
  destruct (whnf_conv wfΣ hInj translated n P typed held wh) as [[u [hu cu]]].
  pose proof (tu := (cumul_typing wfΣ _ Conv _ _ _ cu).2).
  destruct delta.
  - destruct (L.unfold1 n P w) as [[w'|]|] eqn:unf; try discriminate.
    + destruct (unfold1_conv wfΣ hInj translated n P tu hu unf) as [[u' [hu' cu']]].
      pose proof (tu' := (cumul_typing wfΣ _ Conv _ _ _ cu').2).
      destruct (reduces _ _ _ _ _ _ _ ok tu' hu' computed) as [[o] fx].
      split; [|exact fx]. exact (sq (origin_before wfΣ (value_trans_chain wfΣ cu cu') o)).
    + injection computed as <-. split; [|exists n; exact fixed]. sq. exists u. exact (hu, cu).
  - destruct (singles Γ Γv u A w v' ok tu hu (ex_intro _ n fixed) computed) as [[o] fx].
    split; [|exact fx]. exact (sq (origin_before wfΣ cu o)).
Qed.

(** The value fast test ([fast_decode]): equal decodes are the erasures
    of two typed terms with the same erasure. *)
Lemma fast_sound {Γ t u T U vt vu}
  (left : typing Σ Γ t T) (right : typing Σ Γ u U)
  (mt : holds P Γ vt t) (mu : holds P Γ vu u) (fast : L.fast P vt vu = true) :
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  pose proof (e := L.fast_decode P #|Γ| vt vu fast).
  rw (holds_decode P mt) (holds_decode P mu) in e. injection e as same.
  refine (template_syntactic_sound wfΣ hInj hNorm hComparison guards compatible 0 Γ t u _ T U left right).
  rw same. apply template_syntax_equal_refl.
Qed.

(** η at a product type: the two sides applied to the fresh level, at the
    codomain applied to it. *)
Lemma eta_branch_sound n {Γ Γv U t u vU vt vu na dom cod w1 w2 c s r}
  (terms : LT (vcompare declarations universes oracle P n))
  (ok : vctx_ok P Γv Γ) (sortedU : typing Σ Γ U (tSort s))
  (relevance : Sort.is_sprop r = Sort.is_sprop s)
  (leftU : typing Σ Γ t U) (rightU : typing Σ Γ u U)
  (mU : holds P Γ vU U) (fixU : whnfd P vU) (viewU : L.view P vU = (HProd na dom cod, []))
  (mt : holds P Γ vt t) (mu : holds P Γ vu u)
  (ap1 : L.apply n P vt [L.fresh P #|Γv|] = Some w1)
  (ap2 : L.apply n P vu [L.fresh P #|Γv|] = Some w2)
  (apc : L.apply n P cod [L.fresh P #|Γv|] = Some c)
  (computed : vcompare declarations universes oracle P n (dom :: Γv) c r w1 w2 = Some true) :
  ∥ cumulSpec0 typing Σ Γ Conv t u U ∥.
Proof.
  pose proof (depth := proj1 (proj2 ok)). rw depth in ap1, ap2, apc.
  destruct (vprod_view wfΣ hInj translated P mU fixU viewU) as [sa [sb [A0 [B0 [-> [mdom mcod]]]]]].
  destruct (eta_apply wfΣ hInj translated n P sortedU leftU mt ap1) as [[e1 [me1 conv1]]].
  destruct (eta_apply wfΣ hInj translated n P sortedU rightU mu ap2) as [[e2 [me2 conv2]]].
  pose proof (codom := (inversion_tProd (wfΣ := wfΣ) sortedU).2).
  pose proof (wfc := typing_wf_local codom).
  destruct (closure_fresh1 wfΣ hInj translated n P mcod wfc codom apc) as [[B1 [mB1 convB]]].
  pose proof (sortedB1 := (cumul_typing wfΣ _ Conv _ _ _ convB).2).
  pose proof (e1B0 := (cumul_typing wfΣ _ Conv _ _ _ conv1).2).
  pose proof (e2B0 := (cumul_typing wfΣ _ Conv _ _ _ conv2).2).
  assert (e1B1 : typing Σ (Γ ,, vass na sa A0) e1 B1) by (eapply type_Cumul; eassumption).
  assert (e2B1 : typing Σ (Γ ,, vass na sa A0) e2 B1) by (eapply type_Cumul; eassumption).
  destruct (terms _ _ _ _ _ _ _ _ _ _ (vctx_ok_push wfΣ hInj translated P ok mdom wfc) sortedB1
    (eq_trans relevance (template_product_relevance wfΣ hInj sortedU)) e1B1 e2B1 mB1 me1 me2 computed)
    as [bodies].
  pose proof (eta := conv_chain wfΣ conv1 conv2 bodies).
  exact (eta_fun_conversion (sq wfΣ) (sq sortedU) (sq leftU) (sq rightU) (sq eta)).
Qed.

(** The record branch (part B, [vcompare_record_eta_sound]). *)
Definition record_eta_fact (n : nat) : Prop :=
  forall Γ Γv U s t u vU vt vu i u0 K md id cd args p1 p2,
  vctx_ok P Γv Γ -> typing Σ Γ U (tSort s) -> typing Σ Γ t U -> typing Σ Γ u U ->
  holds P Γ vU U -> whnfd P vU -> L.view P vU = (HInd i u0, K) ->
  holds P Γ vt t -> holds P Γ vu u ->
  template_inductive declarations i = Some (md, id) -> template_eta_record id = true ->
  nth_error id.(Ast.Env.ind_ctors) 0 = Some cd -> vsplit_args K = Some args ->
  vprojs P #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| vt = Some p1 ->
  vprojs P #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| vu = Some p2 ->
  vtelescope declarations universes oracle P n Γv [] (template_constructor_telescope i u0 md cd)
    (args ++ p1) (args ++ p2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u U ∥.

Theorem lv_compare_step n :
  LR n ->
  LT (vcompare declarations universes oracle P n) ->
  LN (veqappr declarations universes oracle P n) ->
  record_eta_fact n ->
  LT (vcompare declarations universes oracle P (S n)).
Proof.
  intros reduces terms eqapprs records Γ Γv A s r t u vA vt vu ok sorted relevance left right mA mt mu computed.
  simpl in computed.
  destruct (L.fast P vt vu) eqn:quick; [exact (fast_sound left right mt mu quick)|].
  destruct (Sort.is_sprop r) eqn:irrelevant.
  { sq. apply cumul_PI; [exact left|exact right|].
    exists s. split; [exact sorted|].
    destruct s; try discriminate relevance; reflexivity. }
  destruct (vreduce declarations universes oracle P n Γv true vA) as [vA'|] eqn:redA; [|discriminate].
  destruct (reduces _ _ _ _ _ _ _ ok sorted mA redA) as [[[U [mU convA]]] fixA].
  pose proof (sortedU := (cumul_typing wfΣ _ Conv _ _ _ convA).2).
  assert (leftU : typing Σ Γ t U) by (eapply type_Cumul; eassumption).
  assert (rightU : typing Σ Γ u U) by (eapply type_Cumul; eassumption).
  assert (atU : ∥ cumulSpec0 typing Σ Γ Conv t u U ∥ -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
  { intros [c]. exact (sq (conv_retarget (wfΣ := wfΣ) c left)). }
  assert (fallback : veqappr declarations universes oracle P n Γv vt vu = Some true ->
    ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
  { intro c. exact (eqapprs _ _ _ _ _ _ _ _ ok left right mt mu c). }
  destruct (L.view P vA') as [h K] eqn:viewA.
  destruct h; try exact (fallback computed).
  - (* product: η *)
    destruct K; [|exact (fallback computed)].
    destruct (L.apply n P vt [L.fresh P #|Γv|]) as [w1|] eqn:ap1; [|discriminate].
    destruct (L.apply n P vu [L.fresh P #|Γv|]) as [w2|] eqn:ap2; [|discriminate].
    destruct (L.apply n P cod [L.fresh P #|Γv|]) as [c|] eqn:apc; [|discriminate].
    apply atU.
    exact (eta_branch_sound n terms ok sortedU (eq_trans irrelevant relevance) leftU rightU mU fixA viewA
      mt mu ap1 ap2 apc computed).
  - (* inductive: record η *)
    destruct (template_inductive declarations i) as [[md id]|] eqn:found; [|discriminate].
    destruct (template_eta_record id) eqn:record; [|exact (fallback computed)].
    destruct (Ast.Env.ind_ctors id) as [|cd ctors] eqn:ctorsE; [discriminate|].
    assert (ctor : nth_error id.(Ast.Env.ind_ctors) 0 = Some cd) by now rw ctorsE.
    destruct (vsplit_args K) as [args|] eqn:split; [|discriminate].
    destruct (vprojs P #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| vt) as [p1|] eqn:pr1; [|discriminate].
    destruct (vprojs P #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| vu) as [p2|] eqn:pr2; [|discriminate].
    apply atU.
    exact (records _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok sortedU leftU rightU mU fixA viewA mt mu
      found record ctor split pr1 pr2 computed).
Qed.

Theorem lv_types_step n :
  LN (veqappr declarations universes oracle P n) ->
  LN (vtypes declarations universes oracle P (S n)).
Proof.
  intros eqapprs Γ Γv t u T U vt vu ok left right mt mu computed.
  simpl in computed.
  destruct (L.fast P vt vu) eqn:quick; [exact (fast_sound left right mt mu quick)|].
  exact (eqapprs _ _ _ _ _ _ _ _ ok left right mt mu computed).
Qed.

(** One accepted comparison after steps on each side. *)
Lemma accepted_after {Γ t t' u u' T U T'}
  (lt : cumulSpec0 typing Σ Γ Conv t t' T) (ru : cumulSpec0 typing Σ Γ Conv u u' U)
  (mid : ∥ cumulSpec0 typing Σ Γ Conv t' u' T' ∥) : ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof. destruct mid as [mid]. exact (sq (conv_chain wfΣ lt ru mid)). Qed.

Lemma refl_at {Γ t T} (typed : typing Σ Γ t T) : cumulSpec0 typing Σ Γ Conv t t T.
Proof. exact (cumul_Refl _ _ _ _ _ _ typed). Qed.

Theorem lv_eqappr_step n :
  LR n ->
  LW (veqwhnf declarations universes oracle P n) ->
  LN (veqappr declarations universes oracle P (S n)).
Proof.
  intros reduces eqwhnfs Γ Γv t u T U v1 v2 ok left right m1 m2 computed.
  simpl in computed.
  destruct (vreduce declarations universes oracle P n Γv false v1) as [w1|] eqn:r1; [|discriminate].
  destruct (vreduce declarations universes oracle P n Γv false v2) as [w2|] eqn:r2; [|discriminate].
  destruct (reduces _ _ _ _ _ _ _ ok left m1 r1) as [[[t1 [mt1 ct1]]] f1].
  destruct (reduces _ _ _ _ _ _ _ ok right m2 r2) as [[[u1 [mu1 cu1]]] f2].
  pose proof (lt1 := (cumul_typing wfΣ _ Conv _ _ _ ct1).2).
  pose proof (ru1 := (cumul_typing wfΣ _ Conv _ _ _ cu1).2).
  exact (accepted_after ct1 cu1 (eqwhnfs _ _ _ _ _ _ _ _ ok f1 f2 lt1 ru1 mt1 mu1 computed)).
Qed.

Theorem lv_eqwhnf_step n :
  LR n ->
  LW (veqwhnf declarations universes oracle P n) ->
  LV (vfinal declarations universes oracle P n) ->
  LV (vrigid declarations universes oracle P n) ->
  LV (vneutral declarations universes oracle P n) ->
  LW (veqwhnf declarations universes oracle P (S n)).
Proof.
  intros reduces eqwhnfs finals rigids neutrals Γ Γv t u T U w1 w2 ok f1 f2 left right m1 m2 computed.
  simpl in computed.
  assert (heads : vneutral declarations universes oracle P n Γv w1 w2 = Some true ->
      ∥ cumulSpec0 typing Σ Γ Conv t u T ∥).
  { exact (neutrals _ _ _ _ _ _ _ _ ok f1 f2 left right m1 m2). }
  (* one δ step on the left (resp. right), then the loop *)
  assert (left_ok : forall r,
      match L.unfold1 n P w1 with
      | Some (Some w1') => match vreduce declarations universes oracle P n Γv false w1' with
                    | Some w1'' => Some (veqwhnf declarations universes oracle P n Γv w1'' w2)
                    | None => None end
      | _ => None end = Some r -> r = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥).
  { intros r e ->.
    destruct (L.unfold1 n P w1) as [[w1'|]|] eqn:unf; try discriminate.
    destruct (vreduce declarations universes oracle P n Γv false w1') as [w1''|] eqn:red; [|discriminate].
    injection e as c.
    destruct (unfold1_conv wfΣ hInj translated n P left m1 unf) as [[t1 [mt1 ct1]]].
    pose proof (lt1 := (cumul_typing wfΣ _ Conv _ _ _ ct1).2).
    destruct (reduces _ _ _ _ _ _ _ ok lt1 mt1 red) as [[[t2 [mt2 ct2]]] fx].
    pose proof (lt2 := (cumul_typing wfΣ _ Conv _ _ _ ct2).2).
    exact (accepted_after (value_trans_chain wfΣ ct1 ct2) (refl_at right)
      (eqwhnfs _ _ _ _ _ _ _ _ ok fx f2 lt2 right mt2 m2 c)). }
  assert (right_ok : forall r,
      match L.unfold1 n P w2 with
      | Some (Some w2') => match vreduce declarations universes oracle P n Γv false w2' with
                    | Some w2'' => Some (veqwhnf declarations universes oracle P n Γv w1 w2'')
                    | None => None end
      | _ => None end = Some r -> r = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥).
  { intros r e ->.
    destruct (L.unfold1 n P w2) as [[w2'|]|] eqn:unf; try discriminate.
    destruct (vreduce declarations universes oracle P n Γv false w2') as [w2''|] eqn:red; [|discriminate].
    injection e as c.
    destruct (unfold1_conv wfΣ hInj translated n P right m2 unf) as [[u1 [mu1 cu1]]].
    pose proof (ru1 := (cumul_typing wfΣ _ Conv _ _ _ cu1).2).
    destruct (reduces _ _ _ _ _ _ _ ok ru1 mu1 red) as [[[u2 [mu2 cu2]]] fx].
    pose proof (ru2 := (cumul_typing wfΣ _ Conv _ _ _ cu2).2).
    exact (accepted_after (refl_at left) (value_trans_chain wfΣ cu1 cu2)
      (eqwhnfs _ _ _ _ _ _ _ _ ok f1 fx left ru2 m1 mu2 c)). }
  destruct (vflex (fst (L.view P w1))) as [k1|] eqn:fl1;
  destruct (vflex (fst (L.view P w2))) as [k2|] eqn:fl2.
  - (* two flex heads *)
    set (lres := match L.unfold1 n P w1 with
      | Some (Some w1') => match vreduce declarations universes oracle P n Γv false w1' with
                    | Some w1'' => Some (veqwhnf declarations universes oracle P n Γv w1'' w2)
                    | None => None end
      | _ => None end) in *.
    set (rres := match L.unfold1 n P w2 with
      | Some (Some w2') => match vreduce declarations universes oracle P n Γv false w2' with
                    | Some w2'' => Some (veqwhnf declarations universes oracle P n Γv w1 w2'')
                    | None => None end
      | _ => None end) in *.
    assert (unfold_one :
      match (if oracle k1 k2 then lres else rres) with
      | Some r => r
      | None => match (if oracle k1 k2 then rres else lres) with
        | Some r => r
        | None => vneutral declarations universes oracle P n Γv w1 w2
        end
      end = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥).
    { intro c. destruct (oracle k1 k2).
      - destruct lres as [r|] eqn:el; [exact (left_ok r eq_refl c)|].
        destruct rres as [r'|] eqn:er; [exact (right_ok r' eq_refl c)|exact (heads c)].
      - destruct rres as [r|] eqn:er; [exact (right_ok r eq_refl c)|].
        destruct lres as [r'|] eqn:el; [exact (left_ok r' eq_refl c)|exact (heads c)]. }
    destruct (vkey_eqb k1 k2).
    + destruct (vneutral declarations universes oracle P n Γv w1 w2) as [[]|] eqn:nt.
      * exact (heads eq_refl).
      * exact (unfold_one computed).
      * exact (unfold_one computed).
    + exact (unfold_one computed).
  - (* flex against rigid: full δ on the left *)
    destruct (vreduce declarations universes oracle P n Γv true w1) as [w1'|] eqn:full; [|discriminate].
    destruct (reduces _ _ _ _ _ _ _ ok left m1 full) as [[[t1 [mt1 ct1]]] fx].
    pose proof (lt1 := (cumul_typing wfΣ _ Conv _ _ _ ct1).2).
    exact (accepted_after ct1 (refl_at right) (finals _ _ _ _ _ _ _ _ ok fx f2 lt1 right mt1 m2 computed)).
  - destruct (vreduce declarations universes oracle P n Γv true w2) as [w2'|] eqn:full; [|discriminate].
    destruct (reduces _ _ _ _ _ _ _ ok right m2 full) as [[[u1 [mu1 cu1]]] fx].
    pose proof (ru1 := (cumul_typing wfΣ _ Conv _ _ _ cu1).2).
    exact (accepted_after (refl_at left) cu1 (finals _ _ _ _ _ _ _ _ ok f1 fx left ru1 m1 mu1 computed)).
  - exact (rigids _ _ _ _ _ _ _ _ ok f1 f2 left right m1 m2 computed).
Qed.

Theorem lv_final_step n :
  LV (vrigid declarations universes oracle P n) ->
  LV (vneutral declarations universes oracle P n) ->
  LV (vfinal declarations universes oracle P (S n)).
Proof.
  intros rigids neutrals Γ Γv t u T U w1 w2 ok f1 f2 left right m1 m2 computed.
  simpl in computed.
  destruct (vflex (fst (L.view P w1))), (vflex (fst (L.view P w2))); try discriminate computed.
  - exact (neutrals _ _ _ _ _ _ _ _ ok f1 f2 left right m1 m2 computed).
  - exact (rigids _ _ _ _ _ _ _ _ ok f1 f2 left right m1 m2 computed).
Qed.

(** The views of sorts. *)
Lemma vsort_view {Γ : context} {U v s}
  (meant : holds P Γ v U) (fixed : whnfd P v) (viewed : L.view P v = (HSort s, [])) : U = tSort s.
Proof.
  destruct fixed as [m fixed].
  destruct (L.view_means env _ _ _ _ _ _ _ meant fixed viewed) as [x [head frames]].
  cbn [L.decode_frames] in frames. injection frames as ->.
  cbn [L.decode_head] in head. injection head as shape.
  exact (template_trans_sort_inv _ _ (eq_sym shape)).
Qed.

Theorem lv_rigid_step n :
  LN (vtypes declarations universes oracle P n) ->
  LV (vneutral declarations universes oracle P n) ->
  LV (vrigid declarations universes oracle P (S n)).
Proof.
  intros types neutrals Γ Γv t u T U w1 w2 ok f1 f2 left right m1 m2 computed.
  simpl in computed.
  assert (fallback : vneutral declarations universes oracle P n Γv w1 w2 = Some true ->
    ∥ cumulSpec0 typing Σ Γ Conv t u T ∥).
  { intro c. exact (neutrals _ _ _ _ _ _ _ _ ok f1 f2 left right m1 m2 c). }
  destruct (L.view P w1) as [h1 K1] eqn:view1, (L.view P w2) as [h2 K2] eqn:view2.
  destruct h1; try exact (fallback computed); destruct K1; try exact (fallback computed);
  destruct h2; try exact (fallback computed); destruct K2; try exact (fallback computed).
  - (* sorts *)
    rw (vsort_view m1 f1 view1) in left |- *. rw (vsort_view m2 f2 view2) in right |- *.
    exact (template_compare_ready_sorts wfΣ left right computed).
  - (* products *)
    destruct (vprod_view wfΣ hInj translated P m1 f1 view1) as [sa [sb [A [B [-> [mA mB]]]]]].
    destruct (vprod_view wfΣ hInj translated P m2 f2 view2) as [sc [sd [C [D [-> [mC mD]]]]]].
    destruct (eqb na.(binder_relevance) na0.(binder_relevance)) eqn:names; [|discriminate].
    apply ReflectEq.eqb_eq in names.
    destruct (vtypes declarations universes oracle P n Γv dom dom0) as [[]|] eqn:checked_domain;
      try discriminate.
    cbn [template_and] in computed.
    pose proof (inv_left := inversion_tProd (wfΣ := wfΣ) left).
    pose proof (inv_right := inversion_tProd (wfΣ := wfΣ) right).
    pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
    pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
    destruct (types _ _ _ _ _ _ _ _ ok domain_left domain_right mA mC checked_domain) as [domains].
    pose proof (domain_sorts := sort_of_type_unique wfΣ hNorm hInj
      (cumul_typing wfΣ _ Conv _ _ _ domains).2 domain_right).
    pose proof (depth := proj1 (proj2 ok)). rw depth in computed.
    destruct (L.apply n P cod [L.fresh P #|Γ|]) as [c1|] eqn:ap1; [|discriminate].
    destruct (L.apply n P cod0 [L.fresh P #|Γ|]) as [c2|] eqn:ap2; [|discriminate].
    pose proof (wfl := typing_wf_local inv_left.2).
    destruct (closure_fresh1 wfΣ hInj translated n P mB wfl inv_left.2 ap1) as [[B' [mB' cB]]].
    (* the right codomain is entered under its own binder, then moved under
       the left one ([holds_conv_ctx], context conversion) *)
    pose proof (wfr := typing_wf_local inv_right.2).
    destruct (closure_fresh1 wfΣ hInj translated n P mD wfr inv_right.2 ap2) as [[D' [mD0 cD0]]].
    assert (cc : PCUICContextConversionTyp.conv_ctx Σ (Γ ,, vass na sa A) (Γ ,, vass na0 sc C)).
    { exact (reconstruction_context_assumption wfΣ
        (PCUICContextConversionTyp.cumul_ctx_pb_refl (typing_wf_local left)) names domain_sorts domains). }
    pose proof (cD := PCUICContextConversionTyp.context_conversion_cumulSpec0 (wfΣ := wfΣ) cc wfl cD0).
    pose proof (mD' := L.holds_conv_ctx env P _ _ c2 D' mD0
      (L.ctx_ok_push P Γ na sa A (proj1 ok)) wfl cc).
    pose proof (lB := (cumul_typing wfΣ _ Conv _ _ _ cB).2).
    pose proof (rD := (cumul_typing wfΣ _ Conv _ _ _ cD).2).
    destruct (types _ _ _ _ _ _ _ _ (vctx_ok_push wfΣ hInj translated P ok mA wfl) lB rD mB' mD' computed) as [codoms].
    pose proof (converted_codom := conv_chain wfΣ cB cD codoms).
    apply (proj2 (template_products_conversion_iff wfΣ hInj hNorm left right)).
    split; [exact names|]. split; [exact (sq domains)|].
    exact (sq converted_codom).
Qed.
End A.
End ValueDriverSoundA.
