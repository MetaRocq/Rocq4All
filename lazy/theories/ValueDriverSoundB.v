(* Distributed under the terms of the MIT license. *)
(** * WP-V4 (part B): the telescope walk, record η, and the inductive and
    constructor heads of the neutral comparison, on values. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionComparison TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionPositive TemplateConversionWorkerPositive
  TemplateConversionCaseTelescope TemplateConversionRecordTelescope
  TemplateConversionEnvironment TemplateConversionProjection TemplateConversionGlobalPositive
  TemplateConversionSpine TemplateConversionContexts.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundB (L : VALUE_ENGINE).
Module Import D := ValueDriverSound L.

Section B.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation vctx_ok := (@vctx_ok cf Σ declarations).
Local Abbreviation holds := (@L.holds cf Σ declarations).
Local Abbreviation holds_clos := (@L.holds_clos cf Σ declarations).

(** Every argument of a telescope instance is typed. *)
Lemma ctx_inst_typed {Γ args Δ} (inst : ctx_inst (typing Σ) Γ args Δ) :
  forall a, In a args -> exists B, ∥ typing Σ Γ a B ∥.
Proof.
  induction inst as [|na s0 t0 i inst' Δ' ht rest ih|na s0 b t0 inst' Δ' rest ih]; intros a ina.
  - destruct ina.
  - destruct ina as [<-|ina]; [exists t0; exact (sq ht)|exact (ih a ina)].
  - exact (ih a ina).
Qed.

(** Values whose decodes are typed terms, each held as the view's child. *)
Lemma decodes_holds Γ vs ts
  (typed : forall a, In a ts -> exists B, ∥ typing Σ Γ a B ∥)
  (child : forall w s B, In w vs -> L.decode P #|Γ| w = Some (trans s) -> typing Σ Γ s B -> holds P Γ w s) :
  L.decodes P #|Γ| vs = Some (map trans ts) -> Forall2 (fun v t => holds P Γ v t) vs ts.
Proof.
  unfold L.decodes. induction vs as [|v vs ih] in ts, typed, child |- *; cbn [monad_map].
  - destruct ts; [constructor|discriminate].
  - destruct (L.decode P #|Γ| v) as [a|] eqn:dv; [|discriminate].
    destruct (monad_map (L.decode P #|Γ|) vs) as [l|] eqn:dvs; [|discriminate].
    destruct ts as [|t0 ts]; [discriminate|]. cbn [map]. intros [= ha hl].
    constructor.
    + destruct (typed t0 ltac:(now left)) as [B [hB]].
      apply (child v t0 B); [now left|now rw dv ha|exact hB].
    + apply ih.
      * intros a' ina. exact (typed a' ltac:(now right)).
      * intros w s0 B inw. exact (child w s0 B ltac:(now right)).
      * now rw hl.
Qed.

Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Lemma vtelescope_nil n Γv vals xs ys :
  vtelescope declarations universes oracle P (S n) Γv vals [] xs ys =
  match xs, ys with [], [] => Some true | _, _ => Some false end.
Proof. reflexivity. Qed.

Lemma vtelescope_cons n Γv vals d tel xs ys :
  vtelescope declarations universes oracle P (S n) Γv vals (d :: tel) xs ys =
  match d.(TemplateBasicAst.decl_body) with
  | Some b => let* bv := L.inject P #|Γv| vals b in
    vtelescope declarations universes oracle P n Γv (bv :: vals) tel xs ys
  | None =>
    match xs, ys with
    | x :: xs, y :: ys =>
      let* ty := L.inject P #|Γv| vals d.(TemplateBasicAst.decl_type) in
      template_and (vcompare declarations universes oracle P n Γv ty
        (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance)) x y)
        (fun _ => vtelescope declarations universes oracle P n Γv (x :: vals) tel xs ys)
    | _, _ => Some false
    end
  end.
Proof. reflexivity. Qed.

(** B1.  [template_compare_prefix_sound], one budget at a time. *)
Theorem lv_telescope_step n :
  @lv_terms cf Σ declarations P (vcompare declarations universes oracle P n) ->
  @lv_telescope cf Σ declarations oracle P n ->
  @lv_telescope cf Σ declarations oracle P (S n).
Proof.
  intros terms tail Γ Γv tel Δ s s' args args' vals xs ys ok hsub hwf hleft hright hvals hxs hys computed.
  pose proof (same := proj1 (proj2 ok)). pose proof (cok := proj1 ok).
  destruct tel as [|decl tel].
  - cbn [trans_local map] in computed. rw vtelescope_nil in computed.
    destruct xs, ys; try discriminate computed.
    inversion hxs. inversion hys. subst.
    exact (cumul_ctx_inst_done hleft hright).
  - pose proof (hleftc := ctx_inst_cons_move hleft).
    pose proof (hrightc := ctx_inst_cons_move hright).
    destruct decl as [na [body|] T sd].
    + cbn [trans_local map] in computed. rw vtelescope_cons in computed.
      cbn [trans_local map trans_decl option_map TemplateBasicAst.decl_body vdef decl_body] in computed.
      destruct (L.inject P #|Γv| vals (trans body)) as [bv|] eqn:inj; [|discriminate computed].
      rw same in inj.
      destruct (prefix_let_sides (sq wfΣ) hsub (prefix_head_let hwf)) as [[hbody _]].
      pose proof (meaning := L.inject_holds env P Γ vals s body _ bv cok hvals hbody inj).
      pose proof (rest := tail Γ Γv tel (Δ ,, vdef na sd body T) (subst0 s body :: s) (subst0 s' body :: s')
        args args' (bv :: vals) xs ys ok
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_def_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_def_tail hrightc))
        (Forall2_cons _ _ meaning hvals) hxs hys computed).
      apply cumul_ctx_inst_cons_move.
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_def _ _ na sd (subst s 0 body) (subst s 0 T) _ _ _ r)).
    + destruct xs as [|x xs]; [cbn in computed; discriminate computed|].
      destruct ys as [|y ys]; [cbn in computed; discriminate computed|].
      inversion hxs as [|? a ? args0 hx hxs']; subst.
      inversion hys as [|? a' ? args0' hy hys']; subst.
      cbn [trans_local map] in computed. rw vtelescope_cons in computed.
      cbn [trans_local map trans_decl option_map TemplateBasicAst.decl_body
        TemplateBasicAst.decl_type TemplateBasicAst.decl_name vass decl_body decl_type decl_name] in computed.
      destruct (L.inject P #|Γv| vals (trans T)) as [ty|] eqn:inj; [|discriminate computed].
      rw same in inj.
      unfold template_and in computed.
      destruct (vcompare declarations universes oracle P n Γv ty (template_relevance_sort na.(binder_relevance)) x y) as [[]|] eqn:head_test; try discriminate computed.
      destruct hwf as [hw].
      pose proof (hT := prefix_head_sorted (sq hw)).
      destruct (prefix_left_sorting (sq wfΣ) hsub hT) as [sorted0].
      pose proof (meaning := L.inject_holds env P Γ vals s T _ ty cok hvals sorted0 inj).
      pose proof (ha := ctx_inst_ass_head hleftc).
      pose proof (ha' := prefix_right_head (sq wfΣ) hsub hT (ctx_inst_ass_head hrightc)).
      destruct (prefix_left_sorting (sq wfΣ) hsub hT) as [sorted].
      destruct ha as [ha0], ha' as [ha'0].
      destruct (terms _ _ _ _ _ _ _ _ _ _ ok sorted (prefix_head_relevance hw) ha0 ha'0
        meaning hx hy head_test) as [conv].
      pose proof (rest := tail Γ Γv tel (Δ ,, vass na sd T) (a :: s) (a' :: s') args0 args0'
        (x :: vals) xs ys ok
        (prefix_extend hsub (sq ha0) (ctx_inst_ass_head hrightc) (sq conv)) (prefix_tail_wf (sq hw))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hrightc))
        (Forall2_cons _ _ hx hvals) hxs' hys' computed).
      apply cumul_ctx_inst_cons_move.
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_ass _ _ na sd (subst s 0 T) a a' _ _ _ (conv, (ha0, ha'0)) r)).
Qed.

(** The arguments of a saturated global head: the view's single
    application frame (or none) decodes to the node's arguments, and its
    values are children of the view. *)
Lemma view_split_args Γ w t h K a x :
  holds P Γ w t -> whnfd P w -> L.view P w = (h, K) -> L.decode_head P #|Γ| h = Some x ->
  vsplit_args K = Some a ->
  exists as', L.decodes P #|Γ| a = Some as' /\ trans t = Ast.mkApps x as'.
Proof.
  intros held [m wh] vw hx split.
  destruct (L.view_means m P Γ t w h K held wh vw) as [x' [hx' hK]].
  rw hx in hx'. injection hx' as <-.
  destruct K as [|[] [|F' K]]; cbn [vsplit_args] in split; try discriminate split.
  - injection split as <-. cbn in hK. injection hK as <-. exists []. split; reflexivity.
  - injection split as <-.
    cbn [L.decode_frames L.decode_frame] in hK.
    destruct (L.decodes P #|Γ| args) as [as'|] eqn:das; cbn in hK; [|discriminate hK].
    injection hK as <-. exists as'. split; reflexivity.
Qed.

Lemma split_args_children Γ w t h K a :
  holds P Γ w t -> whnfd P w -> L.view P w = (h, K) -> head_values h = [] -> vsplit_args K = Some a ->
  forall v s B, In v a -> L.decode P #|Γ| v = Some (trans s) -> typing Σ Γ s B -> holds P Γ v s.
Proof.
  intros held [m wh] vw nohead split v s B inv dv hB.
  destruct (L.view_holds env m P Γ w t h K held wh vw) as [vals _].
  apply (vals v s B); [|exact dv|exact hB].
  rw nohead. cbn [app].
  destruct K as [|[] [|F' K]]; cbn [vsplit_args] in split; try discriminate split.
  - injection split as <-. destruct inv.
  - injection split as <-. cbn. now rw app_nil_r.
Qed.

(** [vnorm] keeps the frames' values. *)
Lemma frame_values_vnorm (K : list (vframe L.value)) :
  concat (map frame_values (vnorm K)) = concat (map frame_values K).
Proof.
  induction K as [|F K ih]; [reflexivity|].
  destruct F as [xs| | |].
  2,3,4: change (vnorm (?F :: K)) with (F :: vnorm K); cbn [map concat]; now rw ih.
  change (vnorm (FApp xs :: K)) with
    (match vnorm K with FApp ys :: K' => FApp (xs ++ ys) :: K' | K' => FApp xs :: K' end).
  cbn [map concat frame_values]. rw -ih.
  destruct (vnorm K) as [|[ys| | |] K']; cbn [map concat frame_values]; rw ?app_nil_r ?app_assoc; reflexivity.
Qed.

(** The same through [vnorm], as [vneutral] splits the frames. *)
Lemma view_split_args_vnorm Γ w t h K a x :
  holds P Γ w t -> whnfd P w -> L.view P w = (h, K) -> L.decode_head P #|Γ| h = Some x ->
  vsplit_args (vnorm K) = Some a ->
  exists as', L.decodes P #|Γ| a = Some as' /\ trans t = Ast.mkApps x as'.
Proof.
  intros held [m wh] vw hx split.
  destruct (L.view_means m P Γ t w h K held wh vw) as [x' [hx' hK]].
  rw hx in hx'. injection hx' as <-.
  rw -decode_frames_vnorm in hK.
  destruct (vnorm K) as [|[] [|F' K']]; cbn [vsplit_args] in split; try discriminate split.
  - injection split as <-. cbn in hK. injection hK as <-. exists []. split; reflexivity.
  - injection split as <-.
    cbn [L.decode_frames L.decode_frame] in hK.
    destruct (L.decodes P #|Γ| args) as [as'|] eqn:das; cbn in hK; [|discriminate hK].
    injection hK as <-. exists as'. split; reflexivity.
Qed.

Lemma split_args_children_vnorm Γ w t h K a :
  holds P Γ w t -> whnfd P w -> L.view P w = (h, K) -> head_values h = [] -> vsplit_args (vnorm K) = Some a ->
  forall v s B, In v a -> L.decode P #|Γ| v = Some (trans s) -> typing Σ Γ s B -> holds P Γ v s.
Proof.
  intros held [m wh] vw nohead split v s B inv dv hB.
  destruct (L.view_holds env m P Γ w t h K held wh vw) as [vals _].
  apply (vals v s B); [|exact dv|exact hB].
  rw nohead -frame_values_vnorm. cbn [app].
  destruct (vnorm K) as [|[] [|F' K']]; cbn [vsplit_args] in split; try discriminate split.
  - injection split as <-. destruct inv.
  - injection split as <-. cbn. now rw app_nil_r.
Qed.

(** The projections of a record value ([vprojs]) hold the record's
    projections ([record_projections]), when these are typed. *)
Lemma vprojs_holds_rec Γ i npars u0 pars t v (projs : list projection_body) start ps :
  holds P Γ v t ->
  (forall a, In a (mapi_rec (fun k pd => tProj (mkProjection i npars k) u0 pars
      (subst_instance u0 pd.(proj_sort)) t) projs start) -> exists B, ∥ typing Σ Γ a B ∥) ->
  monad_map (fun k => L.inject P #|Γ| [v] (Ast.tProj (mkProjection i npars k) (Ast.tRel 0)))
    (seq start #|projs|) = Some ps ->
  Forall2 (fun v t => holds P Γ v t) ps
    (mapi_rec (fun k pd => tProj (mkProjection i npars k) u0 pars (subst_instance u0 pd.(proj_sort)) t)
      projs start).
Proof.
  intro held. induction projs as [|pd projs ih] in start, ps |- *; cbn [length seq monad_map mapi_rec];
    intro typed.
  - intros [= <-]. constructor.
  - destruct (L.inject P #|Γ| [v] _) as [w|] eqn:inj; [|discriminate].
    destruct (monad_map _ (seq (S start) #|projs|)) as [rest|] eqn:more; [|discriminate].
    intros [= <-]. constructor.
    2:{ apply (ih _ _); [|exact more]. intros a' ina. exact (typed a' ltac:(now right)). }
    assert (erased : trans (tProj (mkProjection i npars start) u0 (map (lift0 1) pars)
      (subst_instance u0 pd.(proj_sort)) (tRel 0)) = Ast.tProj (mkProjection i npars start) (Ast.tRel 0))
      by reflexivity.
    rw -erased in inj.
    assert (inst : subst0 [t] (tProj (mkProjection i npars start) u0 (map (lift0 1) pars)
      (subst_instance u0 pd.(proj_sort)) (tRel 0)) =
      tProj (mkProjection i npars start) u0 pars (subst_instance u0 pd.(proj_sort)) t).
    { cbn [subst]. rw map_map.
      rw (map_ext (fun x => subst [t] 0 (lift0 1 x)) (fun x => x)).
      { intro x. exact (simpl_subst_k [t] x 0 1 eq_refl). }
      rw map_id. change (0 - 0)%nat with 0%nat. cbn [nth_error]. now rw lift0_id. }
    destruct (typed _ ltac:(now left)) as [B [hB]].
    rw -inst in hB.
    pose proof (meaning := L.inject_holds env P Γ [v] [t] _ B w (L.holds_ctx P Γ v t held)
      (Forall2_cons _ _ held (Forall2_nil _)) hB inj).
    now rw inst in meaning.
Qed.

Lemma vprojs_holds Γ i md id u0 pars t v ps :
  holds P Γ v t ->
  (forall a, In a (PCUICCumulativitySpec.record_projections i md id u0 pars t) -> exists B, ∥ typing Σ Γ a B ∥) ->
  vprojs P #|Γ| i md.(ind_npars) #|id.(ind_projs)| v = Some ps ->
  Forall2 (fun v t => holds P Γ v t) ps (PCUICCumulativitySpec.record_projections i md id u0 pars t).
Proof. intros held typed computed. exact (vprojs_holds_rec Γ i _ u0 pars t v _ 0 ps held typed computed). Qed.

(** B2.  Record η at a record type: the parameters and the two sides'
    projections walk the constructor's telescope
    ([template_record_walk_sound] on values). *)
Theorem vcompare_record_eta_sound n :
  @lv_telescope cf Σ declarations oracle P n ->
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
Proof.
  intros tele Γ Γv U s t u vU vt vu i u0 K md id cd args p1 p2 ok sorted left right mU whU viewU mt mu
    lookup raw_record ctor split projs1 projs2 computed.
  pose proof (same := proj1 (proj2 ok)).
  destruct (view_split_args _ _ _ _ _ _ (Ast.tInd i u0) mU whU viewU eq_refl split) as [as' [das erased]].
  assert (decomposed : AstUtils.decompose_app (trans U) = (Ast.tInd i u0, as')).
  { rw erased. apply AstUtils.decompose_app_mkApps. reflexivity. }
  destruct (template_trans_inductive_inv wfΣ hInj sorted decomposed) as [args_t [shape mapped]].
  subst U. rw -mapped in das.
  destruct (inversion_tInd sorted) as [md' [id' [context [declared [instance walk]]]]].
  pose proof (hargs := decodes_holds Γ args args_t (ctx_inst_typed walk)
    (split_args_children _ _ _ _ _ _ mU whU viewU eq_refl split) das).
  destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup']]].
  rw lookup' in lookup. injection lookup as <- <-.
  pose proof (record := eq_trans (eq_sym (template_translated_eta_record _ _ _ _ _ _ body)) raw_record).
  destruct (eta_record_inv record) as [cd' [constructors [indices rest]]].
  assert (constructor : declared_constructor Σ (i, 0) md' id' cd').
  { split; [exact declared|now rw constructors]. }
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) constructors in ctor.
  cbn [map nth_error] in ctor. injection ctor as <-.
  rw (template_constructor_telescope_trans (Σ := Σ) i md' cd' rawmd u0 block
    (annotated_scrutinee_instance (proj1 constructor) left)) in computed.
  rw same (template_translated_npars _ _ _ block)
    (template_translated_projections _ _ _ _ _ _ body) length_map in projs1.
  rw same (template_translated_npars _ _ _ block)
    (template_translated_projections _ _ _ _ _ _ body) length_map in projs2.
  destruct (record_eta_walk (sq wfΣ) constructor record (sq left)) as [walk1].
  destruct (record_eta_walk (sq wfΣ) constructor record (sq right)) as [walk2].
  pose proof (hp1 := vprojs_holds Γ i md' id' u0 args_t t vt p1 mt
    (fun a ina => ctx_inst_typed walk1 a (in_or_app _ _ _ (or_intror ina))) projs1).
  pose proof (hp2 := vprojs_holds Γ i md' id' u0 args_t u vu p2 mu
    (fun a ina => ctx_inst_typed walk2 a (in_or_app _ _ _ (or_intror ina))) projs2).
  apply (record_eta_conversion_walk (sq wfΣ) constructor record (sq left) (sq right)).
  apply cumul_ctx_inst_empty_move.
  exact (tele Γ Γv (List.rev (cstr_telescope i md' cd' u0)) [] [] [] _ _ [] _ _ ok conv_subslet2_empty
    (record_eta_telescope_wf (sq wfΣ) constructor (sq left))
    (ctx_inst_empty_move (sq walk1)) (ctx_inst_empty_move (sq walk2))
    (Forall2_nil _) (Forall2_app hargs hp1) (Forall2_app hargs hp2) computed).
Qed.

(** B3.  Inductive and constructor heads in the neutral comparison: their
    arguments walk the declared telescope at the left instance, then
    [cumul_Ind] / [cumul_Construct]
    ([template_level_inductive_arguments_accepts] and
    [template_level_constructor_arguments_accepts] on values). *)
Theorem vneutral_ind_sound n :
  @lv_telescope cf Σ declarations oracle P n ->
  forall Γ Γv t u T U w1 w2 i u1 u2 K1 K2 md id a1 a2,
  vctx_ok P Γv Γ -> whnfd P w1 -> whnfd P w2 -> typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HInd i u1, K1) -> L.view P w2 = (HInd i u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_inductive declarations i = Some (md, id) ->
  vsplit_args (vnorm K1) = Some a1 -> vsplit_args (vnorm K2) = Some a2 ->
  vtelescope declarations universes oracle P n Γv [] (template_inductive_telescope u1 md id) a1 a2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros tele Γ Γv t u T U w1 w2 i u1 u2 K1 K2 md id a1 a2 ok wh1 wh2 left right m1 m2 view1 view2
    compared lookup split1 split2 computed.
  destruct (view_split_args_vnorm _ _ _ _ _ _ (Ast.tInd i u1) m1 wh1 view1 eq_refl split1) as [as1 [das1 erased1]].
  destruct (view_split_args_vnorm _ _ _ _ _ _ (Ast.tInd i u2) m2 wh2 view2 eq_refl split2) as [as2 [das2 erased2]].
  assert (decomposed1 : AstUtils.decompose_app (trans t) = (Ast.tInd i u1, as1)).
  { rw erased1. apply AstUtils.decompose_app_mkApps. reflexivity. }
  assert (decomposed2 : AstUtils.decompose_app (trans u) = (Ast.tInd i u2, as2)).
  { rw erased2. apply AstUtils.decompose_app_mkApps. reflexivity. }
  destruct (template_trans_inductive_inv wfΣ hInj left decomposed1) as [args1 [-> mapped1]].
  destruct (template_trans_inductive_inv wfΣ hInj right decomposed2) as [args2 [-> mapped2]].
  rw -mapped1 in das1. rw -mapped2 in das2.
  destruct (inversion_tInd left) as [md' [id' [context [declared [cu left_args]]]]].
  destruct (inversion_tInd right) as [md0 [id0 [context' [declared1 [cv right_args]]]]].
  pose proof (hargs1 := decodes_holds Γ a1 args1 (ctx_inst_typed left_args)
    (split_args_children_vnorm _ _ _ _ _ _ m1 wh1 view1 eq_refl split1) das1).
  pose proof (hargs2 := decodes_holds Γ a2 args2 (ctx_inst_typed right_args)
    (split_args_children_vnorm _ _ _ _ _ _ m2 wh2 view2 eq_refl split2) das2).
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> ->].
  pose proof (instances := template_constraint_instance_accepts u1 u2 compared).
  assert (back : cmp_universe_instance (compare_universe Σ Conv) u2 u1) by (now symmetry).
  assert (right_at_left : ctx_inst (typing Σ) Γ args2 (List.rev (ind_telescope md' id' u1))).
  { unfold ind_telescope in right_args |- *.
    exact (ctx_inst_instances (conv_boundary_ind_lookup (wfΣ := wfΣ) declared) cv cu back context
      (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) right_args). }
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared cu) as [telescope_wf sort_wf].
  assert (wf_tel : ∥ wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope md' id' u1))) ∥).
  { rw List.rev_involutive. exact (sq telescope_wf). }
  destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup']]].
  rw lookup' in lookup. injection lookup as <- <-.
  rw (template_inductive_telescope_trans _ _ _ _ _ u1 block body) in computed.
  destruct (cumul_ctx_inst_empty_move
    (tele Γ Γv (List.rev (ind_telescope md' id' u1)) [] [] [] args1 args2 [] a1 a2 ok conv_subslet2_empty
      wf_tel (ctx_inst_empty_move (sq left_args)) (ctx_inst_empty_move (sq right_at_left))
      (Forall2_nil _) hargs1 hargs2 computed)) as [walked].
  sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
  eapply cumul_Ind; try eassumption.
  exact (cumul_ctx_inst_impl walked (fun _ _ _ d => d.1)).
Qed.

Theorem vneutral_construct_sound n :
  @lv_telescope cf Σ declarations oracle P n ->
  forall Γ Γv t u T U w1 w2 i k u1 u2 K1 K2 md cd a1 a2,
  vctx_ok P Γv Γ -> whnfd P w1 -> whnfd P w2 -> typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HConstruct i k u1, K1) -> L.view P w2 = (HConstruct i k u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_constructor declarations i k = Some (md, cd) ->
  vsplit_args (vnorm K1) = Some a1 -> vsplit_args (vnorm K2) = Some a2 ->
  vtelescope declarations universes oracle P n Γv [] (template_constructor_telescope i u1 md cd) a1 a2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros tele Γ Γv t u T U w1 w2 i k u1 u2 K1 K2 md cd a1 a2 ok wh1 wh2 left right m1 m2 view1 view2
    compared lookup split1 split2 computed.
  destruct (view_split_args_vnorm _ _ _ _ _ _ (Ast.tConstruct i k u1) m1 wh1 view1 eq_refl split1) as [as1 [das1 erased1]].
  destruct (view_split_args_vnorm _ _ _ _ _ _ (Ast.tConstruct i k u2) m2 wh2 view2 eq_refl split2) as [as2 [das2 erased2]].
  assert (decomposed1 : AstUtils.decompose_app (trans t) = (Ast.tConstruct i k u1, as1)).
  { rw erased1. apply AstUtils.decompose_app_mkApps. reflexivity. }
  assert (decomposed2 : AstUtils.decompose_app (trans u) = (Ast.tConstruct i k u2, as2)).
  { rw erased2. apply AstUtils.decompose_app_mkApps. reflexivity. }
  destruct (template_trans_constructor_inv wfΣ hInj left decomposed1) as [args1 [-> mapped1]].
  destruct (template_trans_constructor_inv wfΣ hInj right decomposed2) as [args2 [-> mapped2]].
  rw -mapped1 in das1. rw -mapped2 in das2.
  destruct (inversion_tConstruct left) as [md' [id' [cd' [context [declared [cu left_args]]]]]].
  destruct (inversion_tConstruct right) as [md0 [id0 [cd0 [context' [declared1 [cv right_args]]]]]].
  pose proof (hargs1 := decodes_holds Γ a1 args1 (ctx_inst_typed left_args)
    (split_args_children_vnorm _ _ _ _ _ _ m1 wh1 view1 eq_refl split1) das1).
  pose proof (hargs2 := decodes_holds Γ a2 args2 (ctx_inst_typed right_args)
    (split_args_children_vnorm _ _ _ _ _ _ m2 wh2 view2 eq_refl split2) das2).
  destruct (declared_constructor_inj
    (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
    (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> [-> <-]].
  pose proof (instances := template_constraint_instance_accepts u1 u2 compared).
  assert (back : cmp_universe_instance (compare_universe Σ Conv) u2 u1) by (now symmetry).
  pose proof (right_at_left := ComputationalSoundness.constructor_telescope_at_compared_instance wfΣ
    declared right cu back).
  pose proof (telescope_wf := conv_boundary_cstr_telescope (wfΣ := wfΣ) context declared cu).
  assert (wf_tel : ∥ wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (cstr_telescope i md' cd' u1))) ∥).
  { rw List.rev_involutive. exact (sq telescope_wf). }
  destruct (template_declared_constructor wfΣ translated declared) as [rawmd [block lookup']].
  rw lookup' in lookup. injection lookup as <- <-.
  rw (template_constructor_telescope_trans (Σ := Σ) i md' cd' rawmd u1 block cu) in computed.
  destruct (cumul_ctx_inst_empty_move
    (tele Γ Γv (List.rev (cstr_telescope i md' cd' u1)) [] [] [] args1 args2 [] a1 a2 ok conv_subslet2_empty
      wf_tel (ctx_inst_empty_move (sq left_args)) (ctx_inst_empty_move (sq right_at_left))
      (Forall2_nil _) hargs1 hargs2 computed)) as [walked].
  sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
  eapply cumul_Construct; try eassumption.
  exact (cumul_ctx_inst_impl walked (fun _ _ _ d => d.1)).
Qed.

(** ** Recursive blocks *)

Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).

(** *** Syntactic inversions (as part C's, on the fixpoint heads) *)

Lemma b_rigid_spine_mkApps y as0 : rigid_spine y -> rigid_spine (Ast.mkApps y as0).
Proof. intros [g [l [r ->]]]. exists g, (l ++ as0). split; [exact r|]. now rw AstUtils.mkApps_app. Qed.

Lemma b_rigid_spine_head g : rigid_head g -> rigid_spine g.
Proof. intro r. exists g, []. now split. Qed.

Lemma b_map_app_inv {A B} (f : A -> B) (zs : list A) l1 l2 :
  map f zs = l1 ++ l2 -> exists za zb, zs = za ++ zb /\ map f za = l1 /\ map f zb = l2.
Proof.
  induction l1 as [|t l1 ih] in zs |- *; cbn.
  - intro e. exists [], zs. now split.
  - destruct zs as [|z zs]; cbn; [discriminate|]. intros [= e rest].
    destruct (ih _ rest) as [za [zb [-> [ea eb]]]].
    exists (z :: za), zb. cbn. rw ea e. now split.
Qed.

Lemma b_rigid_inv g t as0 :
  rigid_head g -> trans t = Ast.mkApps g as0 ->
  ∑ h zs, (t = mkApps h zs) × ((trans h = g) × (map (fun a => trans a.(aa_arg)) zs = as0)).
Proof.
  intros r e.
  destruct (decompose_app t) as [hd zs] eqn:da.
  pose proof (notapp := decompose_app_notApp _ _ _ da).
  apply decompose_app_inv in da. subst t.
  rw trans_mkApps in e.
  assert (hh : ~~ Ast.isApp g) by (destruct g; try contradiction; reflexivity).
  pose proof (dh := f_equal AstUtils.decompose_app e).
  rw (AstUtils.decompose_app_mkApps _ _ hh) in dh.
  destruct hd; try discriminate notapp; cbn [trans] in dh.
  all: try (rw AstUtils.mkApps_app AstUtils.decompose_app_mkApps in dh; [reflexivity|];
    injection dh as eg _; subst g; cbn in r; contradiction).
  all: try (rw AstUtils.decompose_app_mkApps in dh; [reflexivity|];
    injection dh as eh ea; eexists _, zs; split; [reflexivity|split; [exact eh|exact ea]]).
  all: destruct prim as [tag model]; destruct model; cbn [trans trans_prim projT2] in dh.
  all: rw AstUtils.decompose_app_mkApps in dh; [reflexivity|].
  all: injection dh as eh ea; eexists _, zs; split; [reflexivity|split; [exact eh|exact ea]].
Qed.

Lemma b_app_inv y t as0 :
  rigid_spine y -> trans t = Ast.mkApps y as0 ->
  exists x zs, t = mkApps x zs /\ trans x = y /\ map (fun a => trans a.(aa_arg)) zs = as0.
Proof.
  intros [g [l [r ->]]] e. rw AstUtils.mkApps_app in e.
  destruct (b_rigid_inv g t (l ++ as0) r e) as [h [zs [-> [eh ea]]]].
  destruct (b_map_app_inv _ zs l as0 ea) as [za [zb [-> [ea1 ea2]]]].
  exists (mkApps h za), zb. split; [now rw mkApps_app|split; [|exact ea2]].
  rw trans_mkApps eh ea1. reflexivity.
Qed.

Ltac b_trans_shape_tac e :=
  first [ discriminate e
        | lazymatch type of e with
          | Ast.mkApps (Ast.tInd _ _) (map _ ?l) = _ => destruct l; discriminate e
          | Ast.mkApps (Ast.tConstruct _ _ _) (map _ ?l) = _ => destruct l; discriminate e
          | Ast.mkApps (trans ?f) [_] = _ => destruct (trans f); discriminate e
          | trans_prim _ ?p = _ => let m := fresh in destruct p as [? m]; destruct m; discriminate e
          end ].

Lemma b_proj_inv t p y :
  trans t = Ast.tProj p y -> ∑ u pars s c, (t = tProj p u pars s c) × (trans c = y).
Proof.
  intro e. destruct t; cbn [trans] in e.
  all: try (injection e as -> <-; eexists _, _, _, _; split; reflexivity).
  all: exfalso; b_trans_shape_tac e.
Qed.

Lemma fix_inv t f i :
  trans t = Ast.tFix f i -> ∑ ds, (t = tFix ds i) × (map template_erased_definition ds = f).
Proof.
  intro e. destruct t; cbn [trans] in e.
  all: try (exfalso; b_trans_shape_tac e).
  injection e as <- <-. eexists. split; reflexivity.
Qed.

Lemma cofix_inv t f i :
  trans t = Ast.tCoFix f i -> ∑ ds, (t = tCoFix ds i) × (map template_erased_definition ds = f).
Proof.
  intro e. destruct t; cbn [trans] in e.
  all: try (exfalso; b_trans_shape_tac e).
  injection e as <- <-. eexists. split; reflexivity.
Qed.

Definition b_apfr (F : vframe L.value) : Prop :=
  match F with FApp _ | FProj _ => True | _ => False end.

Lemma b_vframes_shape m : forall Γv ty cur K1 K2,
  vframes declarations universes oracle P m Γv ty cur K1 K2 = Some true ->
  Forall b_apfr K1 /\ Forall b_apfr K2.
Proof.
  induction m as [|m ih]; intros Γv ty cur K1 K2 computed; [discriminate|].
  simpl in computed.
  destruct K1 as [|F1 K1], K2 as [|F2 K2].
  - split; constructor.
  - destruct F2; discriminate.
  - destruct F1; discriminate.
  - destruct F1 as [xs| |p|], F2 as [ys| |q|]; try discriminate computed.
    + destruct (Nat.eqb _ _); [|discriminate].
      destruct (vargs _ _ _ _ m Γv ty cur xs ys) as [[[ty' cur']|]|]; try discriminate.
      destruct (ih _ _ _ _ _ computed). split; constructor; trivial; exact I.
    + destruct (eqb p q); [|discriminate].
      destruct (vreduce _ _ _ _ m Γv true ty) as [ty0|]; [|discriminate].
      destruct (L.view P ty0) as [[] K]; try discriminate.
      destruct (vsplit_args (vnorm K)); [|discriminate].
      destruct (template_inductive _ _) as [[md id]|]; [|discriminate].
      destruct (nth_error _ _); [|discriminate].
      destruct (L.inject _ _ _ _); [|discriminate].
      destruct (L.inject _ _ _ _); [|discriminate].
      destruct (ih _ _ _ _ _ computed). split; constructor; trivial; exact I.
Qed.

(** The frame-decode inversion of part C ([frames_inv]). *)
Lemma b_frames_inv {Γ} K : Forall b_apfr K -> forall y t T, rigid_spine y ->
  L.decode_frames P #|Γ| K y = Some (trans t) -> typing Σ Γ t T ->
  exists t0 T0, trans t0 = y /\ ∥ typing Σ Γ t0 T0 ∥.
Proof.
  induction K as [|F K ih]; intros shape y t T r decoded typed.
  - injection decoded as ->. exists t, T. split; [reflexivity|exact (sq typed)].
  - inversion shape as [|? ? apF shape']; subst.
    cbn [L.decode_frames] in decoded.
    destruct F as [args| |p|]; try (cbn in apF; contradiction).
    + cbn [L.decode_frame] in decoded.
      destruct (L.decodes P #|Γ| args) as [as0|] eqn:da; [|discriminate]. cbn [option_map] in decoded.
      destruct (ih shape' _ _ _ (b_rigid_spine_mkApps _ as0 r) decoded typed) as [t0' [T0' [e0 [typed0]]]].
      destruct (b_app_inv y t0' as0 r e0) as [x [zs [-> [ex _]]]].
      destruct (template_mkApps_components_typed typed0) as [[X tx] _].
      exists x, X. split; [exact ex|exact (sq tx)].
    + cbn [L.decode_frame] in decoded.
      destruct (ih shape' _ _ _ (b_rigid_spine_head (Ast.tProj p y) I) decoded typed) as [t0' [T0' [e0 [typed0]]]].
      destruct (b_proj_inv _ _ _ e0) as [u [pars [s [c [-> ec]]]]].
      destruct (inversion_tProj (wfΣ := wfΣ) typed0) as [md [id [cd [pd [_ [_ [tc _]]]]]]].
      eexists c, _. split; [exact ec|exact (sq tc)].
Qed.

(** *** The block's components, held *)

(** A component of a block's value and the PCUIC definition it decodes
    to: the name and recursive index are the definition's, the type value
    holds the type, the body closure holds the body under any context of
    [k] assumptions that types it ([view_holds]'s closure clause). *)
Definition comp_held (Γ : context) (k : nat) (c : aname * L.value * nat * L.value) (d : def sort term) : Prop :=
  let '(na, ty, r, b) := c in
  na = d.(dname) /\ r = d.(rarg) /\ holds P Γ ty d.(dtype) /\
  (forall Δ B, #|Δ| = k -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
     typing Σ (Γ ,,, Δ) d.(dbody) B -> holds_clos P Γ b Δ d.(dbody)).

Definition block_held (Γ : context) (m : list (aname * L.value * nat * L.value)) (ds : mfixpoint) : Prop :=
  Forall2 (comp_held Γ #|m|) m ds.

Lemma comps_held Γ k (m0 : list (aname * L.value * nat * L.value))
  (vals : forall w s B, In w (map (fun '(_, ty, _, _) => ty) m0) ->
     L.decode P #|Γ| w = Some (trans s) -> typing Σ Γ s B -> holds P Γ w s)
  (clos : forall c Δ b B, In (k, c) (map (fun '(_, _, _, b) => (k, b)) m0) ->
     #|Δ| = k -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
     L.decode_closure P #|Γ| k c = Some (trans b) -> typing Σ (Γ ,,, Δ) b B ->
     holds_clos P Γ c Δ b) :
  forall l ds, incl l m0 ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
  monad_map (fun '(na, ty, rarg, body) =>
    match L.decode P #|Γ| ty, L.decode_closure P #|Γ| k body with
    | Some ty', Some body' =>
      Some {| TemplateBasicAst.dname := na; TemplateBasicAst.dtype := ty';
              TemplateBasicAst.dbody := body'; TemplateBasicAst.rarg := rarg |}
    | _, _ => None
    end) l = Some (map template_erased_definition ds) ->
  Forall2 (comp_held Γ k) l ds.
Proof.
  intro l. induction l as [|[[[na ty] r] b] l ih]; intros ds sub types; cbn [monad_map].
  - destruct ds; [constructor|discriminate].
  - destruct (L.decode P #|Γ| ty) as [ty'|] eqn:dty; [|discriminate].
    destruct (L.decode_closure P #|Γ| k b) as [b'|] eqn:dbody0; [|discriminate].
    destruct (monad_map _ l) as [rest|] eqn:drest; [|discriminate].
    destruct ds as [|d ds]; [discriminate|].
    inversion types as [|? ? td types']; subst.
    destruct d as [dn dt db dr ds0].
    cbn [map template_erased_definition dname dtype dbody rarg]. intros [= e1 e2 e3 e4 er].
    subst na ty' b' r.
    constructor.
    + cbn [comp_held dname rarg dtype dbody].
      split; [reflexivity|split; [reflexivity|split]].
      * destruct (def_type_typing (sq td)) as [tt].
        exact (vals ty dt _ (in_map (fun '(_, ty, _, _) => ty) _ _ (sub _ (or_introl eq_refl))) dty tt).
      * intros Δ B lenΔ assum wfΔ typed.
        exact (clos b Δ db B (in_map (fun '(_, _, _, b) => (k, b)) _ _ (sub _ (or_introl eq_refl)))
          lenΔ assum wfΔ dbody0 typed).
    + apply ih; [|exact types'|now rw er]. intros x ix. apply sub. now right.
Qed.

(** The block of a held fixpoint (or cofixpoint) view. *)
Lemma view_block_held Γ w t h K m0 idx ds :
  holds P Γ w t -> whnfd P w -> L.view P w = (h, K) ->
  (h = HFix m0 idx \/ h = HCoFix m0 idx) ->
  L.decode_fix P #|Γ| m0 = Some (map template_erased_definition ds) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
  block_held Γ m0 ds.
Proof.
  intros held [m wh] vw shape decoded types.
  destruct (L.view_holds env m P Γ w t h K held wh vw) as [vals clos].
  unfold block_held. unfold L.decode_fix in decoded.
  apply (comps_held Γ #|m0| m0); [| |intros x ix; exact ix|exact types|exact decoded].
  - intros w' s B iw. apply vals. apply in_or_app. left.
    destruct shape as [-> | ->]; exact iw.
  - intros c Δ b B ic. apply clos. apply in_or_app. left.
    destruct shape as [-> | ->]; exact ic.
Qed.

(** *** The block's context *)

Lemma assumptions_mapi_rec (f : nat -> def sort term -> context_decl) (l : mfixpoint) k :
  (forall i d, decl_body (f i d) = None) -> assumptions (mapi_rec f l k).
Proof.
  intro none. unfold assumptions.
  induction l as [|d l ih] in k |- *; cbn; constructor; [apply none|apply ih].
Qed.

Lemma assumptions_fix_context (ds : mfixpoint) : assumptions (fix_context ds).
Proof.
  unfold assumptions, fix_context. apply Forall_rev.
  apply assumptions_mapi_rec. reflexivity.
Qed.

Lemma ctx_ok_assumptions Γ Δ :
  L.ctx_ok declarations P Γ -> assumptions Δ -> L.ctx_ok declarations P (Γ ,,, Δ).
Proof.
  induction Δ as [|d Δ ih]; intros c a; [exact c|].
  inversion a as [|? ? hd a']; subst.
  destruct d as [na bd A s]. cbn in hd. subst bd.
  exact (L.ctx_ok_push P (Γ ,,, Δ) na s A (ih c a')).
Qed.

Lemma Forall2_nth {A B} {R : A -> B -> Prop} {l l'} k a b :
  Forall2 R l l' -> nth_error l k = Some a -> nth_error l' k = Some b -> R a b.
Proof.
  intro h. induction h as [|x y l l' r h ih] in k |- *; destruct k; cbn; try discriminate.
  - now intros [= <-] [= <-].
  - apply ih.
Qed.

Lemma vctx_ok_block Γ Γv k (m : list (aname * L.value * nat * L.value)) ds
  (ok : vctx_ok P Γv Γ) (held : Forall2 (comp_held Γ k) m ds) (wf : wf_local Σ (Γ ,,, fix_context ds)) :
  vctx_ok P (List.rev (map (fun '(_, ty, _, _) => ty) m) ++ Γv) (Γ ,,, fix_context ds).
Proof.
  destruct ok as [cok [same entries]].
  pose proof (len := Forall2_length held).
  pose proof (assum := assumptions_fix_context ds).
  split; [exact (ctx_ok_assumptions Γ _ cok assum)|].
  split.
  { rw length_app List.length_rev length_map. unfold app_context. rw length_app fix_context_length. lia. }
  intros i v decl iv idecl.
  unfold app_context in idecl.
  destruct (Nat.ltb i #|m|) eqn:lt.
  - apply Nat.ltb_lt in lt.
    rw nth_error_app1 in iv; [rw List.length_rev length_map; lia|].
    rw nth_error_app1 in idecl; [rw fix_context_length; lia|].
    rw (nth_error_rev (List.rev _)) in iv; [rw List.length_rev length_map; lia|].
    rw List.rev_involutive List.length_rev length_map nth_error_map in iv.
    unfold fix_context in idecl.
    rw (nth_error_rev (List.rev _)) in idecl; [rw List.length_rev mapi_length; lia|].
    rw List.rev_involutive List.length_rev mapi_length nth_error_mapi in idecl.
    destruct (nth_error m (#|m| - S i)) as [[[[na ty] r] b]|] eqn:mc; [|discriminate].
    destruct (nth_error ds (#|ds| - S i)) as [d|] eqn:dc; [|discriminate].
    cbn in iv, idecl. injection iv as <-. injection idecl as <-.
    rw -len in dc.
    destruct (Forall2_nth _ _ _ held mc dc) as [_ [_ [hty _]]].
    cbn [decl_type vass].
    rw (simpl_lift _ _ 0 _ 0); [lia|lia|].
    pose proof (lifted := L.holds_lift env P Γ (fix_context ds) ty _ hty assum wf).
    rw fix_context_length in lifted.
    replace (S i + (#|ds| - S i))%nat with #|ds| by lia. exact lifted.
  - apply Nat.ltb_ge in lt.
    rw nth_error_app2 in iv; [rw List.length_rev length_map; lia|].
    rw nth_error_app2 in idecl; [rw fix_context_length; lia|].
    rw List.length_rev length_map in iv. rw fix_context_length -len in idecl.
    pose proof (h := entries _ _ _ iv idecl).
    pose proof (lifted := L.holds_lift env P Γ (fix_context ds) v _ h assum wf).
    rw fix_context_length (simpl_lift _ _ 0 _ 0) in lifted; [lia|lia|].
    replace (#|ds| + S (i - #|m|))%nat with (S i) in lifted by lia. exact lifted.
Qed.

(** *** The two passes of [vblock] *)

Section Passes.
Variables (n : nat) (Γv : list L.value).

Fixpoint btypes (ds es : list (aname * L.value * nat * L.value)) : option bool :=
      match ds, es with
      | [], [] => Some true
      | (na, ty, r, _) :: ds, (na', ty', r', _) :: es =>
        if Nat.eqb r r' && eqb na.(binder_relevance) na'.(binder_relevance) then
          vtypes declarations universes oracle P n Γv ty ty' &&? btypes ds es
        else Some false
      | _, _ => Some false
      end.

Variables (xs : list L.value) (Γv' : list L.value).

Fixpoint bbodies (ds es : list (aname * L.value * nat * L.value)) : option bool :=
      match ds, es with
      | [], [] => Some true
      | (na, ty, _, b) :: ds, (_, _, _, b') :: es =>
        let* v1 := L.apply n P b xs in
        let* v2 := L.apply n P b' xs in
        vcompare declarations universes oracle P n Γv' ty (template_relevance_sort na.(binder_relevance)) v1 v2 &&? bbodies ds es
      | _, _ => Some false
      end.
End Passes.

Lemma vblock_S n (Γv : list L.value) (m1 m2 : list (aname * L.value * nat * L.value)) :
  vblock declarations universes oracle P (S n) Γv m1 m2 =
  btypes n Γv m1 m2 &&?
  bbodies n (map (fun i => L.fresh P (#|Γv| + i)) (seq 0 #|m1|))
    (List.rev (map (fun '(_, ty, _, _) => ty) m1) ++ Γv) m1 m2.
Proof. reflexivity. Qed.

(** [vblock]'s soundness at one budget: the two blocks decode to the
    blocks of typed recursive nodes. *)
Definition lv_block (fuel : nat) : Prop :=
  forall Γ Γv ds es m1 m2, vctx_ok P Γv Γ ->
  ∥ wf_local Σ (Γ ,,, fix_context ds) ∥ ->
  ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥ ->
  ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ∥ ->
  ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥ ->
  ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥ ->
  block_held Γ m1 ds -> block_held Γ m2 es ->
  vblock declarations universes oracle P fuel Γv m1 m2 = Some true ->
  ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) (compare_sort Σ Conv) Γ ds es ∥.

Lemma btypes_sound n Γ Γv k k'
  (types : @lv_neutrals cf Σ declarations P (vtypes declarations universes oracle P n))
  (ok : vctx_ok P Γv Γ) :
  forall m1 ds, Forall2 (comp_held Γ k) m1 ds -> forall m2 es, Forall2 (comp_held Γ k') m2 es ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds -> All (on_def_type (lift_typing1 (typing Σ)) Γ) es ->
  btypes n Γv m1 m2 = Some true -> ∥ All2 (template_recursive_types (Σ := Σ) Γ) ds es ∥.
Proof.
  intros m1 ds h1. induction h1 as [|[[[na ty] r] b] d m1 ds c1 h1 ih]; intros m2 es h2 lt rt computed.
  - destruct h2 as [|c e m2 es c2 h2]; [exact (sq All2_nil)|].
    destruct c as [[[? ?] ?] ?]. discriminate computed.
  - destruct h2 as [|[[[na' ty'] r'] b'] e m2 es c2 h2]; [discriminate computed|].
    cbn [btypes] in computed.
    destruct (Nat.eqb r r' && eqb na.(binder_relevance) na'.(binder_relevance)) eqn:meta; [|discriminate].
    apply andb_true_iff in meta as [er ea].
    apply Nat.eqb_eq in er. apply ReflectEq.eqb_eq in ea.
    unfold template_and in computed.
    destruct (vtypes declarations universes oracle P n Γv ty ty') as [[]|] eqn:test; try discriminate.
    destruct c1 as [-> [-> [hty _]]]. destruct c2 as [-> [-> [hty' _]]].
    inversion lt as [|? ? ld lt']; subst. inversion rt as [|? ? rd rt']; subst.
    destruct (def_type_typing (sq ld)) as [tyd]. destruct (def_type_typing (sq rd)) as [tye].
    destruct (types _ _ _ _ _ _ _ _ ok tyd tye hty hty' test) as [conv].
    pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj (cumul_typing wfΣ _ Conv _ _ _ conv).2 tye).
    destruct (ih _ _ h2 lt' rt' computed) as [rest].
    exact (sq (All2_cons (conv, (er, (ea, sorts))) rest)).
Qed.

Lemma bbodies_sound n Γ ds k1 k2
  (terms : @lv_terms cf Σ declarations P (vcompare declarations universes oracle P n))
  (hwf : wf_local Σ (Γ ,,, fix_context ds)) (xs : list L.value)
  (exs : xs = L.fresh_args P #|Γ| (fix_context ds))
  (ek1 : k1 = #|fix_context ds|) (ek2 : k2 = #|fix_context ds|)
  Γv' (ok' : vctx_ok P Γv' (Γ ,,, fix_context ds)) :
  forall m1 ds', Forall2 (comp_held Γ k1) m1 ds' -> forall m2 es', Forall2 (comp_held Γ k2) m2 es' ->
  All2 (fun d e => typing Σ (Γ ,,, fix_context ds) d.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) (tSort d.(dsort)) ×
                  (Sort.is_sprop (template_relevance_sort d.(dname).(binder_relevance)) = Sort.is_sprop d.(dsort)))
    ds' es' ->
  bbodies n xs Γv' m1 m2 = Some true ->
  ∥ All2 (fun d e => cumulSpec0 typing Σ (Γ ,,, fix_context ds) Conv d.(dbody) e.(dbody)
      (lift0 #|fix_context ds| d.(dtype))) ds' es' ∥.
Proof.
  pose proof (assum := assumptions_fix_context ds). subst xs k1 k2.
  intros m1 ds' h1. induction h1 as [|[[[na ty] r] b] d m1 ds' c1 h1 ih]; intros m2 es' h2 pairs computed.
  - destruct h2 as [|c e m2 es c2 h2]; [exact (sq All2_nil)|].
    destruct c as [[[? ?] ?] ?]. discriminate computed.
  - destruct h2 as [|[[[na' ty'] r'] b'] e m2 es' c2 h2]; [discriminate computed|].
    inversion pairs as [|? ? ? ? [td [te [sorted rel]]] pairs']; subst.
    cbn [bbodies] in computed.
    destruct (L.apply n P b (L.fresh_args P #|Γ| (fix_context ds))) as [v1|] eqn:a1; [|discriminate].
    destruct (L.apply n P b' (L.fresh_args P #|Γ| (fix_context ds))) as [v2|] eqn:a2; [|discriminate].
    unfold template_and in computed.
    destruct (vcompare declarations universes oracle P n Γv' ty
      (template_relevance_sort na.(binder_relevance)) v1 v2) as [[]|] eqn:test; try discriminate.
    destruct c1 as [-> [_ [hty clos1]]]. destruct c2 as [_ [_ [_ clos2]]].
    pose proof (cl1 := clos1 (fix_context ds) _ eq_refl assum hwf td).
    pose proof (cl2 := clos2 (fix_context ds) _ eq_refl assum hwf te).
    destruct (L.closure_enter_holds env n P Γ (fix_context ds) b _ _ v1 cl1 assum hwf td a1) as [[u1 [hu1 cu1]]].
    destruct (L.closure_enter_holds env n P Γ (fix_context ds) b' _ _ v2 cl2 assum hwf te a2) as [[u2 [hu2 cu2]]].
    pose proof (hA := L.holds_lift env P Γ (fix_context ds) ty _ hty assum hwf).
    pose proof (tu1 := (cumul_typing wfΣ _ Conv _ _ _ cu1).2).
    pose proof (tu2 := (cumul_typing wfΣ _ Conv _ _ _ cu2).2).
    destruct (terms _ _ _ _ _ _ _ _ _ _ ok' sorted rel tu1 tu2 hA hu1 hu2 test) as [c12].
    pose proof (whole := value_trans_chain wfΣ cu1 (value_trans_chain wfΣ c12 (cumul_Sym _ _ _ Conv _ _ _ cu2))).
    destruct (ih _ _ h2 pairs' computed) as [rest].
    exact (sq (All2_cons whole rest)).
Qed.

Lemma All2_of_nth {A B} (R : A -> B -> Type) (l : list A) (l' : list B) :
  #|l| = #|l'| -> (forall k a b, nth_error l k = Some a -> nth_error l' k = Some b -> ∥ R a b ∥) ->
  ∥ All2 R l l' ∥.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|b l']; cbn; try discriminate; intros len h.
  - exact (sq All2_nil).
  - destruct (h 0 a b eq_refl eq_refl) as [x].
    destruct (ih l' ltac:(lia) (fun k a' b' => h (S k) a' b')) as [rest].
    exact (sq (All2_cons x rest)).
Qed.

Theorem lv_block_step n :
  @lv_terms cf Σ declarations P (vcompare declarations universes oracle P n) ->
  @lv_neutrals cf Σ declarations P (vtypes declarations universes oracle P n) ->
  lv_block (S n).
Proof.
  intros terms types Γ Γv ds es m1 m2 ok [hwf] [lt] [rt] [lb] [rb] held1 held2 computed.
  rw vblock_S in computed. unfold template_and in computed.
  destruct (btypes n Γv m1 m2) as [[]|] eqn:tys; try discriminate.
  destruct (btypes_sound n Γ Γv _ _ types ok m1 ds held1 m2 es held2 lt rt tys) as [typesok].
  pose proof (len1 := Forall2_length held1). pose proof (len2 := Forall2_length held2).
  pose proof (lenT := All2_length typesok).
  assert (pairs : ∥ All2 (fun d e => typing Σ (Γ ,,, fix_context ds) d.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) (tSort d.(dsort)) ×
                  (Sort.is_sprop (template_relevance_sort d.(dname).(binder_relevance)) = Sort.is_sprop d.(dsort)))
    ds es ∥).
  { apply All2_of_nth; [exact lenT|]. intros k d e at_left at_right.
    pose proof (declared := All_nth_error _ _ _ _ _ lt at_left).
    destruct (def_type_typing (sq declared)) as [sortedd].
    destruct (def_body_typing (sq (All_nth_error _ _ _ _ _ lb at_left))) as [ld].
    destruct (def_lifted_sorting (sq wfΣ) (sq ld) (sq sortedd)) as [lifted].
    destruct (template_recursive_body_retyping wfΣ (sq hwf) (sq typesok) (sq lt) (sq lb) (sq rb)
      at_left at_right) as [rd].
    exact (sq (ld, (rd, (lifted, template_binder_relevance_sort declared)))). }
  destruct pairs as [pairs].
  assert (exs : map (fun i => L.fresh P (#|Γv| + i)) (seq 0 #|m1|) = L.fresh_args P #|Γ| (fix_context ds)).
  { unfold L.fresh_args. rw fix_context_length -len1 (proj1 (proj2 ok)). reflexivity. }
  destruct (bbodies_sound n Γ ds #|m1| #|m2| terms hwf _ exs
    ltac:(rw fix_context_length; exact len1) ltac:(rw fix_context_length; lia)
    _ (vctx_ok_block Γ Γv _ m1 ds ok held1 hwf) m1 ds held1 m2 es held2 pairs computed) as [bodies].
  apply sq. unfold cumul_mfixpoint.
  eapply All2_impl; [exact (All2_prod _ _ _ _ typesok bodies)|].
  intros d e [[converted [rarg [annots sorts]]] body].
  exact (converted, (body, (rarg, (annots, sorts)))).
Qed.

(** *** Fixpoint and cofixpoint heads in the neutral comparison *)

Theorem vneutral_fix_sound n :
  lv_block n -> @lv_frames cf Σ declarations oracle P n ->
  forall Γ Γv t u T U w1 w2 m1 m2 i K1 K2 na ty r b,
  vctx_ok P Γv Γ -> whnfd P w1 -> whnfd P w2 -> typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HFix m1 i, K1) -> L.view P w2 = (HFix m2 i, K2) ->
  vblock declarations universes oracle P n Γv m1 m2 = Some true ->
  nth_error m1 i = Some (na, ty, r, b) ->
  vframes declarations universes oracle P n Γv ty (L.head P w1) (vnorm K1) (vnorm K2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros block frames Γ Γv t u T U w1 w2 m1 m2 i K1 K2 na ty r b ok wh1 wh2 tT uU mt mu view1 view2
    blocked comp computed.
  pose proof wh1 as [n1 e1]. pose proof wh2 as [n2 e2].
  destruct (L.view_means n1 P Γ t w1 _ _ mt e1 view1) as [x1 [head1 dec1]].
  destruct (L.view_means n2 P Γ u w2 _ _ mu e2 view2) as [x2 [head2 dec2]].
  cbn [L.decode_head] in head1, head2.
  destruct (L.decode_fix P #|Γ| m1) as [f1|] eqn:df1; [|discriminate]. injection head1 as <-.
  destruct (L.decode_fix P #|Γ| m2) as [f2|] eqn:df2; [|discriminate]. injection head2 as <-.
  rw -decode_frames_vnorm in dec1. rw -decode_frames_vnorm in dec2.
  destruct (b_vframes_shape _ _ _ _ _ _ computed) as [shape1 shape2].
  destruct (b_frames_inv _ shape1 _ _ _ (b_rigid_spine_head (Ast.tFix f1 i) I) dec1 tT) as [h1 [H1 [eh1 [th1]]]].
  destruct (b_frames_inv _ shape2 _ _ _ (b_rigid_spine_head (Ast.tFix f2 i) I) dec2 uU) as [h2 [H2 [eh2 [th2]]]].
  destruct (fix_inv _ _ _ eh1) as [ds [-> eds]].
  destruct (fix_inv _ _ _ eh2) as [es [-> ees]].
  subst f1 f2.
  destruct (inversion_tFix (wfΣ := wfΣ) th1) as [decl [wfΓ [guard [selected [ltypes [lbodies wfb]]]]]].
  destruct (inversion_tFix (wfΣ := wfΣ) th2) as [decl' [_ [guard' [selected' [rtypes [rbodies wfb']]]]]].
  pose proof (held1 := view_block_held Γ w1 t _ K1 m1 i ds mt wh1 view1 (or_introl eq_refl) df1 ltypes).
  pose proof (held2 := view_block_held Γ w2 u _ K2 m2 i es mu wh2 view2 (or_introl eq_refl) df2 rtypes).
  destruct (block Γ Γv ds es m1 m2 ok (fix_block_context_wf (sq wfΣ) (sq th1)) (sq ltypes) (sq rtypes)
    (sq lbodies) (sq rbodies) held1 held2 blocked) as [mfix].
  pose proof (fF := type_Fix Σ Γ ds i decl wfΓ guard selected ltypes lbodies wfb).
  assert (conv : cumulSpec0 typing Σ Γ Conv (tFix ds i) (tFix es i) decl.(dtype)).
  { eapply cumul_Fix; eassumption. }
  destruct (Forall2_nth _ _ _ held1 comp selected) as [_ [_ [mty _]]].
  assert (dh : L.decode_head P #|Γ| (HFix m1 i) = Some (trans (tFix ds i))).
  { cbn [L.decode_head]. rw df1. reflexivity. }
  destruct (L.head_holds env n1 P Γ w1 t _ _ (tFix ds i) _ mt e1 view1 dh fF) as [mcur _].
  destruct (L.view_holds env n1 P Γ w1 t _ _ mt e1 view1) as [vals1 _].
  destruct (L.view_holds env n2 P Γ w2 u _ _ mu e2 view2) as [vals2 _].
  refine (frames Γ Γv ty (L.head P w1) (vnorm K1) (vnorm K2) (tFix ds i) (tFix es i) decl.(dtype)
    (tFix ds i) t u T U ok _ _ (b_rigid_spine_head (Ast.tFix (map template_erased_definition ds) i) I)
    (b_rigid_spine_head (Ast.tFix (map template_erased_definition es) i) I) computed fF mty conv mcur
    (cumul_Refl typing Σ Γ Conv _ _ fF) dec1 dec2 tT uU).
  - intros w s B iw dw tw. apply (vals1 w s B); [|exact dw|exact tw].
    apply in_or_app. right. rw -frame_values_vnorm. exact iw.
  - intros w s B iw dw tw. apply (vals2 w s B); [|exact dw|exact tw].
    apply in_or_app. right. rw -frame_values_vnorm. exact iw.
Qed.

Theorem vneutral_cofix_sound n :
  lv_block n -> @lv_frames cf Σ declarations oracle P n ->
  forall Γ Γv t u T U w1 w2 m1 m2 i K1 K2 na ty r b,
  vctx_ok P Γv Γ -> whnfd P w1 -> whnfd P w2 -> typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HCoFix m1 i, K1) -> L.view P w2 = (HCoFix m2 i, K2) ->
  vblock declarations universes oracle P n Γv m1 m2 = Some true ->
  nth_error m1 i = Some (na, ty, r, b) ->
  vframes declarations universes oracle P n Γv ty (L.head P w1) (vnorm K1) (vnorm K2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros block frames Γ Γv t u T U w1 w2 m1 m2 i K1 K2 na ty r b ok wh1 wh2 tT uU mt mu view1 view2
    blocked comp computed.
  pose proof wh1 as [n1 e1]. pose proof wh2 as [n2 e2].
  destruct (L.view_means n1 P Γ t w1 _ _ mt e1 view1) as [x1 [head1 dec1]].
  destruct (L.view_means n2 P Γ u w2 _ _ mu e2 view2) as [x2 [head2 dec2]].
  cbn [L.decode_head] in head1, head2.
  destruct (L.decode_fix P #|Γ| m1) as [f1|] eqn:df1; [|discriminate]. injection head1 as <-.
  destruct (L.decode_fix P #|Γ| m2) as [f2|] eqn:df2; [|discriminate]. injection head2 as <-.
  rw -decode_frames_vnorm in dec1. rw -decode_frames_vnorm in dec2.
  destruct (b_vframes_shape _ _ _ _ _ _ computed) as [shape1 shape2].
  destruct (b_frames_inv _ shape1 _ _ _ (b_rigid_spine_head (Ast.tCoFix f1 i) I) dec1 tT) as [h1 [H1 [eh1 [th1]]]].
  destruct (b_frames_inv _ shape2 _ _ _ (b_rigid_spine_head (Ast.tCoFix f2 i) I) dec2 uU) as [h2 [H2 [eh2 [th2]]]].
  destruct (cofix_inv _ _ _ eh1) as [ds [-> eds]].
  destruct (cofix_inv _ _ _ eh2) as [es [-> ees]].
  subst f1 f2.
  destruct (inversion_tCoFix (wfΣ := wfΣ) th1) as [decl [wfΓ [guard [selected [ltypes [lbodies wfb]]]]]].
  destruct (inversion_tCoFix (wfΣ := wfΣ) th2) as [decl' [_ [guard' [selected' [rtypes [rbodies wfb']]]]]].
  pose proof (held1 := view_block_held Γ w1 t _ K1 m1 i ds mt wh1 view1 (or_intror eq_refl) df1 ltypes).
  pose proof (held2 := view_block_held Γ w2 u _ K2 m2 i es mu wh2 view2 (or_intror eq_refl) df2 rtypes).
  destruct (block Γ Γv ds es m1 m2 ok (cofix_block_context_wf (sq wfΣ) (sq th1)) (sq ltypes) (sq rtypes)
    (sq lbodies) (sq rbodies) held1 held2 blocked) as [mfix].
  pose proof (fF := type_CoFix Σ Γ ds i decl wfΓ guard selected ltypes lbodies wfb).
  assert (conv : cumulSpec0 typing Σ Γ Conv (tCoFix ds i) (tCoFix es i) decl.(dtype)).
  { eapply cumul_CoFix; eassumption. }
  destruct (Forall2_nth _ _ _ held1 comp selected) as [_ [_ [mty _]]].
  assert (dh : L.decode_head P #|Γ| (HCoFix m1 i) = Some (trans (tCoFix ds i))).
  { cbn [L.decode_head]. rw df1. reflexivity. }
  destruct (L.head_holds env n1 P Γ w1 t _ _ (tCoFix ds i) _ mt e1 view1 dh fF) as [mcur _].
  destruct (L.view_holds env n1 P Γ w1 t _ _ mt e1 view1) as [vals1 _].
  destruct (L.view_holds env n2 P Γ w2 u _ _ mu e2 view2) as [vals2 _].
  refine (frames Γ Γv ty (L.head P w1) (vnorm K1) (vnorm K2) (tCoFix ds i) (tCoFix es i) decl.(dtype)
    (tCoFix ds i) t u T U ok _ _ (b_rigid_spine_head (Ast.tCoFix (map template_erased_definition ds) i) I)
    (b_rigid_spine_head (Ast.tCoFix (map template_erased_definition es) i) I) computed fF mty conv mcur
    (cumul_Refl typing Σ Γ Conv _ _ fF) dec1 dec2 tT uU).
  - intros w s B iw dw tw. apply (vals1 w s B); [|exact dw|exact tw].
    apply in_or_app. right. rw -frame_values_vnorm. exact iw.
  - intros w s B iw dw tw. apply (vals2 w s B); [|exact dw|exact tw].
    apply in_or_app. right. rw -frame_values_vnorm. exact iw.
Qed.

End B.
End ValueDriverSoundB.
