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
  TemplateConversionEnvironment TemplateConversionProjection TemplateConversionGlobalPositive.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundB (L : VALUE_ENGINE).
Module Import D := ValueDriverSound L.

Section B.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_constraint_universes Σ).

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
  (child : forall w s B, In w vs -> L.decode P #|Γ| w = Some (trans s) -> typing Σ Γ s B -> L.holds P Γ w s) :
  L.decodes P #|Γ| vs = Some (map trans ts) -> Forall2 (fun v t => L.holds P Γ v t) vs ts.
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
  @lv_terms cf Σ P (vcompare declarations universes oracle P n) ->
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
  L.holds P Γ w t -> L.view P w = (h, K) -> L.decode_head P #|Γ| h = Some x ->
  vsplit_args K = Some a ->
  exists as', L.decodes P #|Γ| a = Some as' /\ trans t = Ast.mkApps x as'.
Proof.
  intros held vw hx split.
  destruct (L.view_means P #|Γ| w (trans t) h K (holds_decode P held) vw) as [x' [hx' hK]].
  rw hx in hx'. injection hx' as <-.
  destruct K as [|[] [|F' K]]; cbn [vsplit_args] in split; try discriminate split.
  - injection split as <-. cbn in hK. injection hK as <-. exists []. split; reflexivity.
  - injection split as <-.
    cbn [L.decode_frames L.decode_frame] in hK.
    destruct (L.decodes P #|Γ| args) as [as'|] eqn:das; cbn in hK; [|discriminate hK].
    injection hK as <-. exists as'. split; reflexivity.
Qed.

Lemma split_args_children Γ w t h K a :
  L.holds P Γ w t -> L.view P w = (h, K) -> head_values h = [] -> vsplit_args K = Some a ->
  forall v s B, In v a -> L.decode P #|Γ| v = Some (trans s) -> typing Σ Γ s B -> L.holds P Γ v s.
Proof.
  intros held vw nohead split v s B inv dv hB.
  destruct (L.view_holds env P Γ w t h K held vw) as [vals _].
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
  L.holds P Γ w t -> L.view P w = (h, K) -> L.decode_head P #|Γ| h = Some x ->
  vsplit_args (vnorm K) = Some a ->
  exists as', L.decodes P #|Γ| a = Some as' /\ trans t = Ast.mkApps x as'.
Proof.
  intros held vw hx split.
  destruct (L.view_means P #|Γ| w (trans t) h K (holds_decode P held) vw) as [x' [hx' hK]].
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
  L.holds P Γ w t -> L.view P w = (h, K) -> head_values h = [] -> vsplit_args (vnorm K) = Some a ->
  forall v s B, In v a -> L.decode P #|Γ| v = Some (trans s) -> typing Σ Γ s B -> L.holds P Γ v s.
Proof.
  intros held vw nohead split v s B inv dv hB.
  destruct (L.view_holds env P Γ w t h K held vw) as [vals _].
  apply (vals v s B); [|exact dv|exact hB].
  rw nohead -frame_values_vnorm. cbn [app].
  destruct (vnorm K) as [|[] [|F' K']]; cbn [vsplit_args] in split; try discriminate split.
  - injection split as <-. destruct inv.
  - injection split as <-. cbn. now rw app_nil_r.
Qed.

(** The projections of a record value ([vprojs]) hold the record's
    projections ([record_projections]), when these are typed. *)
Lemma vprojs_holds_rec Γ i npars u0 pars t v (projs : list projection_body) start ps :
  L.holds P Γ v t ->
  (forall a, In a (mapi_rec (fun k pd => tProj (mkProjection i npars k) u0 pars
      (subst_instance u0 pd.(proj_sort)) t) projs start) -> exists B, ∥ typing Σ Γ a B ∥) ->
  monad_map (fun k => L.inject P #|Γ| [v] (Ast.tProj (mkProjection i npars k) (Ast.tRel 0)))
    (seq start #|projs|) = Some ps ->
  Forall2 (fun v t => L.holds P Γ v t) ps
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
  L.holds P Γ v t ->
  (forall a, In a (PCUICCumulativitySpec.record_projections i md id u0 pars t) -> exists B, ∥ typing Σ Γ a B ∥) ->
  vprojs P #|Γ| i md.(ind_npars) #|id.(ind_projs)| v = Some ps ->
  Forall2 (fun v t => L.holds P Γ v t) ps (PCUICCumulativitySpec.record_projections i md id u0 pars t).
Proof. intros held typed computed. exact (vprojs_holds_rec Γ i _ u0 pars t v _ 0 ps held typed computed). Qed.

(** B2.  Record η at a record type: the parameters and the two sides'
    projections walk the constructor's telescope
    ([template_record_walk_sound] on values). *)
Theorem vcompare_record_eta_sound n :
  @lv_telescope cf Σ declarations oracle P n ->
  forall Γ Γv U s t u vU vt vu i u0 K md id cd args p1 p2,
  vctx_ok P Γv Γ -> typing Σ Γ U (tSort s) -> typing Σ Γ t U -> typing Σ Γ u U ->
  L.holds P Γ vU U -> L.view P vU = (HInd i u0, K) ->
  L.holds P Γ vt t -> L.holds P Γ vu u ->
  template_inductive declarations i = Some (md, id) -> template_eta_record id = true ->
  nth_error id.(Ast.Env.ind_ctors) 0 = Some cd -> vsplit_args K = Some args ->
  vprojs P #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| vt = Some p1 ->
  vprojs P #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| vu = Some p2 ->
  vtelescope declarations universes oracle P n Γv [] (template_constructor_telescope i u0 md cd)
    (args ++ p1) (args ++ p2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u U ∥.
Proof.
  intros tele Γ Γv U s t u vU vt vu i u0 K md id cd args p1 p2 ok sorted left right mU viewU mt mu
    lookup raw_record ctor split projs1 projs2 computed.
  pose proof (same := proj1 (proj2 ok)).
  destruct (view_split_args _ _ _ _ _ _ (Ast.tInd i u0) mU viewU eq_refl split) as [as' [das erased]].
  assert (decomposed : AstUtils.decompose_app (trans U) = (Ast.tInd i u0, as')).
  { rw erased. apply AstUtils.decompose_app_mkApps. reflexivity. }
  destruct (template_trans_inductive_inv wfΣ hInj sorted decomposed) as [args_t [shape mapped]].
  subst U. rw -mapped in das.
  destruct (inversion_tInd sorted) as [md' [id' [context [declared [instance walk]]]]].
  pose proof (hargs := decodes_holds Γ args args_t (ctx_inst_typed walk)
    (split_args_children _ _ _ _ _ _ mU viewU eq_refl split) das).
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
  vctx_ok P Γv Γ -> typing Σ Γ t T -> typing Σ Γ u U ->
  L.holds P Γ w1 t -> L.holds P Γ w2 u ->
  L.view P w1 = (HInd i u1, K1) -> L.view P w2 = (HInd i u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_inductive declarations i = Some (md, id) ->
  vsplit_args (vnorm K1) = Some a1 -> vsplit_args (vnorm K2) = Some a2 ->
  vtelescope declarations universes oracle P n Γv [] (template_inductive_telescope u1 md id) a1 a2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros tele Γ Γv t u T U w1 w2 i u1 u2 K1 K2 md id a1 a2 ok left right m1 m2 view1 view2
    compared lookup split1 split2 computed.
  destruct (view_split_args_vnorm _ _ _ _ _ _ (Ast.tInd i u1) m1 view1 eq_refl split1) as [as1 [das1 erased1]].
  destruct (view_split_args_vnorm _ _ _ _ _ _ (Ast.tInd i u2) m2 view2 eq_refl split2) as [as2 [das2 erased2]].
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
    (split_args_children_vnorm _ _ _ _ _ _ m1 view1 eq_refl split1) das1).
  pose proof (hargs2 := decodes_holds Γ a2 args2 (ctx_inst_typed right_args)
    (split_args_children_vnorm _ _ _ _ _ _ m2 view2 eq_refl split2) das2).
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
  vctx_ok P Γv Γ -> typing Σ Γ t T -> typing Σ Γ u U ->
  L.holds P Γ w1 t -> L.holds P Γ w2 u ->
  L.view P w1 = (HConstruct i k u1, K1) -> L.view P w2 = (HConstruct i k u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_constructor declarations i k = Some (md, cd) ->
  vsplit_args (vnorm K1) = Some a1 -> vsplit_args (vnorm K2) = Some a2 ->
  vtelescope declarations universes oracle P n Γv [] (template_constructor_telescope i u1 md cd) a1 a2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros tele Γ Γv t u T U w1 w2 i k u1 u2 K1 K2 md cd a1 a2 ok left right m1 m2 view1 view2
    compared lookup split1 split2 computed.
  destruct (view_split_args_vnorm _ _ _ _ _ _ (Ast.tConstruct i k u1) m1 view1 eq_refl split1) as [as1 [das1 erased1]].
  destruct (view_split_args_vnorm _ _ _ _ _ _ (Ast.tConstruct i k u2) m2 view2 eq_refl split2) as [as2 [das2 erased2]].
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
    (split_args_children_vnorm _ _ _ _ _ _ m1 view1 eq_refl split1) das1).
  pose proof (hargs2 := decodes_holds Γ a2 args2 (ctx_inst_typed right_args)
    (split_args_children_vnorm _ _ _ _ _ _ m2 view2 eq_refl split2) das2).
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

End B.
End ValueDriverSoundB.
