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

Module ValueDriverSoundB (L : VALUE_ENGINE) (X : VALUE_ENGINE_GAPS L).
Module Import D := ValueDriverSound L X.

Section B.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_constraint_universes Σ).

Lemma decodes_cons d v vs t ts :
  L.means P d v t -> L.decodes P d vs = Some (map trans ts) ->
  L.decodes P d (v :: vs) = Some (map trans (t :: ts)).
Proof.
  unfold L.means, L.decodes. intros hv hvs. cbn [monad_map]. rw hv hvs. reflexivity.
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
  pose proof (same := proj1 ok).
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
      pose proof (meaning := L.inject_means env P #|Γ| vals s body bv hvals inj).
      pose proof (rest := tail Γ Γv tel (Δ ,, vdef na sd body T) (subst0 s body :: s) (subst0 s' body :: s')
        args args' (bv :: vals) xs ys ok
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_def_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_def_tail hrightc))
        (decodes_cons _ _ _ _ _ meaning hvals) hxs hys computed).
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
      pose proof (meaning := L.inject_means env P #|Γ| vals s T ty hvals inj).
      unfold template_and in computed.
      destruct (vcompare declarations universes oracle P n Γv ty (template_relevance_sort na.(binder_relevance)) x y) as [[]|] eqn:head_test; try discriminate computed.
      destruct hwf as [hw].
      pose proof (hT := prefix_head_sorted (sq hw)).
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
        (decodes_cons _ _ _ _ _ hx hvals) hxs' hys' computed).
      apply cumul_ctx_inst_cons_move.
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_ass _ _ na sd (subst s 0 T) a a' _ _ _ (conv, (ha0, ha'0)) r)).
Qed.

(** The arguments of a saturated global head: the view's single
    application frame (or none) decodes to the node's arguments. *)
Lemma view_split_args d w t h K a x :
  L.means P d w t -> L.view P w = (h, K) -> X.decode_head_x P d h = Some x ->
  vsplit_args K = Some a ->
  exists as', L.decodes P d a = Some as' /\ trans t = Ast.mkApps x as'.
Proof.
  intros mw vw hx split.
  destruct (X.view_means_x P d w (trans t) h K mw vw) as [x' [hx' hK]].
  rw hx in hx'. injection hx' as <-.
  destruct K as [|[] [|F' K]]; cbn [vsplit_args] in split; try discriminate split.
  - injection split as <-. cbn in hK. injection hK as <-. exists []. split; reflexivity.
  - injection split as <-.
    cbn [X.decode_frames_x X.decode_frame_x L.decode_frame] in hK.
    destruct (L.decodes P d args) as [as'|] eqn:das; cbn in hK; [|discriminate hK].
    injection hK as <-. exists as'. split; reflexivity.
Qed.

Lemma decodes_forall2 d vs ts :
  L.decodes P d vs = Some (map trans ts) -> Forall2 (fun v t => L.means P d v t) vs ts.
Proof.
  unfold L.decodes. induction vs as [|v vs ih] in ts |- *; cbn [monad_map].
  - destruct ts; [constructor|discriminate].
  - destruct (L.decode P d v) as [a|] eqn:dv; [|discriminate].
    destruct (monad_map (L.decode P d) vs) as [l|] eqn:dvs; [|discriminate].
    destruct ts as [|t0 ts]; [discriminate|]. cbn [map]. intros [= ha hl].
    constructor; [unfold L.means; now rw dv ha|]. apply ih. now rw hl.
Qed.

Lemma decode_global_args d w t h K a x as' :
  L.means P d w t -> L.view P w = (h, K) -> X.decode_head_x P d h = Some x ->
  vsplit_args K = Some a -> L.decodes P d a = Some as' -> trans t = Ast.mkApps x as' ->
  forall ts, map trans ts = as' -> Forall2 (fun v t => L.means P d v t) a ts.
Proof. intros _ _ _ _ das _ ts <-. exact (decodes_forall2 d a ts das). Qed.

(** The projections of a record value ([vprojs]) mean the record's
    projections ([record_projections]). *)
Lemma vprojs_means_rec d i npars u0 pars t v (projs : list projection_body) start ps :
  L.means P d v t ->
  monad_map (fun k => L.inject P d [v] (Ast.tProj (mkProjection i npars k) (Ast.tRel 0)))
    (seq start #|projs|) = Some ps ->
  Forall2 (fun v t => L.means P d v t) ps
    (mapi_rec (fun k pd => tProj (mkProjection i npars k) u0 pars (subst_instance u0 pd.(proj_sort)) t)
      projs start).
Proof.
  intro mv. induction projs as [|pd projs ih] in start, ps |- *; cbn [length seq monad_map mapi_rec].
  - intros [= <-]. constructor.
  - destruct (L.inject P d [v] _) as [w|] eqn:inj; [|discriminate].
    destruct (monad_map _ (seq (S start) #|projs|)) as [rest|] eqn:more; [|discriminate].
    intros [= <-]. constructor; [|exact (ih _ _ more)].
    assert (erased : trans (tProj (mkProjection i npars start) u0 (map (lift0 1) pars)
      (subst_instance u0 pd.(proj_sort)) (tRel 0)) = Ast.tProj (mkProjection i npars start) (Ast.tRel 0))
      by reflexivity.
    rw -erased in inj.
    assert (env_ok : L.decodes P d [v] = Some (map trans [t])).
    { unfold L.decodes. cbn [monad_map]. unfold L.means in mv. rw mv. reflexivity. }
    pose proof (meaning := L.inject_means env P d [v] [t] _ w env_ok inj).
    cbn [subst] in meaning. rw map_map in meaning.
    rw (map_ext (fun x => subst [t] 0 (lift0 1 x)) (fun x => x)) in meaning.
    { intro x. exact (simpl_subst_k [t] x 0 1 eq_refl). }
    rw map_id in meaning. change (0 - 0)%nat with 0%nat in meaning. cbn [nth_error] in meaning. rw lift0_id in meaning. exact meaning.
Qed.

Lemma vprojs_means d i md id u0 pars t v ps :
  L.means P d v t ->
  vprojs P d i md.(ind_npars) #|id.(ind_projs)| v = Some ps ->
  Forall2 (fun v t => L.means P d v t) ps (PCUICCumulativitySpec.record_projections i md id u0 pars t).
Proof. intros mv computed. exact (vprojs_means_rec d i _ u0 pars t v _ 0 ps mv computed). Qed.

(** B2.  Record η at a record type: the parameters and the two sides'
    projections walk the constructor's telescope
    ([template_record_walk_sound] on values). *)
Theorem vcompare_record_eta_sound n :
  @lv_telescope cf Σ declarations oracle P n ->
  forall Γ Γv U s t u vU vt vu i u0 K md id cd args p1 p2,
  vctx_ok P Γv Γ -> typing Σ Γ U (tSort s) -> typing Σ Γ t U -> typing Σ Γ u U ->
  L.means P #|Γ| vU U -> L.view P vU = (HInd i u0, K) ->
  L.means P #|Γ| vt t -> L.means P #|Γ| vu u ->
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
  pose proof (same := proj1 ok).
  destruct (view_split_args _ _ _ _ _ _ (Ast.tInd i u0) mU viewU eq_refl split) as [as' [das erased]].
  assert (decomposed : AstUtils.decompose_app (trans U) = (Ast.tInd i u0, as')).
  { rw erased. apply AstUtils.decompose_app_mkApps. reflexivity. }
  destruct (template_trans_inductive_inv wfΣ hInj sorted decomposed) as [args_t [shape mapped]].
  subst U. rw -mapped in das.
  pose proof (hargs := decodes_forall2 _ _ _ das).
  destruct (inversion_tInd sorted) as [md' [id' [context [declared [instance walk]]]]].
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
  pose proof (hp1 := vprojs_means _ i md' id' u0 args_t t vt p1 mt projs1).
  pose proof (hp2 := vprojs_means _ i md' id' u0 args_t u vu p2 mu projs2).
  apply (record_eta_conversion_walk (sq wfΣ) constructor record (sq left) (sq right)).
  apply cumul_ctx_inst_empty_move.
  exact (tele Γ Γv (List.rev (cstr_telescope i md' cd' u0)) [] [] [] _ _ [] _ _ ok conv_subslet2_empty
    (record_eta_telescope_wf (sq wfΣ) constructor (sq left))
    (ctx_inst_empty_move (record_eta_walk (sq wfΣ) constructor record (sq left)))
    (ctx_inst_empty_move (record_eta_walk (sq wfΣ) constructor record (sq right)))
    eq_refl (Forall2_app hargs hp1) (Forall2_app hargs hp2) computed).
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
  L.means P #|Γ| w1 t -> L.means P #|Γ| w2 u ->
  L.view P w1 = (HInd i u1, K1) -> L.view P w2 = (HInd i u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_inductive declarations i = Some (md, id) ->
  vsplit_args K1 = Some a1 -> vsplit_args K2 = Some a2 ->
  vtelescope declarations universes oracle P n Γv [] (template_inductive_telescope u1 md id) a1 a2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros tele Γ Γv t u T U w1 w2 i u1 u2 K1 K2 md id a1 a2 ok left right m1 m2 view1 view2
    compared lookup split1 split2 computed.
  destruct (view_split_args _ _ _ _ _ _ (Ast.tInd i u1) m1 view1 eq_refl split1) as [as1 [das1 erased1]].
  destruct (view_split_args _ _ _ _ _ _ (Ast.tInd i u2) m2 view2 eq_refl split2) as [as2 [das2 erased2]].
  assert (decomposed1 : AstUtils.decompose_app (trans t) = (Ast.tInd i u1, as1)).
  { rw erased1. apply AstUtils.decompose_app_mkApps. reflexivity. }
  assert (decomposed2 : AstUtils.decompose_app (trans u) = (Ast.tInd i u2, as2)).
  { rw erased2. apply AstUtils.decompose_app_mkApps. reflexivity. }
  destruct (template_trans_inductive_inv wfΣ hInj left decomposed1) as [args1 [-> mapped1]].
  destruct (template_trans_inductive_inv wfΣ hInj right decomposed2) as [args2 [-> mapped2]].
  rw -mapped1 in das1. rw -mapped2 in das2.
  pose proof (hargs1 := decodes_forall2 _ _ _ das1).
  pose proof (hargs2 := decodes_forall2 _ _ _ das2).
  destruct (inversion_tInd left) as [md' [id' [context [declared [cu left_args]]]]].
  destruct (inversion_tInd right) as [md0 [id0 [context' [declared1 [cv right_args]]]]].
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
      eq_refl hargs1 hargs2 computed)) as [walked].
  sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
  eapply cumul_Ind; try eassumption.
  exact (cumul_ctx_inst_impl walked (fun _ _ _ d => d.1)).
Qed.

Theorem vneutral_construct_sound n :
  @lv_telescope cf Σ declarations oracle P n ->
  forall Γ Γv t u T U w1 w2 i k u1 u2 K1 K2 md cd a1 a2,
  vctx_ok P Γv Γ -> typing Σ Γ t T -> typing Σ Γ u U ->
  L.means P #|Γ| w1 t -> L.means P #|Γ| w2 u ->
  L.view P w1 = (HConstruct i k u1, K1) -> L.view P w2 = (HConstruct i k u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_constructor declarations i k = Some (md, cd) ->
  vsplit_args K1 = Some a1 -> vsplit_args K2 = Some a2 ->
  vtelescope declarations universes oracle P n Γv [] (template_constructor_telescope i u1 md cd) a1 a2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros tele Γ Γv t u T U w1 w2 i k u1 u2 K1 K2 md cd a1 a2 ok left right m1 m2 view1 view2
    compared lookup split1 split2 computed.
  destruct (view_split_args _ _ _ _ _ _ (Ast.tConstruct i k u1) m1 view1 eq_refl split1) as [as1 [das1 erased1]].
  destruct (view_split_args _ _ _ _ _ _ (Ast.tConstruct i k u2) m2 view2 eq_refl split2) as [as2 [das2 erased2]].
  assert (decomposed1 : AstUtils.decompose_app (trans t) = (Ast.tConstruct i k u1, as1)).
  { rw erased1. apply AstUtils.decompose_app_mkApps. reflexivity. }
  assert (decomposed2 : AstUtils.decompose_app (trans u) = (Ast.tConstruct i k u2, as2)).
  { rw erased2. apply AstUtils.decompose_app_mkApps. reflexivity. }
  destruct (template_trans_constructor_inv wfΣ hInj left decomposed1) as [args1 [-> mapped1]].
  destruct (template_trans_constructor_inv wfΣ hInj right decomposed2) as [args2 [-> mapped2]].
  rw -mapped1 in das1. rw -mapped2 in das2.
  pose proof (hargs1 := decodes_forall2 _ _ _ das1).
  pose proof (hargs2 := decodes_forall2 _ _ _ das2).
  destruct (inversion_tConstruct left) as [md' [id' [cd' [context [declared [cu left_args]]]]]].
  destruct (inversion_tConstruct right) as [md0 [id0 [cd0 [context' [declared1 [cv right_args]]]]]].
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
      eq_refl hargs1 hargs2 computed)) as [walked].
  sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
  eapply cumul_Construct; try eassumption.
  exact (cumul_ctx_inst_impl walked (fun _ _ _ d => d.1)).
Qed.

End B.
End ValueDriverSoundB.
