(* Distributed under the terms of the MIT license. *)
(** * WP-V4 (part B): the telescope walk, record η, and the inductive and
    constructor heads of the neutral comparison, on values. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst PCUICEquality PCUICSubslet.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp PCUICContextConversionTyp.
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
Local Abbreviation frames_of := (@L.frames_of cf Σ declarations P).
Local Abbreviation block_of := (@L.block_of cf Σ declarations P).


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
      destruct (prefix_head_let hwf) as [hbodyT]. pose proof hsub as [hs].
      pose proof (meaning := L.inject_holds env P Γ vals s Δ body T bv cok hvals
        (conv_subslet2_left hs) hbodyT inj).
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
      pose proof hT as [hT0]. pose proof hsub as [hs].
      pose proof (meaning := L.inject_holds env P Γ vals s Δ T (tSort sd) ty cok hvals
        (conv_subslet2_left hs) hT0 inj).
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

(** ** Frames of saturated nodes *)

Definition isFApp (F : vframe L.value) : Prop := match F with FApp _ => True | _ => False end.
Definition fapp_args (F : vframe L.value) : list L.value := match F with FApp a => a | _ => [] end.

Lemma vsplit_vnorm_inv (K : list (vframe L.value)) a :
  vsplit_args (vnorm K) = Some a -> Forall isFApp K /\ a = concat (map fapp_args K).
Proof.
  induction K as [|F K ih] in a |- *.
  - cbn. intros [= <-]. split; [constructor|reflexivity].
  - destruct F as [xs| | |].
    2,3,4: change (vnorm (?F :: K)) with (F :: vnorm K); cbn; discriminate.
    change (vnorm (FApp xs :: K)) with
      (match vnorm K with FApp ys :: K' => FApp (xs ++ ys) :: K' | K' => FApp xs :: K' end).
    destruct (vnorm K) as [|[ys| | |] K'] eqn:nk; cbn [vsplit_args]; intro e.
    + injection e as <-. destruct (ih [] eq_refl) as [fa ea].
      split; [constructor; [exact I|exact fa]|]. cbn [map concat fapp_args]. rw -ea. now rw app_nil_r.
    + destruct K'; [|discriminate e]. injection e as <-. destruct (ih ys eq_refl) as [fa ea].
      split; [constructor; [exact I|exact fa]|]. cbn [map concat fapp_args]. now rw -ea.
    + discriminate e.
    + discriminate e.
    + discriminate e.
Qed.

Lemma vsplit_vnorm (K : list (vframe L.value)) a : vsplit_args K = Some a -> vsplit_args (vnorm K) = Some a.
Proof. destruct K as [|[xs| | |] [|]]; cbn; try discriminate; auto. Qed.

Lemma app_fapp_args (vs : list L.value) K :
  concat (map fapp_args (L.app_frame vs K)) = vs ++ concat (map fapp_args K).
Proof. destruct vs; reflexivity. Qed.

Lemma app_frame_fapp (vs : list L.value) K : Forall isFApp (L.app_frame vs K) -> Forall isFApp K.
Proof. destruct vs; cbn; [auto|]. intro h. now inversion h. Qed.

(** Application frames only: the term is the spine. *)
Lemma fapp_frames Γ x K t : Forall isFApp K -> frames_of Γ x K t ->
  exists zs, t = mkApps x zs /\
    Forall2 (fun v a => holds P Γ v a) (concat (map fapp_args K)) (map aa_arg zs).
Proof.
  intros fa fr. induction fr as [x|x vs args K t hvs fr ih|x p u pars s K t fr ih
    |x fixapp na sA sB A B f K t hf fr ih|x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fr ih].
  - exists []. split; [reflexivity|constructor].
  - inversion fa as [|? ? _ fa']; subst.
    destruct (ih fa') as [zs [-> hz]].
    exists (args ++ zs). split; [now rw mkApps_app|].
    cbn [map concat fapp_args]. rw map_app. exact (Forall2_app hvs hz).
  - inversion fa as [|? ? f0 _]; contradiction.
  - inversion fa as [|? ? f0 _]; contradiction.
  - inversion fa as [|? ? f0 _]; contradiction.
Qed.

Lemma mkApps_cons_not_ind f z zs i u args : mkApps f (z :: zs) <> tInd i u args.
Proof. induction zs as [|z' zs ih] in f, z |- *; cbn; [discriminate|]. exact (ih _ _). Qed.

Lemma mkApps_cons_not_construct f z zs i k u args : mkApps f (z :: zs) <> tConstruct i k u args.
Proof. induction zs as [|z' zs ih] in f, z |- *; cbn; [discriminate|]. exact (ih _ _). Qed.

Lemma ind_spine_nil Γ i u args zs T : typing Σ Γ (mkApps (tInd i u args) zs) T -> zs = [].
Proof.
  destruct zs as [|z zs]; [reflexivity|]. intro typed. exfalso.
  assert (decomposed : AstUtils.decompose_app (trans (mkApps (tInd i u args) (z :: zs))) =
    (Ast.tInd i u, map trans args ++ map (fun a => trans a.(aa_arg)) (z :: zs))).
  { rw trans_mkApps. change (trans (tInd i u args)) with (Ast.mkApps (Ast.tInd i u) (map trans args)).
    rw AstUtils.mkApps_app. apply AstUtils.decompose_app_mkApps. reflexivity. }
  destruct (template_trans_inductive_inv wfΣ hInj typed decomposed) as [args' [e _]].
  exact (mkApps_cons_not_ind _ _ _ _ _ _ e).
Qed.

Lemma construct_spine_nil Γ i k u args zs T : typing Σ Γ (mkApps (tConstruct i k u args) zs) T -> zs = [].
Proof.
  destruct zs as [|z zs]; [reflexivity|]. intro typed. exfalso.
  assert (decomposed : AstUtils.decompose_app (trans (mkApps (tConstruct i k u args) (z :: zs))) =
    (Ast.tConstruct i k u, map trans args ++ map (fun a => trans a.(aa_arg)) (z :: zs))).
  { rw trans_mkApps. change (trans (tConstruct i k u args)) with (Ast.mkApps (Ast.tConstruct i k u) (map trans args)).
    rw AstUtils.mkApps_app. apply AstUtils.decompose_app_mkApps. reflexivity. }
  destruct (template_trans_constructor_inv wfΣ hInj typed decomposed) as [args' [e _]].
  exact (mkApps_cons_not_construct _ _ _ _ _ _ _ e).
Qed.

(** The view of a saturated node: a typed term with an inductive (or
    constructor) head and split-able frames is the node itself, and the
    split values are its arguments. *)
Lemma node_view Γ x t T vs K a :
  (forall zs T, typing Σ Γ (mkApps x zs) T -> zs = []) ->
  typing Σ Γ t T -> frames_of Γ x K t -> vsplit_args (vnorm (L.app_frame vs K)) = Some a ->
  t = x /\ a = vs.
Proof.
  intros nil typed fr split.
  destruct (vsplit_vnorm_inv _ _ split) as [fa ea]. rw app_fapp_args in ea.
  destruct (fapp_frames _ _ _ _ (app_frame_fapp _ _ fa) fr) as [zs [-> hz]].
  pose proof (ez := nil zs T typed). subst zs.
  inversion hz as [ez|]. rw -ez app_nil_r in ea. split; [reflexivity|exact ea].
Qed.

(** [vnorm] keeps a frames' annotation. *)
Lemma frames_vnorm Γ x K t : frames_of Γ x K t -> frames_of Γ x (vnorm K) t.
Proof.
  intro fr. induction fr as [x|x vs args K t hvs fr ih|x p u pars s K t fr ih
    |x fixapp na sA sB A B f K t hf fr ih|x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fr ih].
  - constructor.
  - change (vnorm (FApp vs :: K)) with
      (match vnorm K with FApp ys :: K' => FApp (vs ++ ys) :: K' | K' => FApp vs :: K' end).
    destruct (vnorm K) as [|[ys| | |] K'] eqn:nk; try (econstructor; [exact hvs|exact ih]).
    inversion ih as [|? args2 ? ? hys fr2| | |]; subst.
    eapply L.fr_app with (vs := vs ++ ys) (args := args ++ args2).
    + rw map_app. exact (Forall2_app hvs hys).
    + now rw mkApps_app.
  - econstructor. exact ih.
  - econstructor; [exact hf|exact ih].
  - econstructor; [exact hd|exact hc|exact ih].
Qed.

(** ** Record η *)

Lemma vass_binder Γ A s : typing Σ Γ A (tSort s) ->
  wf_local Σ (Γ ,, vass (mkBindAnn nAnon (relevance_of_sort s)) s A).
Proof.
  intro h. apply All_local_env_snoc; [exact (typing_wf_local h)|].
  repeat split. exists s. cbn. split; [exact h|]. split; [reflexivity|]. cbn. reflexivity.
Qed.

(** A record's projections of the bound variable are typed. *)
Lemma proj_open_typing {Γ i u0 args s md id cd} (hd : declared_constructor Σ (i, 0) md id cd)
  (indices : id.(ind_indices) = []) (sorted : typing Σ Γ (tInd i u0 args) (tSort s)) :
  forall k pd, nth_error id.(ind_projs) k = Some pd ->
  ∑ T, typing Σ (Γ ,,, [vass (mkBindAnn nAnon (relevance_of_sort s)) s (tInd i u0 args)])
    (tProj (mkProjection i md.(ind_npars) k) u0 (map (lift0 1) args) (subst_instance u0 pd.(proj_sort)) (tRel 0)) T.
Proof.
  intros k pd hk.
  pose proof (wfΓ' := vass_binder Γ _ s sorted).
  pose proof (lifted := weakening Σ Γ [vass (mkBindAnn nAnon (relevance_of_sort s)) s (tInd i u0 args)]
    _ _ wfΣ wfΓ' sorted). cbn [lift length] in lifted.
  destruct (inversion_tInd lifted) as [md' [id' [_ [declared' [_ walk]]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 hd))) as [e1 e2]. subst md' id'.
  pose proof (count := record_params_length wfΣ (proj1 hd) indices lifted).
  rw (onNpars (on_declared_inductive (proj1 hd)).1) in count.
  assert (telescope : ind_telescope md id u0 = md.(ind_params)@[u0]).
  { now rw /ind_telescope indices /app_context /=. }
  rw telescope in walk.
  assert (hdp : declared_projection Σ (mkProjection i md.(ind_npars) k) md id cd pd).
  { split; [exact hd|split; [exact hk|reflexivity]]. }
  assert (hc : typing Σ (Γ ,,, [vass (mkBindAnn nAnon (relevance_of_sort s)) s (tInd i u0 args)])
    (tRel 0) (tInd i u0 (map (lift0 1) args))).
  { exact (type_Rel Σ _ 0 _ wfΓ' eq_refl). }
  eexists. exact (declared_projection_typing (wfΣ := wfΣ) hdp hc count walk).
Qed.

Lemma vprojs_holds_rec Γ (Ξ : context) i npars u0 pars t v (projs : list projection_body) start ps :
  holds P Γ v t -> subslet Σ Γ [t] Ξ ->
  (forall j pd, nth_error projs j = Some pd -> ∑ T, typing Σ (Γ ,,, Ξ)
     (tProj (mkProjection i npars (start + j)) u0 (map (lift0 1) pars) (subst_instance u0 pd.(proj_sort)) (tRel 0)) T) ->
  monad_map (fun k => L.inject P #|Γ| [v] (Ast.tProj (mkProjection i npars k) (Ast.tRel 0)))
    (seq start #|projs|) = Some ps ->
  Forall2 (fun v t => holds P Γ v t) ps
    (mapi_rec (fun k pd => tProj (mkProjection i npars k) u0 pars (subst_instance u0 pd.(proj_sort)) t)
      projs start).
Proof.
  intros held slet. induction projs as [|pd projs ih] in start, ps |- *; cbn [length seq monad_map mapi_rec];
    intro typed.
  - intros [= <-]. constructor.
  - destruct (L.inject P #|Γ| [v] _) as [w|] eqn:inj; [|discriminate].
    destruct (monad_map _ (seq (S start) #|projs|)) as [rest|] eqn:more; [|discriminate].
    intros [= <-]. constructor.
    2:{ apply (ih _ _); [|exact more]. intros j pd' hj.
        destruct (typed (S j) pd' hj) as [T hT]. rw Nat.add_succ_r in hT. exact (T; hT). }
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
    destruct (typed 0 pd eq_refl) as [B hB]. rw Nat.add_0_r in hB.
    pose proof (meaning := L.inject_holds env P Γ [v] [t] Ξ _ B w (L.holds_ctx P Γ v t held)
      (Forall2_cons _ _ held (Forall2_nil _)) slet hB inj).
    now rw inst in meaning.
Qed.

Lemma vprojs_holds Γ Ξ i md id u0 pars t v ps :
  holds P Γ v t -> subslet Σ Γ [t] Ξ ->
  (forall k pd, nth_error id.(ind_projs) k = Some pd -> ∑ T, typing Σ (Γ ,,, Ξ)
     (tProj (mkProjection i md.(ind_npars) k) u0 (map (lift0 1) pars) (subst_instance u0 pd.(proj_sort)) (tRel 0)) T) ->
  vprojs P #|Γ| i md.(ind_npars) #|id.(ind_projs)| v = Some ps ->
  Forall2 (fun v t => holds P Γ v t) ps (PCUICCumulativitySpec.record_projections i md id u0 pars t).
Proof. intros held slet typed computed. exact (vprojs_holds_rec Γ Ξ i _ u0 pars t v _ 0 ps held slet typed computed). Qed.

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
  intros tele Γ Γv U s t u vU vt vu i u0 K md id cd args p1 p2 ok sorted left right mU [m fixed] viewU mt mu
    lookup raw_record ctor split projs1 projs2 computed.
  pose proof (same := proj1 (proj2 ok)).
  destruct (L.view_holds env m P Γ vU U _ _ mU fixed viewU) as [[vo] _].
  depelim vo.
  { match goal with h : L.head_of _ _ _ (HInd _ _) |- _ => inversion h end. }
  2: { match goal with H : HInd _ _ = HConstruct _ _ _ |- _ => discriminate H end. }
  match goal with H : HInd _ _ = HInd _ _ |- _ => injection H as e1 e2; subst i0 u1 end.
  rename args0 into args_t, f into hvs, f0 into fr.
  destruct (node_view Γ _ U _ vs K0 args (fun zs T => ind_spine_nil Γ i u0 args_t zs T) sorted fr
    (vsplit_vnorm _ _ split)) as [-> ->].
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
  set (Ξ := [vass (mkBindAnn nAnon (relevance_of_sort s)) s (tInd i u0 args_t)]).
  assert (slet1 : subslet Σ Γ [t] Ξ).
  { econstructor; [constructor|]. now rw subst_empty. }
  assert (slet2 : subslet Σ Γ [u] Ξ).
  { econstructor; [constructor|]. now rw subst_empty. }
  pose proof (hp1 := vprojs_holds Γ Ξ i md' id' u0 args_t t vt p1 mt slet1
    (proj_open_typing constructor indices sorted) projs1).
  pose proof (hp2 := vprojs_holds Γ Ξ i md' id' u0 args_t u vu p2 mu slet2
    (proj_open_typing constructor indices sorted) projs2).
  apply (record_eta_conversion_walk (sq wfΣ) constructor record (sq left) (sq right)).
  apply cumul_ctx_inst_empty_move.
  exact (tele Γ Γv (List.rev (cstr_telescope i md' cd' u0)) [] [] [] _ _ [] _ _ ok conv_subslet2_empty
    (record_eta_telescope_wf (sq wfΣ) constructor (sq left))
    (ctx_inst_empty_move (record_eta_walk (sq wfΣ) constructor record (sq left)))
    (ctx_inst_empty_move (record_eta_walk (sq wfΣ) constructor record (sq right)))
    (Forall2_nil _) (Forall2_app hvs hp1) (Forall2_app hvs hp2) computed).
Qed.

(** The view of a held saturated node (inductive or constructor head). *)
Lemma ind_node Γ w t T i u K a :
  holds P Γ w t -> whnfd P w -> typing Σ Γ t T -> L.view P w = (HInd i u, K) ->
  vsplit_args (vnorm K) = Some a ->
  exists args, t = tInd i u args /\ Forall2 (fun v x => holds P Γ v x) a args.
Proof.
  intros held [m fixed] typed vw split.
  destruct (L.view_holds env m P Γ w t _ _ held fixed vw) as [[vo] _].
  depelim vo.
  { match goal with h : L.head_of _ _ _ (HInd _ _) |- _ => inversion h end. }
  2: { match goal with H : HInd _ _ = HConstruct _ _ _ |- _ => discriminate H end. }
  match goal with H : HInd _ _ = HInd _ _ |- _ => injection H as e1 e2; subst end.
  match goal with hvs : Forall2 _ ?vs ?args, fr : L.frames_of _ _ (tInd _ _ ?args) ?K0 _ |- _ =>
    destruct (node_view Γ _ t T vs K0 a (fun zs T => ind_spine_nil Γ _ _ args zs T) typed fr split) as [-> ->];
    exists args; split; [reflexivity|exact hvs] end.
Qed.

Lemma construct_node Γ w t T i k u K a :
  holds P Γ w t -> whnfd P w -> typing Σ Γ t T -> L.view P w = (HConstruct i k u, K) ->
  vsplit_args (vnorm K) = Some a ->
  exists args, t = tConstruct i k u args /\ Forall2 (fun v x => holds P Γ v x) a args.
Proof.
  intros held [m fixed] typed vw split.
  destruct (L.view_holds env m P Γ w t _ _ held fixed vw) as [[vo] _].
  depelim vo.
  { match goal with h : L.head_of _ _ _ (HConstruct _ _ _) |- _ => inversion h end. }
  1: { match goal with H : HConstruct _ _ _ = HInd _ _ |- _ => discriminate H end. }
  match goal with H : HConstruct _ _ _ = HConstruct _ _ _ |- _ => injection H as e1 e2 e3; subst end.
  match goal with hvs : Forall2 _ ?vs ?args, fr : L.frames_of _ _ (tConstruct _ _ _ ?args) ?K0 _ |- _ =>
    destruct (node_view Γ _ t T vs K0 a (fun zs T => construct_spine_nil Γ _ _ _ args zs T) typed fr split) as [-> ->];
    exists args; split; [reflexivity|exact hvs] end.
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
  destruct (ind_node Γ w1 t T i u1 K1 a1 m1 wh1 left view1 split1) as [args1 [-> hargs1]].
  destruct (ind_node Γ w2 u U i u2 K2 a2 m2 wh2 right view2 split2) as [args2 [-> hargs2]].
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
  destruct (construct_node Γ w1 t T i k u1 K1 a1 m1 wh1 left view1 split1) as [args1 [-> hargs1]].
  destruct (construct_node Γ w2 u U i k u2 K2 a2 m2 wh2 right view2 split2) as [args2 [-> hargs2]].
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
      (Forall2_nil _) hargs1 hargs2 computed)) as [walked].
  sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
  eapply cumul_Construct; try eassumption.
  exact (cumul_ctx_inst_impl walked (fun _ _ _ d => d.1)).
Qed.


End B.
End ValueDriverSoundB.
