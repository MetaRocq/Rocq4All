(* Distributed under the terms of the MIT license. *)
(** * WP-V4 (part B): the telescope walk, record η, and the inductive and
    constructor heads of the neutral comparison, on values. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst PCUICEquality PCUICSubslet.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts.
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
  TemplateConversionAgreements.TemplateConversionCaseTelescope
  TemplateConversionAgreementsFuel.TemplateConversionCaseTelescope
  TemplateConversionAgreements.TemplateConversionRecordTelescope
  TemplateConversionAgreementsFuel.TemplateConversionRecordTelescope
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionAgreements.TemplateConversionGlobalPositive
  TemplateConversionAgreementsFuel.TemplateConversionGlobalPositive
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionFoundations.TemplateConversionContexts.
From MetaRocq.PCUIC Require Import PCUICConversionChain PCUICProjectionConversion PCUICIrrelevantIota.
From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundB (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module Import D := ValueDriverSound L G.

Section B.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation holds_clos := (@L.holds_clos cf _ Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation block_of := (@L.block_of cf _ Σ declarations P).


Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Lemma vtelescope_nil n Γv vals inj j xs ys :
  vtelescope universes oracle P (S n) Γv vals [] inj j xs ys =
  match xs, ys with [], [] => Some true | _, _ => Some false end.
Proof. rewrite vtelescope_S. reflexivity. Qed.

Lemma vtelescope_cons n Γv vals d tel inj j xs ys : inj_ok P (d :: tel) inj j ->
  vtelescope universes oracle P (S n) Γv vals (d :: tel) inj j xs ys =
  match d.(TemplateBasicAst.decl_body) with
  | Some b => let* bv := L.inject P #|Γv| vals b in
    vtelescope universes oracle P n Γv (bv :: vals) tel inj (S j) xs ys
  | None =>
    match xs, ys with
    | x :: xs, y :: ys =>
      let* ty := L.inject P #|Γv| vals d.(TemplateBasicAst.decl_type) in
      template_and (vcompare universes oracle P n Γv ty
        (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance)) x y)
        (fun _ => vtelescope universes oracle P n Γv (x :: vals) tel inj (S j) xs ys)
    | _, _ => Some false
    end
  end.
Proof.
  intro h. rewrite vtelescope_S. rw (inj_ok_head P d tel inj j #|Γv| vals h). unfold decl_term.
  destruct (TemplateBasicAst.decl_body d); reflexivity.
Qed.

(** Inversions and builders for the two-sided telescope walk, one
    declaration at a time (the [cumul_ctx_inst] counterparts of
    [ctx_inst_ass_head]/[ctx_inst_ass_tail]/[ctx_inst_def_tail] and the
    [*_move] lemmas). *)
Lemma cumul_ctx_inst_ass_step {R Γ s na sd T tel args ws} :
  cumul_ctx_inst R Γ args ws (subst_telescope s 0 (vass na sd T :: tel)) ->
  ∑ a args0 w ws0, (args = a :: args0) × (ws = w :: ws0) × R Γ a w (subst0 s T) ×
    cumul_ctx_inst R Γ args0 ws0 (subst_telescope (a :: s) 0 tel).
Proof.
  rw subst_telescope_cons. intro h. depelim h.
  eexists _, _, _, _. split; [reflexivity|]. split; [reflexivity|]. split; [eassumption|].
  match goal with |- cumul_ctx_inst _ _ _ _ (subst_telescope (?a :: _) _ _) =>
    pose proof (e' := subst_app_telescope [a] s 0 tel) end.
  cbn in e'. rw e'. assumption.
Qed.

Lemma cumul_ctx_inst_def_step {R Γ s na sd b T tel args ws} :
  cumul_ctx_inst R Γ args ws (subst_telescope s 0 (vdef na sd b T :: tel)) ->
  cumul_ctx_inst R Γ args ws (subst_telescope (subst0 s b :: s) 0 tel).
Proof.
  rw subst_telescope_cons. intro h. depelim h.
  pose proof (e' := subst_app_telescope [subst0 s b] s 0 tel). cbn in e'. rw e'. exact h.
Qed.

Lemma cumul_ctx_inst_nil_inv {R Γ args ws} :
  cumul_ctx_inst R Γ args ws [] -> (args = []) × (ws = []).
Proof. intro h. depelim h. split; reflexivity. Qed.

Lemma cumul_ctx_inst_ass_build {R Γ s na sd T tel a w args ws} :
  R Γ a w (subst0 s T) -> cumul_ctx_inst R Γ args ws (subst_telescope (a :: s) 0 tel) ->
  cumul_ctx_inst R Γ (a :: args) (w :: ws) (subst_telescope s 0 (vass na sd T :: tel)).
Proof.
  intros hd h. rw subst_telescope_cons. constructor; [exact hd|].
  pose proof (e' := subst_app_telescope [a] s 0 tel). cbn in e'. rw -e'. exact h.
Qed.

Lemma cumul_ctx_inst_def_build {R Γ s na sd b T tel args ws} :
  cumul_ctx_inst R Γ args ws (subst_telescope (subst0 s b :: s) 0 tel) ->
  cumul_ctx_inst R Γ args ws (subst_telescope s 0 (vdef na sd b T :: tel)).
Proof.
  intro h. rw subst_telescope_cons. constructor.
  pose proof (e' := subst_app_telescope [subst0 s b] s 0 tel). cbn in e'. rw -e'. exact h.
Qed.

(** A substitution is related to itself. *)
Lemma conv_subslet2_refl {Γ s Δ} : subslet Σ Γ s Δ -> PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ s s Δ Δ.
Proof.
  induction 1 as [|Δ s na sT t T h ih ht|Δ s na sT t T h ih ht].
  - constructor.
  - constructor; [exact ih|exact ht|exact ht|exact (cumul_Refl typing Σ _ Conv _ _ ht)].
  - constructor; [exact ih|exact ht|exact ht|exact (cumul_Refl typing Σ _ Conv _ _ ht)].
Qed.

(** The walk of one argument list against witnesses, moved along related
    substitutions of the telescope (each comparison retargeted to the
    declared type under the new substitution). *)
Lemma cumul_ctx_inst_resubst {Γ Δ tel σ σ' args ws} :
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ ∥ ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args ws (subst_telescope σ 0 tel) ∥ ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args ws (subst_telescope σ' 0 tel) ∥.
Proof.
  induction tel as [|d tel ih] in Δ, σ, σ', args, ws |- *; intros hwf hsub [h].
  - pose proof (cumul_ctx_inst_nil_inv h) as [-> ->]. exact (sq (cumul_ctx_inst_nil _ _)).
  - destruct d as [na [b|] T sd].
    + destruct (ih (Δ ,, vdef na sd b T) (subst0 σ b :: σ) (subst0 σ' b :: σ') args ws
        (prefix_tail_wf hwf) (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf))
        (sq (cumul_ctx_inst_def_step h))) as [r].
      exact (sq (cumul_ctx_inst_def_build r)).
    + destruct (cumul_ctx_inst_ass_step h) as [a [args0 [w [ws0 [-> [-> [[c [ha hw]] tl]]]]]]].
      pose proof (hT := prefix_head_sorted hwf).
      destruct (prefix_head_conversion (sq wfΣ) hsub hT) as [hc].
      pose proof (ha' := typing_conv_type wfΣ ha hc).
      pose proof (hw' := typing_conv_type wfΣ hw hc).
      pose proof (c' := conv_retarget (wfΣ := wfΣ) c ha').
      destruct (ih (Δ ,, vass na sd T) (a :: σ) (a :: σ') args0 ws0 (prefix_tail_wf hwf)
        (prefix_extend hsub (sq ha) (sq ha') (sq (cumul_Refl typing Σ _ Conv _ _ ha))) (sq tl)) as [r].
      exact (sq (cumul_ctx_inst_ass_build (c', (ha', hw')) r)).
Qed.

(** B1.  [template_compare_prefix_sound], one budget at a time. *)
Theorem lv_telescope_step n :
  @lv_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  @lv_telescope cf _ Σ declarations oracle P n ->
  @lv_telescope cf _ Σ declarations oracle P (S n).
Proof.
  intros terms tail Γ Γv tel Δ s s' args args' ws ws' vals xs ys ok hsub hwf hleft hright hvals hlets hxs hys ij j hinj computed.
  pose proof (same := proj1 (proj2 ok)). pose proof (cok := proj1 ok).
  destruct hleft as [hl], hright as [hr].
  destruct tel as [|decl tel].
  - pose proof (cumul_ctx_inst_nil_inv hl) as [-> _].
    pose proof (cumul_ctx_inst_nil_inv hr) as [-> _].
    exact (sq (cumul_ctx_inst_nil _ _)).
  - destruct decl as [na [body|] T sd].
    + cbn [trans_local map] in computed, hinj. rw (vtelescope_cons _ _ _ _ _ ij _ _ _ hinj) in computed.
      cbn [trans_local map trans_decl option_map TemplateBasicAst.decl_body vdef decl_body] in computed.
      destruct (L.inject P #|Γv| vals (trans body)) as [bv|] eqn:inj; [|discriminate computed].
      rw same in inj.
      destruct (tail Γ Γv tel (Δ ,, vdef na sd body T) (subst0 s body :: s) (subst0 s' body :: s')
        args args' ws ws' (bv :: vals) xs ys ok
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf)
        (sq (cumul_ctx_inst_def_step hl)) (sq (cumul_ctx_inst_def_step hr))
        (env_holds_cons P Γ Δ vals s (vdef na sd body T) bv _ hvals (fun e => ltac:(discriminate e)))
        (env_lets_vdef P _ _ _ _ _ _ _ _ hlets inj) hxs hys _ _ (inj_ok_tail P _ _ ij _ hinj) computed) as [r].
      exact (sq (cumul_ctx_inst_def_build r)).
    + destruct xs as [|x xs]; [vrows_in computed; cbn in computed; discriminate computed|].
      destruct ys as [|y ys]; [vrows_in computed; cbn in computed; discriminate computed|].
      destruct (cumul_ctx_inst_ass_step hl) as [a [args0 [wa [ws0 [-> [-> [[c [ha0 hwa]] tl]]]]]]].
      destruct (cumul_ctx_inst_ass_step hr) as [a' [args0' [wa' [ws0' [-> [-> [[c' [ha'1 hwa']] tr]]]]]]].
      inversion hxs as [|? ? ? ? hx hxs']; subst.
      inversion hys as [|? ? ? ? hy hys']; subst.
      cbn [trans_local map] in computed, hinj. rw (vtelescope_cons _ _ _ _ _ ij _ _ _ hinj) in computed.
      cbn [trans_local map trans_decl option_map TemplateBasicAst.decl_body
        TemplateBasicAst.decl_type TemplateBasicAst.decl_name vass decl_body decl_type decl_name] in computed.
      destruct (L.inject P #|Γv| vals (trans T)) as [ty|] eqn:inj; [|discriminate computed].
      rw same in inj.
      unfold template_and in computed.
      destruct (vcompare universes oracle P n Γv ty (template_relevance_sort na.(binder_relevance)) x y) as [[]|] eqn:head_test; try discriminate computed.
      destruct hwf as [hw].
      pose proof (hT := prefix_head_sorted (sq hw)).
      pose proof hT as [hT0]. pose proof hsub as [hs].
      destruct (L.inject_holds env P Γ vals s Δ T (tSort sd) ty cok hvals hlets
        (conv_subslet2_left hs) hT0 inj) as [[uT [meaning convT]]].
      cbn in convT.
      destruct (prefix_right_head (sq wfΣ) hsub hT (sq hwa')) as [hwa'L].
      destruct (prefix_right_head (sq wfΣ) hsub hT (sq ha'1)) as [ha'0].
      pose proof (sorted := (cumul_typing wfΣ _ Conv _ _ _ convT).2).
      destruct (terms _ _ _ _ _ _ _ _ _ _ ok sorted (prefix_head_relevance hw)
        (typing_conv_type wfΣ hwa convT) (typing_conv_type wfΣ hwa'L convT)
        meaning hx hy head_test) as [conv0].
      (* wa ≡ wa', then wa ≡ a' and a ≡ a', all at the declared type *)
      pose proof (mid := conv_retarget (wfΣ := wfΣ) conv0 hwa).
      pose proof (wa_a' := value_trans_chain wfΣ mid
        (conv_retarget (wfΣ := wfΣ) (cumul_Sym _ _ _ Conv _ _ _ c') hwa'L)).
      pose proof (conv := value_trans_chain wfΣ c wa_a').
      pose proof (refl := conv_subslet2_refl (conv_subslet2_left hs)).
      pose proof (hwf' := prefix_tail_wf (sq hw)).
      destruct (tail Γ Γv tel (Δ ,, vass na sd T) (wa :: s) (a' :: s') args0 args0' ws0 ws0'
        (x :: vals) xs ys ok
        (prefix_extend hsub (sq hwa) (sq ha'1) (sq wa_a')) hwf'
        (cumul_ctx_inst_resubst hwf'
          (prefix_extend (sq refl) (sq ha0) (sq hwa) (sq c)) (sq tl))
        (sq tr)
        (env_holds_cons P Γ Δ vals s _ x wa hvals (fun _ => hx))
        (env_lets_vass P _ _ _ _ _ _ _ hlets) hxs' hys' _ _ (inj_ok_tail P _ _ ij _ hinj) computed) as [r0].
      destruct (cumul_ctx_inst_resubst hwf'
        (prefix_extend (sq refl) (sq hwa) (sq ha0) (sq (cumul_Sym _ _ _ Conv _ _ _ c))) (sq r0)) as [r].
      exact (sq (cumul_ctx_inst_ass_build (conv, (ha0, ha'0)) r)).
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

(** The projections' values only have an ORIGIN ([inject_holds]): each
    value holds a witness convertible to the projection, at some type. *)
Definition proj_witnesses Γ (ps : list L.value) (projs : list term) : Type :=
  ∑ ws, Forall2 (fun v t => holds P Γ v t) ps ws ×
    All2 (fun p w => ∑ B, cumulSpec0 typing Σ Γ Conv p w B) projs ws.

Lemma vprojs_holds_rec Γ na sA A i npars u0 pars t v (projs : list projection_body) start ps :
  holds P Γ v t -> subslet Σ Γ [t] [vass na sA A] ->
  (forall j pd, nth_error projs j = Some pd -> ∑ T, typing Σ (Γ ,,, [vass na sA A])
     (tProj (mkProjection i npars (start + j)) u0 (map (lift0 1) pars) (subst_instance u0 pd.(proj_sort)) (tRel 0)) T) ->
  monad_map (fun k => L.inject P #|Γ| [v] (Ast.tProj (mkProjection i npars k) (Ast.tRel 0)))
    (seq start #|projs|) = Some ps ->
  ∥ proj_witnesses Γ ps
    (mapi_rec (fun k pd => tProj (mkProjection i npars k) u0 pars (subst_instance u0 pd.(proj_sort)) t)
      projs start) ∥.
Proof.
  intros held slet. induction projs as [|pd projs ih] in start, ps |- *; cbn [length seq monad_map mapi_rec];
    intro typed.
  - intros [= <-]. exact (sq ([]; (Forall2_nil _, All2_nil))).
  - destruct (L.inject P #|Γ| [v] _) as [w|] eqn:inj; [|discriminate].
    destruct (monad_map _ (seq (S start) #|projs|)) as [rest|] eqn:more; [|discriminate].
    intros [= <-].
    destruct (ih (S start) rest) as [[ws [hws cws]]].
    { intros j pd' hj.
      destruct (typed (S j) pd' hj) as [T hT]. rw Nat.add_succ_r in hT. exact (T; hT). }
    { exact more. }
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
    destruct (L.inject_holds env P Γ [v] [t] [vass na sA A] _ B w (L.holds_ctx P Γ v t held)
      (env_holds_of_Forall2 P Γ _ [v] [t] (Forall2_cons _ _ held (Forall2_nil _)))
      (env_lets_vass P _ [] [] v na sA A (env_lets_nil P _ []))
      slet hB inj) as [[wt [heldw convw]]].
    rw inst in convw.
    exact (sq (wt :: ws; (Forall2_cons _ _ heldw hws, All2_cons (_; convw) cws))).
Qed.

Lemma vprojs_holds Γ na sA A i md id u0 pars t v ps :
  holds P Γ v t -> subslet Σ Γ [t] [vass na sA A] ->
  (forall k pd, nth_error id.(ind_projs) k = Some pd -> ∑ T, typing Σ (Γ ,,, [vass na sA A])
     (tProj (mkProjection i md.(ind_npars) k) u0 (map (lift0 1) pars) (subst_instance u0 pd.(proj_sort)) (tRel 0)) T) ->
  vprojs P #|Γ| i md.(ind_npars) #|id.(ind_projs)| v = Some ps ->
  ∥ proj_witnesses Γ ps (PCUICCumulativitySpec.record_projections i md id u0 pars t) ∥.
Proof. intros held slet typed computed. exact (vprojs_holds_rec Γ na sA A i _ u0 pars t v _ 0 ps held slet typed computed). Qed.

(** A typed argument list against a pointwise related one (equal, or
    convertible at some type) walks the telescope two-sided. *)
Lemma cumul_ctx_inst_of_pointwise {Γ l l' tel} :
  ctx_inst (typing Σ) Γ l tel ->
  All2 (fun p w => (p = w) + ∑ B, cumulSpec0 typing Σ Γ Conv p w B) l l' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ l l' tel.
Proof.
  intro h. induction h as [|na sd T i inst Ξ hi h ih|na sd b T inst Ξ h ih] in l' |- *; intro rel.
  - depelim rel. constructor.
  - depelim rel. constructor; [|exact (ih _ rel)].
    destruct s as [<-|[B c]].
    + exact (cumul_Refl typing Σ _ Conv _ _ hi, (hi, hi)).
    + pose proof (c' := conv_retarget (wfΣ := wfΣ) c hi).
      exact (c', (hi, (cumul_typing wfΣ _ Conv _ _ _ c').2)).
  - constructor. exact (ih _ rel).
Qed.

Lemma cumul_ctx_inst_empty_unmove {R Γ tel args args'}
    (h : ∥ cumul_ctx_inst R Γ args args' tel ∥) :
    ∥ cumul_ctx_inst R Γ args args' (subst_telescope [] 0 tel) ∥.
Proof. rw subst_telescope_empty. exact h. Qed.

(** The parameters against themselves, the projections against their
    witnesses. *)
Lemma record_side_walk {Γ args projs ws tel} :
  ctx_inst (typing Σ) Γ (args ++ projs) tel ->
  All2 (fun p w => ∑ B, cumulSpec0 typing Σ Γ Conv p w B) projs ws ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (args ++ projs) (args ++ ws) (subst_telescope [] 0 tel) ∥.
Proof.
  intros h c. apply cumul_ctx_inst_empty_unmove. apply sq.
  apply (cumul_ctx_inst_of_pointwise h). apply All2_app.
  - exact (All2_refl args (fun _ => inl eq_refl)).
  - exact (All2_impl c (fun _ _ x => inr x)).
Qed.

(** B2.  Record η at a record type: the parameters and the two sides'
    projections walk the constructor's telescope
    ([template_record_walk_sound] on values). *)
Theorem vcompare_record_eta_sound n :
  @lv_telescope cf _ Σ declarations oracle P n ->
  forall Γ Γv U s t u vU vt vu i u0 K md id cd args p1 p2,
  vctx_ok P Γv Γ -> typing Σ Γ U (tSort s) -> typing Σ Γ t U -> typing Σ Γ u U ->
  holds P Γ vU U -> whnfd P vU -> L.view P vU = (HInd i u0, K) ->
  holds P Γ vt t -> holds P Γ vu u ->
  template_inductive declarations i = Some (md, id) -> template_eta_record id = true ->
  nth_error id.(Ast.Env.ind_ctors) 0 = Some cd -> vsplit_args K = Some args ->
  vprojs P #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| vt = Some p1 ->
  vprojs P #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| vu = Some p2 ->
  forall ij, inj_ok P (template_constructor_telescope i u0 md cd) ij 0 ->
  vtelescope universes oracle P n Γv [] (template_constructor_telescope i u0 md cd)
    ij 0 (args ++ p1) (args ++ p2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u U ∥.
Proof.
  intros tele Γ Γv U s t u vU vt vu i u0 K md id cd args p1 p2 ok sorted left right mU [m fixed] viewU mt mu
    lookup raw_record ctor split projs1 projs2 ij hinj computed.
  pose proof (same := proj1 (proj2 ok)).
  destruct (view_holds_at wfΣ hInj translated m P Γ vU U _ _ mU fixed viewU) as [[vo] _].
  depelim vo.
  { match goal with h : L.head_of _ _ _ (HInd _ _) |- _ => inversion h end. }
  all: try (match goal with H : HInd _ _ = _ |- _ => discriminate H end).
  match goal with H : HInd _ _ = HInd _ _ |- _ => injection H as e1 e2; subst i0 u1 end.
  rename args0 into args_t, f into hvs, f0 into fr.
  destruct (node_view Γ _ U _ vs K0 args (fun zs T => ind_spine_nil Γ i u0 args_t zs T) sorted fr
    (vsplit_vnorm _ _ split)) as [-> ->].
  destruct (inversion_tInd sorted) as [md' [id' [context [declared [instance walk]]]]].
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared) as [[rawmd [rawid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rw lookup' in lookup. injection lookup as <- <-.
  pose proof (record := eq_trans (eq_sym (template_translated_eta_record _ _ _ _ _ _ body)) raw_record).
  destruct (eta_record_inv record) as [cd' [constructors [indices rest]]].
  assert (constructor : declared_constructor Σ (i, 0) md' id' cd').
  { split; [exact declared|now rw constructors]. }
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) constructors in ctor.
  cbn [map nth_error] in ctor. injection ctor as <-.
  rw (template_constructor_telescope_trans (Σ := Σ) i md' cd' rawmd u0 block
    (annotated_scrutinee_instance (proj1 constructor) left)) in computed, hinj.
  rw same (template_translated_npars _ _ _ block)
    (template_translated_projections _ _ _ _ _ _ body) length_map in projs1.
  rw same (template_translated_npars _ _ _ block)
    (template_translated_projections _ _ _ _ _ _ body) length_map in projs2.
  set (Ξ := [vass (mkBindAnn nAnon (relevance_of_sort s)) s (tInd i u0 args_t)]).
  assert (slet1 : subslet Σ Γ [t] Ξ).
  { econstructor; [constructor|]. now rw subst_empty. }
  assert (slet2 : subslet Σ Γ [u] Ξ).
  { econstructor; [constructor|]. now rw subst_empty. }
  destruct (vprojs_holds Γ _ _ _ i md' id' u0 args_t t vt p1 mt slet1
    (proj_open_typing constructor indices sorted) projs1) as [[ws1 [hp1 cp1]]].
  destruct (vprojs_holds Γ _ _ _ i md' id' u0 args_t u vu p2 mu slet2
    (proj_open_typing constructor indices sorted) projs2) as [[ws2 [hp2 cp2]]].
  destruct (record_eta_walk (sq wfΣ) constructor record (sq left)) as [walk1].
  destruct (record_eta_walk (sq wfΣ) constructor record (sq right)) as [walk2].
  apply (record_eta_conversion_walk (sq wfΣ) constructor record (sq left) (sq right)).
  apply cumul_ctx_inst_empty_move.
  exact (tele Γ Γv (List.rev (cstr_telescope i md' cd' u0)) [] [] [] _ _ _ _ [] _ _ ok conv_subslet2_empty
    (record_eta_telescope_wf (sq wfΣ) constructor (sq left))
    (record_side_walk walk1 cp1) (record_side_walk walk2 cp2)
    (env_holds_of_Forall2 P Γ [] [] [] (Forall2_nil _)) (env_lets_nil P _ [])
    (Forall2_app hvs hp1) (Forall2_app hvs hp2) ij 0 hinj computed).
Qed.

(** The view of a held saturated node (inductive or constructor head). *)
Lemma ind_node Γ w t T i u K a :
  holds P Γ w t -> whnfd P w -> typing Σ Γ t T -> L.view P w = (HInd i u, K) ->
  vsplit_args (vnorm K) = Some a ->
  exists args, t = tInd i u args /\ Forall2 (fun v x => holds P Γ v x) a args.
Proof.
  intros held [m fixed] typed vw split.
  destruct (view_holds_at wfΣ hInj translated m P Γ w t _ _ held fixed vw) as [[vo] _].
  depelim vo.
  { match goal with h : L.head_of _ _ _ (HInd _ _) |- _ => inversion h end. }
  all: try (match goal with H : HInd _ _ = _ |- _ => discriminate H end).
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
  destruct (view_holds_at wfΣ hInj translated m P Γ w t _ _ held fixed vw) as [[vo] _].
  depelim vo.
  { match goal with h : L.head_of _ _ _ (HConstruct _ _ _) |- _ => inversion h end. }
  all: try (match goal with H : HConstruct _ _ _ = _ |- _ => discriminate H end).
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
  @lv_telescope cf _ Σ declarations oracle P n ->
  forall Γ Γv t u T U w1 w2 i u1 u2 K1 K2 md id a1 a2,
  vctx_ok P Γv Γ -> whnfd P w1 -> whnfd P w2 -> typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HInd i u1, K1) -> L.view P w2 = (HInd i u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_inductive declarations i = Some (md, id) ->
  vsplit_args (vnorm K1) = Some a1 -> vsplit_args (vnorm K2) = Some a2 ->
  forall ij, inj_ok P (template_inductive_telescope u1 md id) ij 0 ->
  vtelescope universes oracle P n Γv [] (template_inductive_telescope u1 md id) ij 0 a1 a2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros tele Γ Γv t u T U w1 w2 i u1 u2 K1 K2 md id a1 a2 ok wh1 wh2 left right m1 m2 view1 view2
    compared lookup split1 split2 ij hinj computed.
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
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared) as [[rawmd [rawid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rw lookup' in lookup. injection lookup as <- <-.
  rw (template_inductive_telescope_trans _ _ _ _ _ u1 block body) in computed, hinj.
  destruct (cumul_ctx_inst_empty_move
    (tele Γ Γv (List.rev (ind_telescope md' id' u1)) [] [] [] args1 args2 args1 args2 [] a1 a2 ok conv_subslet2_empty
      wf_tel (cumul_ctx_inst_empty_unmove (sq (cumul_ctx_inst_refl_typed left_args)))
      (cumul_ctx_inst_empty_unmove (sq (cumul_ctx_inst_refl_typed right_at_left)))
      (env_holds_of_Forall2 P Γ [] [] [] (Forall2_nil _)) (env_lets_nil P _ [])
      hargs1 hargs2 ij 0 hinj computed)) as [walked].
  sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
  eapply cumul_Ind; try eassumption.
  exact (cumul_ctx_inst_impl walked (fun _ _ _ d => d.1)).
Qed.

Theorem vneutral_construct_sound n :
  @lv_telescope cf _ Σ declarations oracle P n ->
  forall Γ Γv t u T U w1 w2 i k u1 u2 K1 K2 md cd a1 a2,
  vctx_ok P Γv Γ -> whnfd P w1 -> whnfd P w2 -> typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HConstruct i k u1, K1) -> L.view P w2 = (HConstruct i k u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_constructor declarations i k = Some (md, cd) ->
  vsplit_args (vnorm K1) = Some a1 -> vsplit_args (vnorm K2) = Some a2 ->
  forall ij, inj_ok P (template_constructor_telescope i u1 md cd) ij 0 ->
  vtelescope universes oracle P n Γv [] (template_constructor_telescope i u1 md cd) ij 0 a1 a2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros tele Γ Γv t u T U w1 w2 i k u1 u2 K1 K2 md cd a1 a2 ok wh1 wh2 left right m1 m2 view1 view2
    compared lookup split1 split2 ij hinj computed.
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
  destruct (StagedAgree.agree_declared_constructor wfΣ translated declared) as [rawmd [block lookup']].
  rw lookup' in lookup. injection lookup as <- <-.
  rw (template_constructor_telescope_trans (Σ := Σ) i md' cd' rawmd u1 block cu) in computed, hinj.
  destruct (cumul_ctx_inst_empty_move
    (tele Γ Γv (List.rev (cstr_telescope i md' cd' u1)) [] [] [] args1 args2 args1 args2 [] a1 a2 ok conv_subslet2_empty
      wf_tel (cumul_ctx_inst_empty_unmove (sq (cumul_ctx_inst_refl_typed left_args)))
      (cumul_ctx_inst_empty_unmove (sq (cumul_ctx_inst_refl_typed right_at_left)))
      (env_holds_of_Forall2 P Γ [] [] [] (Forall2_nil _)) (env_lets_nil P _ [])
      hargs1 hargs2 ij 0 hinj computed)) as [walked].
  sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
  eapply cumul_Construct; try eassumption.
  exact (cumul_ctx_inst_impl walked (fun _ _ _ d => d.1)).
Qed.


(** ** Recursive blocks *)

Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).

(** A component of a block's value and the PCUIC definition it stands
    for, the body closure under the context [Δ0] ([block_of]'s, the
    block's own [fix_context]). *)
Definition comp_held (Γ Δ0 : context) (c : aname * L.value * nat * L.value) (d : def sort term) : Prop :=
  let '(na, ty, r, b) := c in
  na = d.(dname) /\ r = d.(rarg) /\ holds P Γ ty d.(dtype) /\ holds_clos P Γ b Δ0 d.(dbody).

Lemma Forall2_of_nth {A B} (R : A -> B -> Prop) (l : list A) (l' : list B) :
  #|l| = #|l'| -> (forall k a b, nth_error l k = Some a -> nth_error l' k = Some b -> R a b) -> Forall2 R l l'.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|b l']; cbn; try discriminate; intros len h.
  - constructor.
  - constructor; [exact (h 0 a b eq_refl eq_refl)|].
    apply ih; [lia|]. intros k a' b'. exact (h (S k) a' b').
Qed.

Lemma block_comps Γ m ds : block_of Γ m ds -> Forall2 (comp_held Γ (fix_context ds)) m ds.
Proof.
  intros [len nth]. apply Forall2_of_nth; [exact len|].
  intros k [[[na ty] r] b] d hm hd. exact (nth k na ty r b d hm hd).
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

Lemma vctx_ok_block Γ Γv Δ0 (m : list (aname * L.value * nat * L.value)) ds
  (ok : vctx_ok P Γv Γ) (held : Forall2 (comp_held Γ Δ0) m ds) (wf : wf_local Σ (Γ ,,, fix_context ds)) :
  vctx_ok P (List.rev (map (fun '(_, ty, _, _) => ty) m) ++ Γv) (Γ ,,, fix_context ds).
Proof.
  destruct ok as [cok [same entries]].
  pose proof (len := Forall2_length held).
  pose proof (assum := assumptions_fix_context ds).
  split; [exact (ctx_ok_assumptions Γ _ cok assum)|].
  split.
  { rw length_app List.length_rev length_map. unfold app_context. rw length_app fix_context_length. lia. }
  intros i v decl iv idecl.
  pose proof (hT := unlift_TypUniv (All_local_env_nth_error_weaken wfΣ wf idecl)).
  change (typing Σ (Γ ,,, fix_context ds) (lift0 (S i) (decl_type decl)) (tSort (decl_sort decl))) in hT.
  unfold app_context in idecl.
  destruct (Nat.ltb i #|m|) eqn:lt.
  - apply sq. exists (lift0 (S i) (decl_type decl)), (decl_sort decl).
    split; [|exact (cumul_Refl typing Σ _ Conv _ _ hT)].
    apply Nat.ltb_lt in lt.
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
    destruct (entries _ _ _ iv idecl) as [[U [s0 [h c]]]].
    pose proof (lifted := L.holds_lift env P Γ (fix_context ds) v _ h assum wf).
    pose proof (cl := typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ c).1).
    pose proof (c1 := weakening_cumulSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := fix_context ds) wf cl c).
    cbn [lift length lift_context fold_context_k List.rev mapi mapi_rec app_context app] in c1.
    rw fix_context_length in lifted c1.
    rw (simpl_lift _ _ 0 _ 0) in c1; [lia|lia|].
    replace (#|ds| + S (i - #|m|))%nat with (S i) in c1 by lia.
    sq. exists (lift0 #|ds| U), s0. split; [exact lifted|exact c1].
Qed.

(** *** The two passes of [vblock] *)

Section Passes.
Variables (n : nat) (Γv : list L.value).

Fixpoint btypes (ds es : list (aname * L.value * nat * L.value)) : option bool :=
      match ds, es with
      | [], [] => Some true
      | (na, ty, r, _) :: ds, (na', ty', r', _) :: es =>
        if Nat.eqb r r' && eqb na.(binder_relevance) na'.(binder_relevance) then
          vtypes universes oracle P n Γv ty ty' &&? btypes ds es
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
        vcompare universes oracle P n Γv' ty (template_relevance_sort na.(binder_relevance)) v1 v2 &&? bbodies ds es
      | _, _ => Some false
      end.
End Passes.

Lemma vblock_S_passes n (Γv : list L.value) (m1 m2 : list (aname * L.value * nat * L.value)) :
  vblock universes oracle P (S n) Γv m1 m2 =
  btypes n Γv m1 m2 &&?
  bbodies n (map (fun i => L.fresh P (#|Γv| + i)) (seq 0 #|m1|))
    (List.rev (map (fun '(_, ty, _, _) => ty) m1) ++ Γv) m1 m2.
Proof. rewrite vblock_S. reflexivity. Qed.

(** [vblock]'s soundness at one budget: the two blocks decode to the
    blocks of typed recursive nodes. *)
Definition lv_block (fuel : nat) : Prop :=
  forall Γ Γv ds es m1 m2, vctx_ok P Γv Γ ->
  ∥ wf_local Σ (Γ ,,, fix_context ds) ∥ -> ∥ wf_local Σ (Γ ,,, fix_context es) ∥ ->
  ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥ ->
  ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ∥ ->
  ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥ ->
  ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥ ->
  block_of Γ m1 ds -> block_of Γ m2 es ->
  vblock universes oracle P fuel Γv m1 m2 = Some true ->
  ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) (compare_sort Σ Conv) Γ ds es ∥.

Lemma btypes_sound n Γ Γv Δ1 Δ2
  (types : @lv_neutrals cf _ Σ declarations P (vtypes universes oracle P n))
  (ok : vctx_ok P Γv Γ) :
  forall m1 ds, Forall2 (comp_held Γ Δ1) m1 ds -> forall m2 es, Forall2 (comp_held Γ Δ2) m2 es ->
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
    destruct (vtypes universes oracle P n Γv ty ty') as [[]|] eqn:test; try discriminate.
    destruct c1 as [-> [-> [hty _]]]. destruct c2 as [-> [-> [hty' _]]].
    inversion lt as [|? ? ld lt']; subst. inversion rt as [|? ? rd rt']; subst.
    destruct (def_type_typing (sq ld)) as [tyd]. destruct (def_type_typing (sq rd)) as [tye].
    destruct (types _ _ _ _ _ _ _ _ ok tyd tye hty hty' test) as [conv].
    pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj (cumul_typing wfΣ _ Conv _ _ _ conv).2 tye).
    destruct (ih _ _ h2 lt' rt' computed) as [rest].
    exact (sq (All2_cons (conv, (er, (ea, sorts))) rest)).
Qed.

Lemma fresh_args_length d (Δ Δ' : context) : #|Δ| = #|Δ'| -> L.fresh_args P d Δ = L.fresh_args P d Δ'.
Proof. intro e. unfold L.fresh_args. now rw e. Qed.

Lemma bbodies_sound n Γ ds es
  (terms : @lv_terms cf _ Σ declarations P (vcompare universes oracle P n))
  (hwf : wf_local Σ (Γ ,,, fix_context ds)) (hwf' : wf_local Σ (Γ ,,, fix_context es))
  (cc : conv_ctx Σ (Γ ,,, fix_context ds) (Γ ,,, fix_context es))
  (len : #|ds| = #|es|)
  Γv' (ok' : vctx_ok P Γv' (Γ ,,, fix_context ds)) :
  forall m1 ds', Forall2 (comp_held Γ (fix_context ds)) m1 ds' ->
  forall m2 es', Forall2 (comp_held Γ (fix_context es)) m2 es' ->
  All2 (fun d e => typing Σ (Γ ,,, fix_context ds) d.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context es) e.(dbody) (lift0 #|fix_context es| e.(dtype)) ×
                  typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) (tSort d.(dsort)) ×
                  (Sort.is_sprop (template_relevance_sort d.(dname).(binder_relevance)) = Sort.is_sprop d.(dsort)))
    ds' es' ->
  bbodies n (L.fresh_args P #|Γ| (fix_context ds)) Γv' m1 m2 = Some true ->
  ∥ All2 (fun d e => cumulSpec0 typing Σ (Γ ,,, fix_context ds) Conv d.(dbody) e.(dbody)
      (lift0 #|fix_context ds| d.(dtype))) ds' es' ∥.
Proof.
  pose proof (assum := assumptions_fix_context ds).
  pose proof (assum' := assumptions_fix_context es).
  assert (fresh_eq : L.fresh_args P #|Γ| (fix_context ds) = L.fresh_args P #|Γ| (fix_context es)).
  { apply fresh_args_length. now rw !fix_context_length. }
  intros m1 ds' h1. induction h1 as [|[[[na ty] r] b] d m1 ds' c1 h1 ih]; intros m2 es' h2 pairs computed.
  - destruct h2 as [|c e m2 es0 c2 h2]; [exact (sq All2_nil)|].
    destruct c as [[[? ?] ?] ?]. discriminate computed.
  - destruct h2 as [|[[[na' ty'] r'] b'] e m2 es' c2 h2]; [discriminate computed|].
    inversion pairs as [|? ? ? ? [td [te_own [te [sorted rel]]]] pairs']; subst.
    cbn [bbodies] in computed.
    destruct (L.apply n P b (L.fresh_args P #|Γ| (fix_context ds))) as [v1|] eqn:a1; [|discriminate].
    destruct (L.apply n P b' (L.fresh_args P #|Γ| (fix_context ds))) as [v2|] eqn:a2; [|discriminate].
    unfold template_and in computed.
    destruct (vcompare universes oracle P n Γv' ty
      (template_relevance_sort na.(binder_relevance)) v1 v2) as [[]|] eqn:test; try discriminate.
    destruct c1 as [-> [_ [hty cl1]]]. destruct c2 as [_ [_ [_ cl2]]].
    rw fresh_eq in a2.
    destruct (L.closure_enter_holds env n P Γ (fix_context ds) b _ _ v1 cl1 assum hwf td a1) as [[u1 [hu1 cu1]]].
    destruct (L.closure_enter_holds env n P Γ (fix_context es) b' _ _ v2 cl2 assum' hwf' te_own a2) as [[u2 [hu2 cu2]]].
    pose proof (hu2' := L.holds_conv_ctx env P _ _ v2 u2 hu2 (proj1 ok') hwf cc).
    pose proof (cu2' := conv_retarget (wfΣ := wfΣ)
      (context_conversion_cumulSpec0 (wfΣ := wfΣ) cc hwf cu2) te).
    pose proof (hA := L.holds_lift env P Γ (fix_context ds) ty _ hty assum hwf).
    pose proof (tu1 := (cumul_typing wfΣ _ Conv _ _ _ cu1).2).
    pose proof (tu2 := (cumul_typing wfΣ _ Conv _ _ _ cu2').2).
    destruct (terms _ _ _ _ _ _ _ _ _ _ ok' sorted rel tu1 tu2 hA hu1 hu2' test) as [c12].
    pose proof (whole := value_trans_chain wfΣ cu1 (value_trans_chain wfΣ c12 (cumul_Sym _ _ _ Conv _ _ _ cu2'))).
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
  @lv_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  @lv_neutrals cf _ Σ declarations P (vtypes universes oracle P n) ->
  lv_block (S n).
Proof.
  intros terms types Γ Γv ds es m1 m2 ok [hwf] [hwf'] [lt] [rt] [lb] [rb] bo1 bo2 computed.
  pose proof (held1 := block_comps Γ m1 ds bo1). pose proof (held2 := block_comps Γ m2 es bo2).
  rw vblock_S_passes in computed. unfold template_and in computed.
  destruct (btypes n Γv m1 m2) as [[]|] eqn:tys; try discriminate.
  destruct (btypes_sound n Γ Γv _ _ types ok m1 ds held1 m2 es held2 lt rt tys) as [typesok].
  pose proof (len1 := Forall2_length held1). pose proof (len2 := Forall2_length held2).
  pose proof (lenT := All2_length typesok).
  assert (pairs : ∥ All2 (fun d e => typing Σ (Γ ,,, fix_context ds) d.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context es) e.(dbody) (lift0 #|fix_context es| e.(dtype)) ×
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
    destruct (def_body_typing (sq (All_nth_error _ _ _ _ _ rb at_right))) as [rown].
    exact (sq (ld, (rown, (rd, (lifted, template_binder_relevance_sort declared))))). }
  destruct pairs as [pairs].
  assert (exs : map (fun i => L.fresh P (#|Γv| + i)) (seq 0 #|m1|) = L.fresh_args P #|Γ| (fix_context ds)).
  { unfold L.fresh_args. rw fix_context_length -len1 (proj1 (proj2 ok)). reflexivity. }
  rw exs in computed.
  destruct (recursive_contexts_conv (sq wfΣ) (sq hwf) (sq (All2_impl typesok
    (fun d e '(converted, (_, (annots, sorts))) =>
      (converted, ((cumul_typing wfΣ _ Conv _ _ _ converted).2, (annots, sorts))))))) as [cc].
  destruct (bbodies_sound n Γ ds es terms hwf hwf' cc lenT
    _ (vctx_ok_block Γ Γv _ m1 ds ok held1 hwf) m1 ds held1 m2 es held2 pairs computed) as [bodies].
  apply sq. unfold cumul_mfixpoint.
  eapply All2_impl; [exact (All2_prod _ _ _ _ typesok bodies)|].
  intros d e [[converted [rarg [annots sorts]]] body].
  exact (converted, (body, (rarg, (annots, sorts)))).
Qed.


(** *** Fixpoint and cofixpoint heads in the neutral comparison *)

(** The view of a held recursive head: the term's own block node,
    the head value holding it, the frames annotated. *)
Lemma fix_node Γ w t m0 idx K :
  holds P Γ w t -> whnfd P w -> L.view P w = (HFix m0 idx, K) ->
  ∥ ∑ ds B, typing Σ Γ (tFix ds idx) B × block_of Γ m0 ds × holds P Γ (L.head P w) (tFix ds idx) ×
      frames_of Γ (tFix ds idx) K t ∥.
Proof.
  intros held [m fixed] vw.
  destruct (view_holds_at wfΣ hInj translated m P Γ w t _ _ held fixed vw) as [[vo] _].
  depelim vo.
  { match goal with h : L.head_of _ _ _ (HFix _ _) |- _ => inversion h end. }
  1,2: match goal with H : _ |- _ => discriminate H end.
  try match goal with H : HFix _ _ = HFix _ _ |- _ => injection H as e1 e2; subst end.
  match goal with bo : block_of Γ _ ?ds, tx : typing _ _ (tFix ?ds _) ?B, hx : holds P Γ _ (tFix ?ds _),
    fr : frames_of Γ (tFix ?ds _) _ _ |- _ => exact (sq (ds; (B; (tx, (bo, (hx, fr)))))) end.
Qed.

Lemma cofix_node Γ w t m0 idx K :
  holds P Γ w t -> whnfd P w -> L.view P w = (HCoFix m0 idx, K) ->
  ∥ ∑ ds B, typing Σ Γ (tCoFix ds idx) B × block_of Γ m0 ds × holds P Γ (L.head P w) (tCoFix ds idx) ×
      frames_of Γ (tCoFix ds idx) K t ∥.
Proof.
  intros held [m fixed] vw.
  destruct (view_holds_at wfΣ hInj translated m P Γ w t _ _ held fixed vw) as [[vo] _].
  depelim vo.
  2,3,4: match goal with H : _ |- _ => discriminate H end.
  match goal with h : L.head_of _ _ ?x (HCoFix _ _) |- _ => inversion h; subst end.
  match goal with bo : block_of Γ _ ?ds, tx : typing _ _ (tCoFix ?ds _) ?B, hx : holds P Γ _ (tCoFix ?ds _),
    fr : frames_of Γ (tCoFix ?ds _) _ _ |- _ => exact (sq (ds; (B; (tx, (bo, (hx, fr)))))) end.
Qed.

Theorem vneutral_fix_sound n :
  lv_block n -> @lv_frames cf _ Σ declarations oracle P n ->
  forall Γ Γv t u T U f1 w1 w2 m1 m2 i K1 K2 na ty r b,
  vctx_ok P Γv Γ -> L.whnf f1 P w1 = Some w1 -> whnfd P w2 -> typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HFix m1 i, K1) -> L.view P w2 = (HFix m2 i, K2) ->
  vblock universes oracle P n Γv m1 m2 = Some true ->
  nth_error m1 i = Some (na, ty, r, b) ->
  vframes universes oracle P n Γv f1 w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros block frames Γ Γv t u T U f1 w1 w2 m1 m2 i K1 K2 na ty r b ok fixed1 wh2 tT uU mt mu view1 view2
    blocked comp computed.
  destruct (fix_node Γ w1 t m1 i K1 mt (ex_intro _ f1 fixed1) view1) as [[ds [B1 [tx1 [bo1 [hx1 fr1]]]]]].
  destruct (fix_node Γ w2 u m2 i K2 mu wh2 view2) as [[es [B2 [tx2 [bo2 [hx2 fr2]]]]]].
  destruct (inversion_tFix (wfΣ := wfΣ) tx1) as [decl [wfΓ [guard [selected [ltypes [lbodies [wfb hob]]]]]]].
  destruct (inversion_tFix (wfΣ := wfΣ) tx2) as [decl' [_ [guard' [selected' [rtypes [rbodies [wfb' hob']]]]]]].
  destruct (block Γ Γv ds es m1 m2 ok (fix_block_context_wf (sq wfΣ) (sq tx1))
    (fix_block_context_wf (sq wfΣ) (sq tx2)) (sq ltypes) (sq rtypes)
    (sq lbodies) (sq rbodies) bo1 bo2 blocked) as [mfix].
  pose proof (fF := type_Fix Σ Γ ds i decl wfΓ guard selected ltypes lbodies wfb hob).
  assert (conv : cumulSpec0 typing Σ Γ Conv (tFix ds i) (tFix es i) decl.(dtype)).
  { eapply cumul_Fix; eassumption. }
  destruct ((proj2 bo1) i na ty r b decl comp selected) as [_ [_ [mty _]]].
  exact (frames Γ Γv f1 w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) (tFix ds i) (tFix es i) decl.(dtype)
    (tFix ds i) t u T U ok computed (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty conv hx1 (cumul_Refl typing Σ Γ Conv _ _ fF)
    (sq (frames_vnorm _ _ _ _ fr1)) (sq (frames_vnorm _ _ _ _ fr2)) tT uU).
Qed.

Theorem vneutral_cofix_sound n :
  lv_block n -> @lv_frames cf _ Σ declarations oracle P n ->
  forall Γ Γv t u T U f1 w1 w2 m1 m2 i K1 K2 na ty r b,
  vctx_ok P Γv Γ -> L.whnf f1 P w1 = Some w1 -> whnfd P w2 -> typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HCoFix m1 i, K1) -> L.view P w2 = (HCoFix m2 i, K2) ->
  vblock universes oracle P n Γv m1 m2 = Some true ->
  nth_error m1 i = Some (na, ty, r, b) ->
  vframes universes oracle P n Γv f1 w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros block frames Γ Γv t u T U f1 w1 w2 m1 m2 i K1 K2 na ty r b ok fixed1 wh2 tT uU mt mu view1 view2
    blocked comp computed.
  destruct (cofix_node Γ w1 t m1 i K1 mt (ex_intro _ f1 fixed1) view1) as [[ds [B1 [tx1 [bo1 [hx1 fr1]]]]]].
  destruct (cofix_node Γ w2 u m2 i K2 mu wh2 view2) as [[es [B2 [tx2 [bo2 [hx2 fr2]]]]]].
  destruct (inversion_tCoFix (wfΣ := wfΣ) tx1) as [decl [wfΓ [guard [selected [ltypes [lbodies wfb]]]]]].
  destruct (inversion_tCoFix (wfΣ := wfΣ) tx2) as [decl' [_ [guard' [selected' [rtypes [rbodies wfb']]]]]].
  destruct (block Γ Γv ds es m1 m2 ok (cofix_block_context_wf (sq wfΣ) (sq tx1))
    (cofix_block_context_wf (sq wfΣ) (sq tx2)) (sq ltypes) (sq rtypes)
    (sq lbodies) (sq rbodies) bo1 bo2 blocked) as [mfix].
  pose proof (fF := type_CoFix Σ Γ ds i decl wfΓ guard selected ltypes lbodies wfb).
  assert (conv : cumulSpec0 typing Σ Γ Conv (tCoFix ds i) (tCoFix es i) decl.(dtype)).
  { eapply cumul_CoFix; eassumption. }
  destruct ((proj2 bo1) i na ty r b decl comp selected) as [_ [_ [mty _]]].
  exact (frames Γ Γv f1 w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) (tCoFix ds i) (tCoFix es i) decl.(dtype)
    (tCoFix ds i) t u T U ok computed (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty conv hx1 (cumul_Refl typing Σ Γ Conv _ _ fF)
    (sq (frames_vnorm _ _ _ _ fr1)) (sq (frames_vnorm _ _ _ _ fr2)) tT uU).
Qed.


(** ** WP-U7f3b (§2.6 D1): record η against a constructor ([veta])

    The kernel's [eta_expand_ind_stack]: the constructor's arguments
    (parameters, then fields) against its parameters and the other side's
    projections, along the constructor's telescope.  Both sides at one type
    [T] (the [rec] premise); the constructor's type is [tInd i u pars], so
    the other side has it too ([typing_unique_path]).  The fields are the
    constructor's projections ([projected_field_typing]), so the walk is
    that of the two η-expansions ([record_eta_conversion_walk]). *)
Lemma Forall2_firstn' {A B} (R : A -> B -> Prop) n l l' : Forall2 R l l' -> Forall2 R (firstn n l) (firstn n l').
Proof.
  intro h. induction h as [|a b l l' r h ih] in n |- *; destruct n; cbn; constructor; [exact r|exact (ih n)].
Qed.

(** The fields of a constructor of an η-record are its projections. *)
Lemma ctor_fields_projections {Γ i md id cd u1 args1}
  (hd : declared_constructor Σ (i, 0) md id cd) (eta : eta_record id = true)
  (cu : consistent_instance_ext Σ md.(ind_universes) u1)
  (walk : ctx_inst (typing Σ) Γ args1 (List.rev (cstr_telescope i md cd u1)))
  (tyc : typing Σ Γ (tConstruct i 0 u1 args1) (tInd i u1 (firstn md.(ind_npars) args1)))
  (hnode : cstr_node_type i md cd u1 args1 = tInd i u1 (firstn md.(ind_npars) args1)) :
  ∥ All2 (fun p w => ∑ B, cumulSpec0 typing Σ Γ Conv p w B)
    (PCUICCumulativitySpec.record_projections i md id u1 (firstn md.(ind_npars) args1) (tConstruct i 0 u1 args1))
    (skipn md.(ind_npars) args1) ∥.
Proof.
  destruct (eta_record_inv eta) as [cd0 [ctors [noidx nprojs]]].
  assert (ecd : cd0 = cd).
  { pose proof (h := proj2 hd). rw ctors in h. cbn in h. now injection h. }
  subst cd0.
  pose proof (npars := onNpars (on_declared_inductive (proj1 hd)).1).
  pose proof (len := ctx_inst_length walk).
  rw context_assumptions_rev in len.
  unfold cstr_telescope, app_context in len.
  rw context_assumptions_app !context_assumptions_subst_instance in len.
  rw ?context_assumptions_subst_context ?context_assumptions_subst_instance in len.
  assert (lenp : #|firstn md.(ind_npars) args1| = md.(ind_npars)).
  { rw length_firstn. lia. }
  pose proof (hip0 := declared_observer_inductive_walk (proj1 hd) tyc).
  assert (telescope : ind_telescope md id u1 = md.(ind_params)@[u1]).
  { now rw /ind_telescope noidx /app_context /=. }
  rw telescope in hip0.
  apply All2_of_nth.
  { unfold PCUICCumulativitySpec.record_projections. rw mapi_length length_skipn. lia. }
  intros k p w hp hw.
  unfold PCUICCumulativitySpec.record_projections in hp. rw nth_error_mapi in hp.
  destruct (nth_error (ind_projs id) k) as [pd|] eqn:hpd; [|discriminate hp]. cbn in hp. injection hp as <-.
  rw nth_error_skipn in hw.
  destruct (ind_projs id) as [|pd0 ps] eqn:eprojs; [destruct k; discriminate hpd|].
  pose proof (ho := (on_declared_inductive (proj1 hd)).2.(onProjections)).
  rw eprojs ctors in ho. cbn in ho.
  rw -eprojs in hpd.
  destruct (projected_field_typing (wfΣ := wfΣ) hd ho cu tyc lenp hip0 walk hnode eq_refl hpd hw) as [_ c].
  exact (sq (_; c)).
Qed.

(** §2.6 addendum 4: the helpers of [veta_sound] (fields only, parameters
    pre-filled, no side swap). *)
Lemma cstr_telescope_split ind md cd u :
  List.rev (cstr_telescope ind md cd u) = List.rev md.(ind_params)@[u] ++ List.rev cd.(cstr_args)@[u].
Proof. now rw /cstr_telescope /app_context List.rev_app_distr. Qed.

Lemma trans_local_firstn_skipn (A B : context) :
  firstn #|A| (trans_local (A ++ B)) = trans_local A /\ skipn #|A| (trans_local (A ++ B)) = trans_local B.
Proof.
  unfold trans_local. induction A as [|d A [ih1 ih2]]; cbn; [split; reflexivity|].
  split; [now f_equal|exact ih2].
Qed.

Lemma inj_ok_app P0 tl1 tl2 inj j :
  inj_ok P0 (tl1 ++ tl2) inj j -> inj_ok P0 tl1 inj j /\ inj_ok P0 tl2 inj (j + #|tl1|).
Proof.
  intro h. split.
  - intros k decl d env0 e. apply h. rw nth_error_app1; [apply nth_error_Some_length in e; exact e|exact e].
  - intros k decl d env0 e. rw -Nat.add_assoc. apply h. rw nth_error_app2; [lia|]. now rw Nat.add_comm Nat.add_sub.
Qed.

(** The parameter prefix [vprefill] builds: the parameters' values (the
    constructor's parameter arguments at the assumptions, the injected
    bodies at the lets) for the substitution [make_context_subst] makes. *)
Lemma vprefill_sound Γ inj (tel : context) : forall Δ s vals pars xs j vals' s',
  @L.env_holds cf _ Σ declarations P Γ Δ vals s -> L.env_lets P #|Γ| Δ vals ->
  Forall2 (fun v t => holds P Γ v t) xs pars ->
  inj_ok P (trans_local tel) inj j ->
  make_context_subst tel pars s = Some s' ->
  vprefill inj #|Γ| j vals (trans_local tel) xs = Some vals' ->
  @L.env_holds cf _ Σ declarations P Γ (Δ ,,, List.rev tel) vals' s' /\
  L.env_lets P #|Γ| (Δ ,,, List.rev tel) vals'.
Proof.
  induction tel as [|d tel ih]; intros Δ s vals pars xs j vals' s' hv hl hxs hinj ms pre.
  - cbn in pre. injection pre as <-. destruct pars; [|discriminate ms]. cbn in ms. injection ms as <-.
    rw /app_context /=. now split.
  - change (List.rev (d :: tel)) with (List.rev tel ++ [d]).
    rw /app_context -app_assoc. change ([d] ++ Δ) with (Δ ,, d). fold (app_context (Δ ,, d) (List.rev tel)).
    destruct d as [na [b|] T sd]; cbn in ms, pre.
    + pose proof (e := inj_ok_head P _ _ inj j #|Γ| vals hinj). rw e in pre.
      cbn in pre.
      destruct (L.inject P #|Γ| vals (trans b)) as [bv|] eqn:hb; [|discriminate pre].
      refine (ih _ _ _ _ _ _ _ _ (env_holds_cons P Γ Δ vals s _ bv _ hv _)
        (env_lets_vdef P _ _ _ _ _ _ _ _ hl hb) hxs (inj_ok_tail P _ _ inj j hinj) ms pre).
      intro e'. discriminate e'.
    + destruct pars as [|p pars]; [discriminate ms|]. destruct xs as [|x xs]; [discriminate pre|].
      inversion hxs as [|? ? ? ? hx hxs']; subst.
      exact (ih _ _ _ _ _ _ _ _ (env_holds_cons P Γ Δ vals s _ x p hv (fun _ => hx))
        (env_lets_vass P _ _ _ _ _ _ _ hl) hxs' (inj_ok_tail P _ _ inj j hinj) ms pre).
Qed.

(** A typed argument list split at a prefix of its telescope. *)
Lemma ctx_inst_prefix {Γ Δ tel pars projs} :
  context_assumptions Δ = #|pars| ->
  ctx_inst (typing Σ) Γ (pars ++ projs) (Δ ++ tel) ->
  ∑ s, ctx_inst (typing Σ) Γ pars Δ × (make_context_subst Δ pars [] = Some s) ×
    ctx_inst (typing Σ) Γ projs (subst_telescope s 0 tel).
Proof.
  intros cnt h. destruct (ctx_inst_app_inv h) as [dom codom].
  pose proof (ctx_inst_sub_spec dom) as e.
  exists (ctx_inst_sub dom). set (s := ctx_inst_sub dom) in *. clearbody s.
  assert (e1 : firstn (context_assumptions Δ) (pars ++ projs) = pars).
  { rw cnt firstn_app firstn_all Nat.sub_diag /=. now rw app_nil_r. }
  assert (e2 : skipn (context_assumptions Δ) (pars ++ projs) = projs).
  { now rw cnt skipn_app skipn_all Nat.sub_diag /=. }
  rw e1 in dom e. rw e2 in codom. exact (dom, (e, codom)).
Qed.

(** The parameters against themselves, then a two-sided walk of the rest. *)
Lemma cumul_ctx_inst_app_refl {Γ Δ tel pars s a a'} :
  ctx_inst (typing Σ) Γ pars Δ -> make_context_subst Δ pars [] = Some s ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ a a' (subst_telescope s 0 tel) ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (pars ++ a) (pars ++ a') (Δ ++ tel).
Proof.
  intros dom e. rw (ctx_inst_sub_spec dom) in e. injection e as <-.
  induction dom as [|na sd T i inst Ξ hi dom ih|na sd b T inst Ξ dom ih] in tel |- *; intro h.
  - cbn in h |- *. now rw subst_telescope_empty in h.
  - cbn. constructor; [exact (cumul_Refl typing Σ _ Conv _ _ hi, (hi, hi))|].
    rw subst_telescope_app. apply ih.
    cbn [ctx_inst_sub] in h. rw subst_app_telescope (ctx_inst_subst_length dom) Nat.add_0_r in h.
    rw ?subst_telescope_length ?Nat.add_0_r in h. rw ?Nat.add_0_r. exact h.
  - cbn. constructor.
    rw subst_telescope_app. apply ih.
    cbn [ctx_inst_sub] in h. rw subst_app_telescope (ctx_inst_subst_length dom) Nat.add_0_r in h.
    rw ?subst_telescope_length ?Nat.add_0_r in h. rw ?Nat.add_0_r. exact h.
Qed.

Theorem veta_sound n :
  @lv_telescope cf _ Σ declarations oracle P n ->
  forall lr Γ Γv t u T wc wo, vctx_ok P Γv Γ -> whnfd P wc ->
  typing Σ Γ t T -> typing Σ Γ u T -> holds P Γ wc t -> holds P Γ wo u ->
  veta P (vtelescope universes oracle P n) Γv lr wc wo (L.view P wc) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros tele lr Γ Γv t u T wc wo ok whc left right mc mo computed.
  pose proof (same := proj1 (proj2 ok)).
  unfold veta in computed.
  destruct (L.view P wc) as [h K] eqn:viewc.
  destruct h; try discriminate computed.
  rename i into ind, k into k0, u0 into u1.
  assert (vdi : vdecl_ind P wc ind = template_inductive declarations ind).
  { destruct (L.decl_of_eq P Γ wc (HConstruct ind k0 u1) K ind.(inductive_mind) (proj1 ok) viewc eq_refl) as [r e].
    unfold vdecl_ind, template_inductive. rw e.
    destruct (template_lookup declarations (inductive_mind ind)) as [[]|]; reflexivity. }
  rw vdi in computed.
  destruct (template_inductive declarations ind) as [[rmd rid]|] eqn:found; [|discriminate computed].
  cbv beta iota in computed.
  destruct (template_eta_record rid && vnot_cofinite rmd.(Ast.Env.ind_finite)) eqn:guard; [|discriminate computed].
  apply andb_true_iff in guard as [record _].
  pose proof (tl := L.tele_ctor P Γ wc ind k0 u1 K (proj1 ok) viewc).
  rw tl in computed.
  destruct (template_constructor declarations ind k0) as [[rmd' rcd]|] eqn:foundc; [|discriminate computed].
  cbn [option_map] in tl, computed.
  destruct (vsplit_args (vnorm K)) as [a|] eqn:split; [|discriminate computed].
  destruct (vprojs P #|Γv| ind rmd.(Ast.Env.ind_npars) #|rid.(Ast.Env.ind_projs)| wo) as [p|] eqn:pr;
    [|discriminate computed].
  destruct (vprefill (L.dinject P (DCtor wc)) #|Γv| 0 [] _ _) as [pv|] eqn:pre; [|discriminate computed].
  destruct (vtelescope universes oracle P n Γv pv _ _ _ _ _) as [[]|] eqn:walked; try discriminate computed.
  clear computed.
  (* the constructor side *)
  destruct (construct_node Γ wc t T ind k0 u1 K a mc whc left viewc split) as [args1 [-> hargs]].
  destruct (inversion_tConstruct left) as [md [id [cd [wfΓ [declared [cu walk]]]]]].
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated (proj1 declared)) as [[rawmd [rawid [[block body] lookupi]]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rw lookupi in found. injection found as <- <-.
  destruct (StagedAgree.agree_declared_constructor wfΣ translated declared) as [rawmd' [block' lookupc]].
  rw lookupc in foundc. injection foundc as <- <-.
  rw block in block'. injection block' as <-.
  pose proof (eta := eq_trans (eq_sym (template_translated_eta_record _ _ _ _ _ _ body)) record).
  destruct (eta_record_inv eta) as [cd0 [ctors [noidx nprojs]]].
  assert (k0 = 0 /\ cd0 = cd) as [-> ->].
  { pose proof (h := proj2 declared). rw ctors in h.
    destruct k0 as [|[|k0]]; cbn in h; try discriminate h. injection h as e. split; [reflexivity|exact e]. }
  rw (template_constructor_telescope_trans (Σ := Σ) ind md cd rawmd u1 block cu) in walked, tl, pre.
  rw (template_translated_npars _ _ _ block) in walked pr pre.
  rw (TemplateConversionFoundations.TemplateConversionCase.template_translated_parameters _ _ _ block) trans_local_length in walked pre.
  rw same (template_translated_projections _ _ _ _ _ _ body) length_map in pr.
  rw same in pre.
  (* the parameter prefix and the fields of the telescope *)
  pose proof (dinj := dinject_ok P _ _ tl).
  rw cstr_telescope_split in walked, pre, dinj.
  assert (nd : #|md.(ind_params)| = #|List.rev md.(ind_params)@[u1]|).
  { now rw List.length_rev subst_instance_length. }
  rw nd in walked, pre.
  destruct (trans_local_firstn_skipn (List.rev md.(ind_params)@[u1]) (List.rev cd.(cstr_args)@[u1])) as [ef es].
  rw ef in pre. rw es in walked.
  unfold trans_local in dinj. rw map_app in dinj. fold (trans_local (List.rev md.(ind_params)@[u1])) in dinj.
  fold (trans_local (List.rev cd.(cstr_args)@[u1])) in dinj.
  destruct (inj_ok_app P _ _ _ 0 dinj) as [injp injf].
  rw /= -(trans_local_length (List.rev md.(ind_params)@[u1])) in walked.
  (* its type: the record at its parameters *)
  set (pars := firstn md.(ind_npars) args1).
  assert (hnode : cstr_node_type ind md cd u1 args1 = tInd ind u1 pars).
  { pose proof (hidx := declared_constructor_indices_length (wfΣ := wfΣ) declared).
    rw noidx /= in hidx. apply length_zero_iff_nil in hidx.
    rw /cstr_node_type /cstr_node_indices hidx /= app_nil_r.
    now rw (onNpars (on_declared_inductive (proj1 declared)).1). }
  pose proof (tyc := type_Construct Σ Γ ind 0 u1 args1 md id cd wfΓ declared cu walk).
  rw hnode in tyc.
  pose proof (path := typing_unique_path wfΣ Γ _ T _ left tyc).
  pose proof (tyu := typing_along_cumul_path Γ u T _ path right).
  destruct (annotated_typing_boundary tyc) as [s sorted].
  (* the other side's projections *)
  set (Ξ := [vass (mkBindAnn nAnon (relevance_of_sort s)) s (tInd ind u1 pars)]).
  assert (slet : subslet Σ Γ [u] Ξ).
  { econstructor; [constructor|]. now rw subst_empty. }
  destruct (vprojs_holds Γ _ _ _ ind md id u1 pars u wo p mo slet
    (proj_open_typing declared noidx sorted) pr) as [[ws2 [hp2 cp2]]].
  destruct (record_eta_walk (sq wfΣ) declared eta (sq tyc)) as [walk1].
  destruct (record_eta_walk (sq wfΣ) declared eta (sq tyu)) as [walk2].
  (* the fields are the constructor's projections *)
  destruct (ctor_fields_projections declared eta cu walk tyc hnode) as [fields].
  (* the split at the parameters *)
  pose proof (npars := onNpars (on_declared_inductive (proj1 declared)).1).
  pose proof (len := ctx_inst_length walk).
  rw context_assumptions_rev in len.
  unfold cstr_telescope, app_context in len.
  rw context_assumptions_app !context_assumptions_subst_instance in len.
  assert (cnt : context_assumptions (List.rev md.(ind_params)@[u1]) = #|pars|).
  { rw context_assumptions_rev context_assumptions_subst_instance length_firstn. lia. }
  rw cstr_telescope_split in walk1 walk2.
  destruct (ctx_inst_prefix cnt walk1) as [σ [dom [e1 codom1]]].
  destruct (ctx_inst_prefix cnt walk2) as [σ2 [_ [e2 codom2]]].
  rw e1 in e2. injection e2 as <-.
  pose proof (F1 := cumul_ctx_inst_of_pointwise codom1 (All2_impl fields (fun _ _ x => inr x))).
  pose proof (F2 := cumul_ctx_inst_of_pointwise codom2 (All2_impl cp2 (fun _ _ x => inr x))).
  (* the walk's hypotheses *)
  destruct (record_eta_telescope_wf (sq wfΣ) declared (sq tyc)) as [wft].
  rw List.rev_involutive /cstr_telescope app_context_assoc in wft.
  pose proof (wfp := (All_local_env_app_inv wft).1).
  pose proof (sub := ctx_inst_subslet wfp dom).
  rw (ctx_inst_sub_spec dom) in e1. injection e1 as eσ. rw eσ in sub.
  pose proof (hsub := sq (conv_subslet2_refl sub)).
  assert (hwf : ∥ wf_local Σ (Γ ,,, md.(ind_params)@[u1] ,,, List.rev (List.rev cd.(cstr_args)@[u1])) ∥).
  { rw List.rev_involutive. exact (sq wft). }
  destruct (vprefill_sound Γ (L.dinject P (DCtor wc)) _ [] [] [] pars (firstn md.(ind_npars) a) 0 pv σ
    (env_holds_of_Forall2 P Γ [] [] [] (Forall2_nil _)) (env_lets_nil P _ [])
    (Forall2_firstn' _ _ _ _ hargs) injp (eq_trans (ctx_inst_sub_spec dom) (f_equal Some eσ)) pre)
    as [hvals hlets].
  rw app_context_nil_l List.rev_involutive in hvals hlets.
  pose proof (hfs := Forall2_skipn _ _ _ _ _ md.(ind_npars) hargs).
  (* the walk of the fields, in the problem's orientation *)
  assert (fw : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (if lr then PCUICCumulativitySpec.record_projections ind md id u1 pars (tConstruct ind 0 u1 args1)
       else PCUICCumulativitySpec.record_projections ind md id u1 pars u)
      (if lr then PCUICCumulativitySpec.record_projections ind md id u1 pars u
       else PCUICCumulativitySpec.record_projections ind md id u1 pars (tConstruct ind 0 u1 args1))
      (subst_telescope σ 0 (List.rev cd.(cstr_args)@[u1])) ∥).
  { destruct lr.
    - exact (tele Γ Γv _ _ σ σ _ _ _ _ pv _ _ ok hsub hwf (sq F1) (sq F2) hvals hlets hfs hp2 _ _ injf walked).
    - exact (tele Γ Γv _ _ σ σ _ _ _ _ pv _ _ ok hsub hwf (sq F2) (sq F1) hvals hlets hp2 hfs _ _ injf walked). }
  destruct fw as [fw].
  pose proof (full := cumul_ctx_inst_app_refl dom (eq_trans (ctx_inst_sub_spec dom) (f_equal Some eσ)) fw).
  rw -(cstr_telescope_split ind md cd u1) in full.
  pose proof (back := typing_unique_path wfΣ Γ _ _ T tyc left).
  destruct lr.
  - destruct (record_eta_conversion_walk (sq wfΣ) declared eta (sq tyc) (sq tyu) (sq full)) as [conv].
    exact (sq (conversion_along_cumul_path Γ Conv _ _ _ T back conv)).
  - destruct (record_eta_conversion_walk (sq wfΣ) declared eta (sq tyu) (sq tyc) (sq full)) as [conv].
    exact (sq (conversion_along_cumul_path Γ Conv _ _ _ T back (cumul_Sym _ _ _ Conv _ _ _ conv))).
Qed.

End B.
End ValueDriverSoundB.
