(* Distributed under the terms of the MIT license. *)
(** The header moves of a stuck match: the part that does not use the
    comparison injectivity assumption (TO_REVIEW notes 188.12 and 189.6).
    [PCUICHeaderMove] re-exports this file. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalForms PCUICNormalFormEquality
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable
  PCUICProductChains PCUICIndCommutation PCUICIndMovable PCUICErasedRaise PCUICErasedArgsChain PCUICErasedEntryChain PCUICTowerNormal PCUICFieldRetyping.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedBeta PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation.

From MetaRocq.Common Require Import uGraph.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasedFieldRetyping.
From MetaRocq.PCUIC.Conversion Require PCUICAlphaCase.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require PCUICRenameConv.
From MetaRocq.PCUIC Require Import PCUICSigmaCalculus.

From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantPushCore.
From MetaRocq.PCUIC.Conversion Require PCUICWeakeningConv.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserverCore.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.

Import Universe.NES.
Import Universes.
Import PCUICUnivSubstitutionConv.

Set Default Goal Selector "!".

From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantCasePushCore PCUICUpNodesChain.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICErasureSimulation.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section HeaderMove.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

(** Variables of an assumption context, as a substitution into a lifted
    copy of that context. *)
Lemma subst_rels_lift_shift (a m : nat) (t : term) :
  subst (List.map tRel (seq a m)) 0 (lift (Nat.add m a) m t) = lift0 a t.
Proof.
  rewrite -{2}(PCUICErasureSimulation.subst_rels_lift_id t m 0).
  rewrite distr_lift_subst. rewrite List.length_map length_seq Nat.add_0_r.
  rewrite simpl_lift; [lia|lia|].
  rewrite List.map_map. cbn [lift]. rewrite (Nat.add_comm a m). f_equal.
  transitivity (List.map (fun x => tRel (Nat.add a x)) (seq 0 m)); [|apply map_ext; intros x; reflexivity].
  assert (H : forall b, List.map tRel (seq (Nat.add a b) m) = List.map (fun x => tRel (Nat.add a x)) (seq b m)).
  { clear. induction m as [|m ih]; intros b; cbn [seq List.map]; [reflexivity|].
    f_equal. rewrite -(ih (S b)). replace (Nat.add a (S b)) with (S (Nat.add a b)) by lia. reflexivity. }
  rewrite -(H 0) Nat.add_0_r. reflexivity.
Qed.

Lemma assumption_nth {Φ : context} {j d} :
  assumption_context Φ -> nth_error Φ j = Some d -> decl_body d = None.
Proof.
  intros h; induction h in j |- *; destruct j; cbn; try discriminate; intros e;
    [injection e as <-; reflexivity|eauto].
Qed.

Lemma subslet_rels_gen {Γ Φ} :
  wf_local Σ (Γ ,,, Φ) -> assumption_context Φ ->
  forall j, j <= #|Φ| ->
  subslet Σ (Γ ,,, Φ) (List.map tRel (seq j (#|Φ| - j))) (lift_context #|Φ| 0 (skipn j Φ)).
Proof.
  intros wf ha j. remember (#|Φ| - j) as m eqn:em. revert j em.
  induction m as [|m ih]; intros j em hj.
  - assert (j = #|Φ|) by lia. subst j. rewrite skipn_all. cbn. constructor.
  - destruct (nth_error Φ j) as [d|] eqn:hn; [|apply nth_error_None in hn; lia].
    pose proof (skipn_nth_error Φ j) as es. rewrite hn in es.
    pose proof (assumption_nth ha hn) as eb.
    assert (hn' : nth_error (Γ ,,, Φ) j = Some d).
    { unfold app_context. rewrite nth_error_app_lt; [lia|exact hn]. }
    pose proof (type_Rel Σ (Γ ,,, Φ) j d wf hn') as tr.
    rewrite es lift_context_snoc0.
    assert (el : #|skipn (S j) Φ| = m) by (rewrite length_skipn; lia).
    rewrite el Nat.add_0_r.
    destruct d as [na b T sT]. cbn in eb. subst b.
    refine (cons_let_ass Σ (Γ ,,, Φ) _ _ na _ (tRel j) (lift #|Φ| m T) (ih (S j) ltac:(lia) ltac:(lia)) _).
    replace #|Φ| with (m + S j)%nat by lia.
    rewrite subst_rels_lift_shift. exact tr.
Qed.

Lemma conv_subslet_pointwise {Γ s Δ} :
  subslet Σ Γ s Δ -> assumption_context Δ -> wf_local Σ (Γ ,,, Δ) ->
  forall s', All2 (fun a a' => forall A, Σ ;;; Γ |- a : A -> convSpec0 typing Σ Γ a a' A) s s' ->
  PCUICSubstCongr.conv_subslet (Σ := Σ) Γ s s' Δ.
Proof.
  induction 1 as [|Δ s0 na sT t T h ih hty|Δ s0 na sT t T h ih hty]; intros ha wf s' h2.
  - depelim h2. constructor.
  - depelim h2. depelim wf. destruct l as [_ [s1 [hs _]]]. cbn in hs.
    assert (ha' : assumption_context Δ) by (depelim ha; assumption).
    pose proof (ih ha' wf _ h2) as cs.
    pose proof (PCUICSubstCongr.typing_subst_congr_list (wfΣ := wfΣ) (typing_wf_local hty) cs hs) as cT.
    cbn [subst] in cT.
    pose proof (c _ hty) as c0.
    pose proof (conv_typing wfΣ _ _ _ _ c0).2 as hy.
    pose proof (type_Conv _ _ _ _ _ _ hy (conv_typing wfΣ _ _ _ _ cT).2 cT) as hy'.
    exact (PCUICSubstCongr.conv_subslet_ass Γ Δ s0 l' na sT T t y cs hty hy' c0).
  - exfalso. depelim ha.
Qed.

(** The identity substitution of a branch context against pointwise
    convertible terms: the substituted lifted body is convertible to the
    body. *)
Lemma rels_subst_collapse {Γ Φ : context} {cs : list term} {b ty} :
  wf_local Σ (Γ ,,, Φ) -> assumption_context Φ ->
  All2 (fun a a' => forall A, Σ ;;; Γ ,,, Φ |- a : A -> convSpec0 typing Σ (Γ ,,, Φ) a a' A)
    (List.map tRel (seq 0 #|Φ|)) cs ->
  Σ ;;; Γ ,,, Φ |- b : ty ->
  convSpec0 typing Σ (Γ ,,, Φ) b (subst cs 0 (lift #|Φ| #|Φ| b)) ty.
Proof.
  intros wf ha h2 hb.
  pose proof (subslet_rels_gen wf ha 0 ltac:(lia)) as hs.
  rewrite Nat.sub_0_r skipn_0 in hs.
  assert (wf2 : wf_local Σ (Γ ,,, Φ ,,, lift_context #|Φ| 0 Φ)).
  { exact (weakening_wf_local (wfΣ := wfΣ) wf wf). }
  assert (ha2 : assumption_context (lift_context #|Φ| 0 Φ)).
  { exact (PCUICConstructorObserverCore.observer_assumption_context_lift _ _ _ ha). }
  pose proof (conv_subslet_pointwise hs ha2 wf2 _ h2) as cs0.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := Φ) (Γ'' := Φ) wf hb) as tw.
  pose proof (PCUICSubstCongr.typing_subst_congr_list (wfΣ := wfΣ) wf cs0 tw) as cc.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id b #|Φ| 0) as e1.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id ty #|Φ| 0) as e2.
  rewrite Nat.add_0_r in e1, e2. rewrite e1 e2 in cc.
  exact cc.
Qed.

(** Instances that agree by variance (irrelevant positions ignored) are
    related by the coercion order in both directions. *)
Lemma cmp_var_cov {v u u'} :
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  cmp_universe_instance_cov Σ v u u' × cmp_universe_instance_cov Σ v u' u.
Proof.
  intros h. split; induction h as [|x y z v0 u0 u0' hx h ih]; constructor; try assumption;
    destruct x; cbn in *; try exact I;
    first [exact hx | symmetry; exact hx | apply eq_universe_leq_universe; exact hx
          | apply eq_universe_leq_universe; symmetry; exact hx].
Qed.

Lemma mapi_rec_pointwise {A B} (R : A -> B -> Type) (P : B -> Type) (f : nat -> A -> B) :
  forall l n, (forall k x, P (f k x) -> R x (f k x)) -> All P (mapi_rec f l n) -> All2 R l (mapi_rec f l n).
Proof.
  induction l as [|a l ih]; intros n hf h; cbn in *; [constructor|].
  depelim h. constructor; [apply hf; assumption|apply ih; assumption].
Qed.

Lemma alpha_assumption_context {Φ Ψ : context} :
  eq_context_upto_names Φ Ψ -> assumption_context Ψ -> assumption_context Φ.
Proof.
  induction 1; intro h; [constructor|].
  destruct r; depelim h. constructor. apply IHX. assumption.
Qed.

Lemma All2i_nth_full {A B} (Q : nat -> A -> B -> Type) (full : list A) :
  forall l l' n, All2i Q n l l' ->
  (forall j x, nth_error l j = Some x -> nth_error full (Nat.add n j) = Some x) ->
  All2i (fun k a b => (nth_error full k = Some a) × Q k a b) n l l'.
Proof.
  induction 1; intro h; constructor.
  - split; [|assumption]. rewrite -(Nat.add_0_r n). apply (h 0). reflexivity.
  - apply IHX. intros j z hj. pose proof (h (S j) z hj) as h'. rewrite Nat.add_succ_r in h'. exact h'.
Qed.

Lemma All3_map2_right {A B D} (Q : nat -> A -> B -> Type) (R R' : B -> B -> D -> Type) (f : A -> B -> B) :
  forall ctors brs n, All2i Q n ctors brs ->
  forall brs' typs, All3 R brs brs' typs ->
  (forall k cd br br' ty, Q k cd br -> R br br' ty -> R' br (f cd br') ty) ->
  All3 R' brs (map2 f ctors brs') typs.
Proof.
  induction 1; intros brs' typs h3 hf; depelim h3; cbn; constructor.
  - eapply hf; eassumption.
  - apply IHX; assumption.
Qed.

(** The block is not movable: the two headers agree, plain [conv_Case]. *)
Theorem header_move_eq {Γ ci p p' c brs brs' T mdecl idecl typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_var ci.(ci_ind) mdecl idecl = None ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c brs') T.
Proof.
  intros hd hvar hM hM' es hctx hret hbrs.
  destruct (PCUICAlphaCase.inversion_tCase hM) as (md0 & id0 & idx & ps & hd0 & hpr & hc & hside & hb & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  assert (eidx : p.(pindices) = idx) by (destruct hside; assumption). subst idx.
  assert (eps : p.(psort) = ps) by (destruct hside; assumption).
  destruct (PCUICAlphaCase.inversion_tCase hM') as (md0 & id0 & idx' & ps' & hd0' & hpr' & hc' & hside' & hb' & hct').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0')) as [e0 e1]. subst md0 id0.
  assert (eidx : p'.(pindices) = idx') by (destruct hside'; assumption). subst idx'.
  assert (eps' : p'.(psort) = ps') by (destruct hside'; assumption).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [s ts].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [s' ts'].
  pose proof (typing_unique wfΣ _ _ _ _ hc hc') as ch.
  pose proof (type_Case _ _ _ _ _ _ _ _ _ _ hd hpr hc hside hb hct) as hM0.
  pose proof (typing_unique wfΣ _ _ _ _ hM hM0) as chT.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj ts ts' ch) as [heq|hirr].
  - destruct heq as (md1 & id1 & hd1 & cu & cu' & cmpu & cargs).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
    eapply PCUICNormalSound.conversion_retype; [exact wfΣ| |exact hM].
    eapply conv_Case;
      [exact hd| |exact hpr|exact hside|exact hb|exact hct
      |exact hpr'|exact hside'|exact hb'| |exact (conv_Refl typing Σ _ _ _ hc)|exact hbrs
      |exact (chain_retype wfΣ chT hM')].
    + rewrite -eps -eps'. exact es.
    + unfold conv_predicate. repeat split.
      * exact cargs.
      * exact cmpu.
      * exact hctx.
      * rewrite -eps. exact hret.
  - destruct hirr as (md1 & id1 & v1 & hd1 & hv1 & _).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
    rewrite hvar in hv1. discriminate hv1.
Qed.

(** The two header moves with convertible scrutinees: the scrutinee of the
    left match is first replaced, by the congruence of the scrutinee. *)
Lemma case_scrutinee_swap {Γ ci p c c' brs T} :
  Σ ;;; Γ |- tCase ci p c brs : T ->
  (forall A, Σ ;;; Γ |- c : A -> convSpec0 typing Σ Γ c c' A) ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p c' brs) T × (Σ ;;; Γ |- tCase ci p c' brs : T).
Proof.
  intros hM hc.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ hM hc) as cv.
  split; [exact cv|exact (conv_typing wfΣ _ _ _ _ cv).2].
Qed.

Theorem header_move_eq_scrutinee {Γ ci p p' c c' brs brs' T mdecl idecl typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_var ci.(ci_ind) mdecl idecl = None ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c' brs' : T ->
  (forall A, Σ ;;; Γ |- c : A -> convSpec0 typing Σ Γ c c' A) ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') T.
Proof.
  intros hd hvar hM hM' hc es hctx hret hbrs.
  destruct (case_scrutinee_swap hM hc) as [cv hM1].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local hM))|exact cv|].
  exact (header_move_eq hd hvar hM1 hM' es hctx hret hbrs).
Qed.

(** The coercion substitution of [case_down_predicate] transports a
    conversion from the predicate context of the upper header to the
    predicate context of the lower header. *)
Lemma case_down_return_conv {Γ ci p ps u u' args mdecl idecl v s0 r r'} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  wf_predicate mdecl idecl p ->
  consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) r r' (tSort ps) ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance_cov Σ v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s0 ->
  let pd := case_down_predicate ci mdecl u u' args p in
  let m := #|idecl.(ind_indices)| in
  let Rs := List.rev (List.map tRel (seq 1 m)) in
  let Aargs := List.map (lift0 (S m)) (firstn mdecl.(ind_npars) args) ++ Rs in
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd) ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd |- tRel 0 : tInd ci.(ci_ind) u Aargs ->
  Chain Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd)
    (tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' Aargs))
    (tInd ci.(ci_ind) p.(puinst) (List.map (lift0 (S m)) p.(pparams) ++ Rs)) ->
  convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd)
    (subst [tUpI ci.(ci_ind) u u' Aargs (tRel 0)] 0 (lift 1 1 r))
    (subst [tUpI ci.(ci_ind) u u' Aargs (tRel 0)] 0 (lift 1 1 r')) (tSort ps).
Proof.
  intros hd hv wpred cup hpc wfP tret cu cu' cmp htgt pd m Rs Aargs wfU hrel ch.
  set (PiU := case_predicate_context ci.(ci_ind) mdecl idecl pd) in *.
  set (PiP := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
  assert (hpl : #|p.(pcontext)| = S m) by (rewrite (All2_length hpc) ind_predicate_context_length; reflexivity).
  assert (hlP : #|PiP| = S m).
  { subst PiP. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    rewrite map2_length; len; rewrite ?hpl ?ind_predicate_context_length //. }
  assert (hlU : #|PiU| = S m).
  { subst PiU pd. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    cbn [pcontext case_down_predicate].
    rewrite map2_length; len; rewrite ?hpl ?ind_predicate_context_length //. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrel) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md0 & id0 & _ & hd0 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (ind_up_args_typed wfΣ hNorm hInj hd hv htgt wfU hA) as [tT _].
  set (N := tUpI ci.(ci_ind) u u' Aargs (tRel 0)).
  assert (tN : Σ ;;; Γ ,,, PiU |- N : tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' Aargs)).
  { exact (type_UpI _ _ _ _ _ _ _ mdecl idecl v _ hd hv cu cu' cmp hrel hA tT). }
  pose proof (chain_retype wfΣ ch tN) as tN'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) tN') as [sX tX].
  destruct (PCUICAlphaAdmissible.inversion_tInd tX) as (md1 & id1 & _ & hd1 & _ & hX).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  set (p1 := rename_predicate (lift_renaming (S m) 0) p).
  assert (eP1 : case_predicate_context ci.(ci_ind) mdecl idecl p1 = lift_context (S m) 0 PiP).
  { rewrite -PCUICWeakeningConv.rename_context_lift_context. symmetry. exact (PCUICRenameTyp.rename_case_predicate_context (wfΣ := wfΣ) hd wpred). }
  assert (wf1 : wf_local Σ (Γ ,,, PiU ,,, case_predicate_context ci.(ci_ind) mdecl idecl p1)).
  { rewrite eP1 -hlU. exact (weakening_wf_local (wfΣ := wfΣ) wfP wfU). }
  assert (epar : pparams p1 = List.map (lift0 (S m)) p.(pparams)).
  { subst p1. cbn. apply map_ext. intros x. now rewrite lift_rename. }
  rewrite -epar in hX tN'.
  pose proof (predicate_ctx_inst (ci := ci) (p := p1) (c := N) (indices := Rs) wfU hd
    (PCUICRenameConv.rename_wf_predicate _ _ _ _ wpred) cup wf1 hpc hX tN') as hci.
  pose proof (ctx_inst_subslet wf1 hci) as hsub.
  assert (es : ctx_inst_sub hci = N :: List.map tRel (seq 1 m)).
  { pose proof (ctx_inst_length hci) as hn. rewrite context_assumptions_rev in hn.
    assert (hlD : #|case_predicate_context ci.(ci_ind) mdecl idecl p1| = S m).
    { rewrite eP1. len. }
    assert (hlR : #|Rs ++ [N]| = S m).
    { subst Rs. rewrite length_app List.length_rev length_map length_seq. cbn. lia. }
    assert (ha : assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p1)).
    { apply no_let_assumption_context. rewrite -hn hlR hlD. reflexivity. }
    pose proof (context_subst_assumption_context _ _ ha (eq_trans hlD (eq_sym hlR))) as c1.
    rewrite (context_subst_fun (ctx_inst_context_subst hci) c1).
    subst Rs. rewrite List.rev_app_distr List.rev_involutive. reflexivity. }
  rewrite es in hsub.
  pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := PiP) (Γ'' := PiU) wfU
    (wf_local_closed_context wfP) tret) as tw.
  rewrite hlU hlP -eP1 in tw. cbn [lift] in tw.
  pose proof (substitution_convSpec0 (Δ := []) hsub wf1 tw) as ts.
  cbn [subst subst_context fold_context_k List.rev List.length] in ts.
  rewrite -!(PCUICCovariantCasePushCore.subst_rels_lift_id N m).
  exact ts.
Qed.

(** The coercion substitution of [case_down_branch] transports a conversion
    from a branch context of the upper header to the branch context of the
    lower header. *)
Lemma case_down_branch_conv {Γ ci k mdecl idecl cdecl u u' pars p br b b' ty} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  #|p.(pparams)| = mdecl.(ind_npars) ->
  let q := #|cdecl.(cstr_args)| in
  let Φ := inst_case_context pars u br.(bcontext) in
  let cfs := ctor_up_fields ci.(ci_ind) mdecl cdecl u u' (List.map (lift0 q) pars) (List.rev (List.map tRel (seq 0 q))) in
  wf_local Σ (Γ ,,, Φ) ->
  wf_local Σ (Γ ,,, inst_case_branch_context p br) ->
  ctx_inst (typing Σ) (Γ ,,, Φ) (List.map (lift0 q) p.(pparams) ++ cfs)
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
  convSpec0 typing Σ (Γ ,,, inst_case_branch_context p br) b b' ty ->
  convSpec0 typing Σ (Γ ,,, Φ) (subst0 (List.rev cfs) (lift q q b)) (subst0 (List.rev cfs) (lift q q b'))
    (subst0 (List.rev cfs) (lift q q ty)).
Proof.
  intros hdc alpha hlp q Φ cfs wfD wfB hi' cv.
  pose proof hdc.p1 as hd.
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  assert (eqb : #|br.(bcontext)| = q).
  { rewrite (All2_length alpha). apply cstr_branch_context_length. }
  assert (hlD : #|Φ| = q) by (subst Φ; rewrite /inst_case_context; len).
  set (pL := map_predicate_k id (lift q) 0 p).
  assert (hparsL : #|pparams pL| = context_assumptions mdecl.(ind_params)).
  { subst pL. cbn [pparams map_predicate_k]. rewrite List.length_map. exact (eq_trans hlp hnp). }
  assert (eΔ : inst_case_branch_context pL br = lift_context q 0 (inst_case_branch_context p br)).
  { unfold inst_case_branch_context. subst pL. cbn [pparams puinst map_predicate_k]. symmetry.
    apply PCUICConstructorObserverCore.observer_lift_inst_case_context.
    rewrite hlp (PCUICClosedConv.closedn_ctx_alpha alpha).
    exact (PCUICClosedTyp.closed_cstr_branch_context_npars hdc). }
  assert (hlB : #|inst_case_branch_context p br| = q) by (rewrite inst_case_branch_context_length; exact eqb).
  assert (wfBL : wf_local Σ (Γ ,,, Φ ,,, case_branch_context ci.(ci_ind) mdecl pL (forget_types br.(bcontext)) cdecl)).
  { rewrite (PCUICRenameTyp.case_branch_context_eq alpha) eΔ -hlD. exact (weakening_wf_local (wfΣ := wfΣ) wfB wfD). }
  assert (hlcfs : #|cfs| = q).
  { subst cfs. unfold ctor_up_fields. rewrite mapi_length List.length_rev List.length_map length_seq. reflexivity. }
  set (nidx := cstr_node_indices ci.(ci_ind) mdecl cdecl (puinst pL) (pparams pL ++ cfs)).
  assert (he : cstr_node_type ci.(ci_ind) mdecl cdecl (puinst pL) (pparams pL ++ cfs)
               = tInd ci.(ci_ind) (puinst pL) (pparams pL ++ nidx)).
  { unfold cstr_node_type. rewrite (firstn_app_exact _ _ _ (eq_sym hparsL)). reflexivity. }
  change (ctx_inst (typing Σ) (Γ ,,, Φ) (pparams pL ++ cfs)
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl (puinst pL)))) in hi'.
  destruct (PCUICBranchInstantiation.case_branch_substitution (wfΣ := wfΣ) hparsL alpha hi' he wfBL)
    as [sb [sp [hfull [hparams [hbs hsub]]]]].
  rewrite (skipn_all_app_eq _ _ _ (eq_sym hparsL)) in hbs.
  assert (hsb : sb = List.rev cfs).
  { pose proof (context_subst_length hbs) as l1.
    pose proof (context_subst_assumptions_length hbs) as l2.
    assert (hlD2 : #|case_branch_context ci.(ci_ind) mdecl pL (forget_types (bcontext br)) cdecl| = q).
    { rewrite (PCUICRenameTyp.case_branch_context_eq alpha) /inst_case_branch_context /inst_case_context. len. }
    assert (ha : assumption_context (case_branch_context ci.(ci_ind) mdecl pL (forget_types (bcontext br)) cdecl)).
    { apply PCUICFieldRetyping.no_let_assumption_context. rewrite l2 hlD2. exact hlcfs. }
    pose proof (context_subst_assumption_context _ _ ha (eq_trans hlD2 (eq_sym hlcfs))) as c1.
    exact (context_subst_fun hbs c1). }
  pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := inst_case_branch_context p br) (Γ'' := Φ) wfD
    (wf_local_closed_context wfB) cv) as tw.
  rewrite hlD hlB -eΔ -(PCUICRenameTyp.case_branch_context_eq (ci := ci) (mdecl := mdecl) (cdecl := cdecl) alpha) in tw.
  pose proof (substitution_convSpec0 (Δ := []) hsub wfBL tw) as ts.
  cbn [subst_context fold_context_k List.rev List.length app_context] in ts.
  rewrite hsb in ts. exact ts.
Qed.

Lemma conv_alpha_context {Γ Δ t t' A} :
  eq_context_upto_names Γ Δ -> wf_local Σ Δ -> wf_local Σ Γ ->
  convSpec0 typing Σ Γ t t' A -> convSpec0 typing Σ Δ t t' A.
Proof.
  intros he hw hcl h.
  pose proof (PCUICInstTyp.convSpec0_inst (wfΣ := wfΣ) hw (PCUICProofSubstitution.well_subst_alpha_identity he hw) (wf_local_closed_context hcl) h) as h'.
  now rewrite !subst_ids in h'.
Qed.

Lemma lift_ind_up_args_n {mdecl idecl u u' args i} n :
  declared_inductive Σ i mdecl idecl ->
  List.map (lift0 n) (ind_up_args mdecl idecl u u' args)
  = ind_up_args mdecl idecl u u' (List.map (lift0 n) args).
Proof.
  intros hd. induction n as [|n ih].
  - rewrite !(map_ext (lift0 0) id); [intros; apply lift0_id| intros; apply lift0_id|].
    now rewrite !map_id.
  - rewrite !(map_ext (lift0 (S n)) (fun x => lift0 1 (lift0 n x))).
    1,2: intros x; rewrite simpl_lift; [lia|lia|reflexivity].
    rewrite -!(List.map_map (lift0 n) (lift0 1)) ih.
    eapply lift_ind_up_args; eassumption.
Qed.

Lemma All3_map2_swap {A B C C'} (Q Q' : nat -> A -> B -> Type) (R : B -> B -> C -> Type)
    (R' : B -> B -> C' -> Type) (f : A -> B -> B) ctors brs n :
  All2i Q n ctors brs -> forall brs', All2i Q' n ctors brs' -> forall typs, All3 R brs brs' typs ->
  (forall k cd br br' ty, Q k cd br -> Q' k cd br' -> R br br' ty -> ∑ ty', R' br' (f cd br) ty') ->
  ∑ typs', All3 R' brs' (map2 f ctors brs) typs'.
Proof.
  intros h. induction h as [|n a b l l' hq h ih]; intros brs' h' typs h3 hstep; depelim h'; depelim h3.
  - exists []. constructor.
  - destruct (ih _ h' _ h3 hstep) as [tl htl].
    edestruct hstep as [ty' hty']; [eassumption..|].
    exists (ty' :: tl). cbn. constructor; assumption.
Qed.

End HeaderMove.
End AbstractPositivity.
