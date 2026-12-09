(* Distributed under the terms of the MIT license. *)
(** * CIC without inductive types

    With the positivity criterion [no_positivity], which rejects every
    block, a well-formed environment only declares constants and arity-only
    blocks (no constructors, no eliminations, exempted by
    [on_inductive_positive]).  This file builds the corresponding instance
    of [ModelSound.model_sound_rec]:

    - the inversion lemmas [wf_fixpoint_declared] / [wf_cofixpoint_declared]
      (a guarded (co)fixpoint is over a declared block of the right
      recursivity kind), hence no (co)fixpoint is typable;
    - [triv_ind_fix_interp]: every block denotes the empty set, so the
      inductive and (co)fixpoint obligations hold for any interpretation of
      the constants;
    - [triv_decl_facts]: the syntactic facts, given the scope of the
      parameters.

    Nothing here depends on [Mutual] or [Nested]. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification
  PCUICGlobalEnv PCUICTelescopeWf PCUICAnnotatedSmash.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.

From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas ModelInterp ModelTelescope
  ModelInductive ModelSound.

Definition no_positivity : PositivityCriterion := {| positive_inductive _ _ _ := False |}.

Definition no_positivity_stable : @PositivityStable no_positivity.
Proof. constructor. intros Σ Σ' φ kn md _ h. exact h. Defined.


Section Inv.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma typed_ind_declared Γ i u args T :
  Σ ⨾ Γ ⊢ tInd i u args : T -> ∑ md id, declared_inductive Σ i md id.
Proof. intros h. depind h; eauto. Qed.

Lemma decompose_up_wf_local t : forall Γ T,
  Σ ⨾ Γ ⊢ t : T -> wf_local Σ (decompose_prod_assum_up Γ t).1.
Proof.
  induction t; intros Γ T h; cbn; try exact (typing_wf_local h).
  all: match goal with
    | h : _ ⨾ _ ⊢ tProd _ _ _ _ ?B : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?B : T -> _ |- _ =>
        exact (IH _ _ (inversion_Prod_codom h))
    | h : _ ⨾ _ ⊢ tLetIn _ _ _ _ ?t _ : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?t : T -> _ |- _ =>
        let A := fresh in let hb := fresh in
        destruct (inversion_LetIn_body (wfΣ := wfΣ) h) as [A hb]; exact (IH _ _ hb)
    | h : _ ⨾ _ ⊢ tUp _ _ ?A : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?A : T -> _ |- _ =>
        let c := fresh in
        destruct (PCUICConversionBoundary.inversion_tUp h) as [c _]; exact (IH _ _ c)
    end.
Qed.
Lemma check_one_fix_declared Γ d kn :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> check_one_fix d = Some kn ->
  ∑ i md id, declared_inductive Σ (mkInd kn i) md id.
Proof.
  intros hty. destruct d as [na ty b arg sd]. cbn in hty |- *.
  destruct (decompose_prod_assum_up [] ty) as [ctx T0] eqn:ed.
  destruct (nth_error (List.rev (smash_context [] ctx)) arg) as [argd|] eqn:en; [|discriminate].
  destruct (destInd (strip_up argd.(decl_type))) as [[[kn' i] u]|] eqn:ei; [|discriminate].
  intros [= <-].
  destruct hty as [_ [s [hs _]]]. cbn in hs.
  pose proof (decompose_up_wf_local _ _ _ hs) as hw.
  rw decompose_prod_assum_up_ctx ed in hw. cbn in hw.
  pose proof (annotated_wf_smash (wfΣ := wfΣ) hw) as hw'.
  apply All_local_env_app_inv in hw' as [_ hw'].
  assert (hl : arg < #|List.rev (smash_context [] ctx)|).
  { exact (nth_error_Some_length en). }
  rw (nth_error_rev _ _ hl) List.rev_involutive in en.
  pose proof (All_local_env_nth_error hw' en) as hd.
  destruct hd as [_ [s' [hs' _]]]. cbn in hs'.
  destruct (PCUICNormalCoreSize.strip_up_typed hs') as [T' ht].
  destruct (strip_up (decl_type argd)); cbn in ei; try discriminate. noconf ei.
  destruct (typed_ind_declared _ _ _ _ _ ht) as [md [id hd]]. now exists i, md, id.
Qed.
Lemma decompose_up_typed t : forall Γ T,
  Σ ⨾ Γ ⊢ t : T -> ∑ T', Σ ⨾ (decompose_prod_assum_up Γ t).1 ⊢ (decompose_prod_assum_up Γ t).2 : T'.
Proof.
  induction t; intros Γ T h; cbn; try (now exists T).
  all: match goal with
    | h : _ ⨾ _ ⊢ tProd _ _ _ _ ?B : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?B : T -> _ |- _ =>
        exact (IH _ _ (inversion_Prod_codom h))
    | h : _ ⨾ _ ⊢ tLetIn _ _ _ _ ?t _ : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?t : T -> _ |- _ =>
        let A := fresh in let hb := fresh in
        destruct (inversion_LetIn_body (wfΣ := wfΣ) h) as [A hb]; exact (IH _ _ hb)
    | h : _ ⨾ _ ⊢ tUp _ _ ?A : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?A : T -> _ |- _ =>
        let c := fresh in
        destruct (PCUICConversionBoundary.inversion_tUp h) as [c _]; exact (IH _ _ c)
    end.
Qed.

Lemma check_one_cofix_declared Γ d kn :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> check_one_cofix d = Some kn ->
  ∑ i md id, declared_inductive Σ (mkInd kn i) md id.
Proof.
  intros hty. destruct d as [na ty b arg sd]. cbn in hty |- *.
  destruct hty as [_ [s [hs _]]]. cbn in hs.
  destruct (decompose_up_typed _ _ _ hs) as [T1 h1].
  destruct (decompose_prod_assum_up [] ty) as [ctx T0] eqn:ed.
  rw decompose_prod_assum_up_ctx ed in h1. cbn in h1.
  destruct (PCUICNormalCoreSize.strip_up_typed h1) as [T' ht].
  destruct (strip_up T0); cbn; try discriminate. destruct ind as [kn' i].
  intros [= <-].
  destruct (typed_ind_declared _ _ _ _ _ ht) as [md [id hd]]. now exists i, md, id.
Qed.

Lemma map_option_out_cons_inv {A B} (f : A -> option B) l b bs :
  map_option_out (map f l) = Some (b :: bs) -> ∑ a l', (l = a :: l') × f a = Some b.
Proof.
  destruct l as [|a l']; cbn; [discriminate|].
  destruct (f a) eqn:e; [|discriminate].
  destruct map_option_out; [|discriminate]. intros [= -> _]. now exists a, l'.
Qed.

Lemma wf_fixpoint_declared Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_fixpoint Σ mfix ->
  ∑ kn i md id, declared_inductive Σ (mkInd kn i) md id ×
    check_recursivity_kind (lookup_env Σ) kn Finite = true.
Proof.
  intros hty. unfold wf_fixpoint, wf_fixpoint_gen.
  move/andP => [_ h].
  destruct (map_option_out (map check_one_fix mfix)) as [[|kn inds]|] eqn:e; try discriminate.
  move/andP: h => [/andP [_ hk] _].
  destruct (map_option_out_cons_inv _ _ _ _ e) as [d [l' [-> hd]]].
  destruct (check_one_fix_declared _ _ _ ltac:(now depelim hty) hd) as [i [md [id hdi]]].
  now exists kn, i, md, id.
Qed.

Lemma wf_cofixpoint_declared Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_cofixpoint Σ mfix ->
  ∑ kn i md id, declared_inductive Σ (mkInd kn i) md id ×
    check_recursivity_kind (lookup_env Σ) kn CoFinite = true.
Proof.
  intros hty. unfold wf_cofixpoint, wf_cofixpoint_gen.
  destruct (map_option_out (map check_one_cofix mfix)) as [[|kn inds]|] eqn:e; try discriminate.
  move/andP => [_ hk].
  destruct (map_option_out_cons_inv _ _ _ _ e) as [d [l' [-> hd]]].
  destruct (check_one_cofix_declared _ _ _ ltac:(now depelim hty) hd) as [i [md [id hdi]]].
  now exists kn, i, md, id.
Qed.
End Inv.

(** ** Environments whose positivity criterion rejects every block *)
Section NoInd.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
#[local] Existing Instance no_positivity.
#[local] Existing Instance no_positivity_stable.
Context (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma no_positivity_arities kn m : declared_minductive Σ kn m -> arities_decl m = m.
Proof.
  intros hd. destruct (on_inductive_positive (on_declared_minductive wfΣ hd)) as [e|[]]. exact e.
Qed.

Lemma no_positivity_body ind m id : declared_inductive Σ ind m id ->
  id.(ind_ctors) = [] /\ id.(ind_projs) = [] /\ id.(ind_kelim) = None /\ m.(ind_variance) = None.
Proof.
  intros [hm hn]. have e := no_positivity_arities _ _ hm.
  have eb : nth_error (ind_bodies (arities_decl m)) (inductive_ind ind) = Some id by rw e.
  cbn in eb. rw nth_error_map hn in eb. cbn in eb. injection eb as eb.
  rw -eb. repeat split. rw -e. reflexivity.
Qed.

Lemma no_positivity_recursivity kn i md id r :
  declared_inductive Σ (mkInd kn i) md id -> check_recursivity_kind (lookup_env Σ) kn r = false.
Proof.
  intros hd. have hd' := hd. destruct hd' as [hm hn].
  have hl := declared_minductive_to_gen (wfΣ := wfΣ) hm. unfold declared_minductive_gen in hl.
  destruct (no_positivity_body _ _ _ hd) as [_ [_ [hk _]]].
  unfold check_recursivity_kind. cbn in hl. rw hl.
  apply andb_false_intro2. apply negbTE. apply/negP. move/forallb_forall => h.
  have := h id (nth_error_In _ _ hn). rw hk. discriminate.
Qed.

Lemma no_positivity_fix Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_fixpoint Σ mfix -> False.
Proof.
  intros hty hw. destruct (wf_fixpoint_declared Σ wfΣ Γ mfix hty hw) as [kn [i [md [id [hd hk]]]]].
  rw (no_positivity_recursivity _ _ _ _ _ hd) in hk. discriminate.
Qed.

Lemma no_positivity_cofix Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_cofixpoint Σ mfix -> False.
Proof.
  intros hty hw. destruct (wf_cofixpoint_declared Σ wfΣ Γ mfix hty hw) as [kn [i [md [id [hd hk]]]]].
  rw (no_positivity_recursivity _ _ _ _ _ hd) in hk. discriminate.
Qed.

Lemma no_positivity_quot c cb : Σ.1.(retroknowledge) = Retroknowledge.empty ->
  declared_constant Σ c cb -> cb.(cst_quot) = None.
Proof.
  intros hr hd. destruct (on_declared_constant wfΣ hd) as [_ [hq]].
  unfold on_quot_decl in hq. destruct (cst_quot cb) as [k|]; [|reflexivity].
  destruct hq as [_ [_ [hs _]]]. cbn in hs. unfold quot_schema in hs. rw hr in hs. discriminate.
Qed.

Lemma no_positivity_uniq kn m m' : declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m'.
Proof.
  intros h h'. have e := declared_minductive_to_gen (wfΣ := wfΣ) h.
  have e' := declared_minductive_to_gen (wfΣ := wfΣ) h'.
  unfold declared_minductive_gen in e, e'. rw e in e'. now injection e' as ->.
Qed.

End NoInd.

Module ModelNoInductives (Import Z : IZFU).
Include ModelSound.ModelSound Z.
Import L.

Set Default Goal Selector "!".

Lemma empty_in_interp_sort v s : ∅ ∈ interp_sort v s.
Proof. unfold interp_sort. destruct Sort.to_csort; first [apply empty_in_univ|apply empty_in_power]. Qed.

(** The constructors of the blocks of [Σ]: never applied when no block has
    any, but [ind_fix_interp] still fixes their value. *)
Definition triv_ctor (Σ : global_env) (ind : inductive) (k : nat) (u : Instance.t) (v : valuation)
    (args : list ZFSet) : ZFSet :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
    match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
    | Some idecl => ctor_sem mdecl idecl k u v args
    | None => ∅
    end
  | _ => ∅
  end.

Definition g_triv (Σ : global_env) (gconst : kername -> Instance.t -> valuation -> ZFSet) : genv :=
  mk_genv gconst (fun _ _ _ _ => ∅) (triv_ctor Σ) (fun _ _ _ _ _ _ => []).

Lemma g_triv_ok Σ gconst :
  (forall c u1 u2 v1 v2, inst_agree u1 u2 v1 v2 -> gconst c u1 v1 ≡ gconst c u2 v2) ->
  genv_ok (g_triv Σ gconst).
Proof.
  intros hc. refine (mkAndS hc (mkAndS (fun _ _ _ _ _ _ _ => eqS_refl _) (mkAndS _ (fun _ _ _ _ _ _ _ _ _ => eqS_refl _)))).
  intros ind k u1 u2 v1 v2 args _. cbn. unfold triv_ctor.
  reflexivity.
Qed.

Section Triv.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
#[local] Existing Instance no_positivity.
#[local] Existing Instance no_positivity_stable.

Lemma def_types_typing (Σ : global_env_ext) (g : genv) Γ mfix :
  All (on_def_type (lift_typing1 (fun Δ t T => ((Σ ;;; Δ |- t : T) × Pty Σ g Δ t T)%type)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix.
Proof. intros h. eapply All_impl; [exact h|]. intros d hd. exact (lift_typing_impl hd (fun t T h => h.1)). Qed.

(** Every interpretation of the constants extends to one of all of [Σr]
    (any prefix of [Σ] serves), with nothing left to prove on the
    inductive side. *)
Theorem triv_ind_fix_interp_gen (Σr : global_env_ext) (Σ : global_env) gconst :
  wf Σr -> wf Σ -> (forall kn m, declared_minductive Σr kn m -> declared_minductive Σ kn m) ->
  ind_fix_interp Σr (g_triv Σ gconst).
Proof.
  intros wfr wfΣ hsub.
  pose proof (no_positivity_body Σr wfr) as hb.
  have hni : forall ind m id, declared_inductive Σr ind m id -> ~ ind_informative id.
  { intros ind m id hd [h|h]; destruct (hb _ _ _ hd) as [hc [_ [hk _]]]; contradiction. }
  have hnc : forall ind m id k cdecl, declared_inductive Σr ind m id -> nth_error id.(ind_ctors) k = Some cdecl -> False.
  { intros ind m id k cdecl hd hk. destruct (hb _ _ _ hd) as [hc _]. rw hc in hk. destruct k; discriminate. }
  constructor.
  - intros ind m id u v args hd hi. destruct (hni _ _ _ hd hi).
  - intros ind m id u v args x hd hi. destruct (hni _ _ _ hd hi).
  - intros. exact (empty_in_interp_sort _ _).
  - intros ind m id vr u u' v args hd hv. destruct (hb _ _ _ hd) as [_ [_ [_ e]]]. congruence.
  - intros ind k m id u v args [hm hn]. cbn. unfold triv_ctor.
    have hl := declared_minductive_to_gen (wfΣ := wfΣ) (hsub _ _ hm). unfold declared_minductive_gen in hl.
    rw hl hn. reflexivity.
  - intros ind k m id u v pv cv hd cdecl hk. destruct (hnc _ _ _ _ _ hd hk).
  - intros ind m id k cdecl u v pv hd hk. destruct (hnc _ _ _ _ _ hd hk).
  - intros ind m id s cdecl u v pv bs hd _ _ _ hk. destruct (hnc _ _ _ _ _ hd hk).
  - intros ind m id cdecl u v pv bs hd hp. destruct (hb _ _ _ hd) as [_ [e _]]. contradiction.
  - intros Γ mfix [_ [_ [hty [_ [hw _]]]]]. exfalso.
    exact (no_positivity_fix Σr wfr Γ mfix (def_types_typing _ _ _ _ hty) hw).
  - intros Γ mfix [_ [_ [hty [_ hw]]]].
    exact (no_positivity_cofix Σr wfr Γ mfix (def_types_typing _ _ _ _ hty) hw).
Qed.

Corollary triv_ind_fix_interp (Σ : global_env_ext) gconst :
  wf Σ -> ind_fix_interp Σ (g_triv Σ gconst).
Proof. intros wfΣ. exact (triv_ind_fix_interp_gen Σ Σ gconst wfΣ wfΣ (fun _ _ h => h)). Qed.

(** The syntactic facts: only the scope of the parameters is asked. *)
Theorem triv_decl_facts (Σ : global_env_ext) :
  wf Σ -> Σ.1.(retroknowledge) = Retroknowledge.empty ->
  (forall ind m id, declared_inductive Σ ind m id -> tclosed (declared_name Σ) 0 (List.rev m.(ind_params))) ->
  decl_facts Σ.
Proof.
  intros wfΣ hr hpar.
  pose proof (no_positivity_body Σ wfΣ) as hb.
  constructor.
  - intros ind m id hd. destruct (hb _ _ _ hd) as [hc _].
    destruct (on_declared_inductive (wfΣ := wfΣ) hd) as [hoi _].
    constructor.
    + exact (eq_sym (onNpars hoi)).
    + exact (hpar _ _ _ hd).
    + rw hc. constructor.
  - intros ind m id s k cdecl hd _ _ _ hk. destruct (hb _ _ _ hd) as [hc _]. rw hc in hk. destruct k; discriminate.
  - intros ind m id hd hirr. destruct (on_declared_inductive (wfΣ := wfΣ) hd) as [_ hob].
    pose proof (ind_relevance_compat hob) as h. rw hirr in h. exact (irrelevant_propositional _ h).
  - intros ind m id hd hp. destruct (hb _ _ _ hd) as [_ [e _]]. contradiction.
  - exact (no_positivity_uniq Σ wfΣ).
  - exact hr.
Qed.
End Triv.

End ModelNoInductives.
