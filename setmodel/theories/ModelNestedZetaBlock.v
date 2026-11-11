(* Distributed under the terms of the MIT license. *)
(** * Let-in constructor fields: the semantics of the zeta pass (run 20, Z3)

    A constructor telescope and its smashed form ([smash_context]) consume
    the same values for their assumptions and are satisfied by the same
    lists of values; a term read after the telescope denotes what its
    [mvp_zeta_term] image denotes after the smashed telescope.  So the
    carrier, the constructor values and the indices of a block and of its
    zeta image ([mvp_zeta_block]) agree. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedEnvCons ModelNestedNewInd ModelNestedTauCert.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpNormPass NestedMvpZeta ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import ModelNestedNormBlock.

Module ModelNestedZetaBlock (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedNormBlock.ModelNestedNormBlock Z C.
Import L.
Set Default Goal Selector "!".

Section ZetaSem.
Context (g : genv) (v : valuation).

Lemma zs_subst1_env b δ : forall i, subst_env g v [b] 0 δ i ≡ scons (interp g v δ b) δ i.
Proof. intros i. exact (trans (subst_env_single g v b 0 δ i) (ins_0 _ _ i)). Qed.

Lemma zs_tenv_subst b A δ bs : forall i,
  tenv g v (List.rev A) (scons (interp g v δ b) δ) bs i ≡
  subst_env g v [b] #|A| (tenv g v (List.rev (subst_context [b] 0 A)) δ bs) i.
Proof.
  intros i. destruct (Nat.ltb_spec i #|A|) as [hi|hi].
  - unfold subst_env at 1. rw (proj2 (Nat.ltb_lt _ _) hi).
    refine (trans _ (sym (tenv_subst_context g v [b] 0 A δ bs i hi))).
    apply tenv_ext. intros j. exact (sym (zs_subst1_env b δ j)).
  - replace i with (#|List.rev A| + (i - #|A|)) by (rw List.length_rev; lia).
    refine (trans (tenv_shift _ _ _ _ _ _) _).
    unfold subst_env. rw List.length_rev.
    rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : #|A| <= #|A| + (i - #|A|))).
    replace (#|A| + (i - #|A|) - #|A|) with (i - #|A|) by lia.
    destruct (i - #|A|) as [|n] eqn:hn; cbn [length].
    + cbn. apply interp_ext. intros m.
      have e := tenv_shift g v (List.rev (subst_context [b] 0 A)) δ bs m.
      rw List.length_rev subst_context_length in e. exact (sym e).
    + destruct (Nat.ltb_spec (S n) 1); [lia|].
      replace (#|A| + S n - 1) with (#|List.rev (subst_context [b] 0 A)| + n)
        by (rw List.length_rev subst_context_length; lia).
      exact (sym (tenv_shift g v (List.rev (subst_context [b] 0 A)) δ bs n)).
Qed.

Lemma zs_rev_let (acc Γ : context) d :
  List.rev (acc ++ d :: Γ) = List.rev Γ ++ (d :: List.rev acc).
Proof. rw rev_app_distr /=. now rw -app_assoc. Qed.

(** The zeta pass on a telescope, with its accumulator. *)
Lemma zs_smash Γ : forall acc γ bs,
  (tsat g v (List.rev (acc ++ Γ)) γ bs ↔ tsat g v (List.rev (smash_context acc Γ)) γ bs) ∧
  (forall t, interp g v (tenv g v (List.rev (acc ++ Γ)) γ bs) t ≡
             interp g v (tenv g v (List.rev (smash_context acc Γ)) γ bs) (mvp_zeta_term acc Γ t)).
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; intros acc γ bs.
  - cbn. rw app_nil_r. split; [split; intros h; exact h|intros t; reflexivity].
  - cbn [smash_context mvp_zeta_term decl_body].
    destruct (IH (subst_context [b] 0 acc) γ bs) as [IH1 IH2].
    rw rev_app_distr in IH1 IH2. rw zs_rev_let.
    set (δ := tenv g v (List.rev Γ) γ bs). set (bs' := skipn (context_assumptions (List.rev Γ)) bs).
    split; [split|].
    + intros h. apply (fstS IH1). apply (sndS (tsat_app _ _ _ _ _ _)).
      destruct (fstS (tsat_app _ _ _ _ _ _) h) as [h1 h2]. split; [exact h1|].
      apply (sndS (tsat_subst_context g v [b] 0 acc δ bs')).
      cbn [tsat decl_body] in h2.
      refine (tsat_ext g v (List.rev acc) _ _ _ _ h2). intros j. exact (sym (zs_subst1_env b δ j)).
    + intros h. apply (sndS IH1) in h.
      destruct (fstS (tsat_app _ _ _ _ _ _) h) as [h1 h2]. apply (sndS (tsat_app _ _ _ _ _ _)).
      split; [exact h1|]. cbn [tsat decl_body].
      apply (fstS (tsat_subst_context g v [b] 0 acc δ bs')) in h2.
      refine (tsat_ext g v (List.rev acc) _ _ _ _ h2). exact (zs_subst1_env b δ).
    + intros t. refine (trans _ (IH2 _)).
      refine (trans (interp_ext _ _ _ _ _ (tenv_app _ _ _ _ _ _)) _).
      refine (trans _ (interp_ext _ _ _ _ _ (fun i => sym (tenv_app _ _ _ _ _ _ i)))).
      cbn [tenv decl_body]. fold δ bs'.
      refine (trans (interp_ext _ _ _ _ _ (zs_tenv_subst b acc δ bs')) _).
      exact (sym (interp_subst g v _ _ _ _)).
  - cbn [smash_context mvp_zeta_term decl_body].
    have e : List.rev (acc ++ {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |} :: Γ) =
             List.rev ((acc ++ [{| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |}]) ++ Γ)
      by now rw -app_assoc.
    rw e. exact (IH _ γ bs).
Qed.

Lemma zs_tsat Γ γ bs :
  tsat g v (List.rev Γ) γ bs ↔ tsat g v (List.rev (smash_context [] Γ)) γ bs.
Proof. exact (fstS (zs_smash Γ [] γ bs)). Qed.

Lemma zs_interp Γ γ bs t :
  interp g v (tenv g v (List.rev Γ) γ bs) t ≡
  interp g v (tenv g v (List.rev (smash_context [] Γ)) γ bs) (mvp_zeta_term [] Γ t).
Proof. exact (sndS (zs_smash Γ [] γ bs) t). Qed.

(** ** Smallness *)

Lemma zs_tsmall_ext k T γ γ' : (forall i, γ i ≡ γ' i) -> tsmall g v k T γ -> tsmall g v k T γ'.
Proof.
  induction T as [|d T IH] in γ, γ' |- *; cbn; [intros _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros e. apply IH. apply scons_ext; [exact (interp_ext _ _ _ _ _ e)|exact e].
  - intros e [h1 h2]. pose proof (interp_ext g v (decl_type d) _ _ e) as et. split.
    + exact (transpS (fun X => X ∈ 𝕍 k) et h1).
    + intros a ha. apply (IH (scons a γ)); [exact (scons_ext _ _ _ _ (eqS_refl _) e)|].
      exact (h2 a (transpS (fun X => a ∈ X) (sym et) ha)).
Qed.

Lemma zs_map_tel_rec_small k F T E E' n Ea Eb :
  sem_shift g v F E E' ->
  (forall i, i < n -> Ea i ≡ Eb i) ->
  (forall i, Ea (n + i) ≡ E i) -> (forall i, Eb (n + i) ≡ E' i) ->
  (tsmall g v k (mapi_rec (fun j d => map_decl (F j) d) T n) Ea ↔ tsmall g v k T Eb).
Proof.
  intros hF. induction T as [|d T IH] in n, Ea, Eb |- *; intros hlo hEa hEb; cbn.
  - split; intros h; exact h.
  - destruct d as [na [b|] ty s]; cbn.
    + pose proof (hF n b Ea Eb hlo hEa hEb) as hb.
      assert (hlo' : forall i, i < S n -> scons (interp g v Ea (F n b)) Ea i ≡ scons (interp g v Eb b) Eb i)
        by (intros [|i] hi; [exact hb|apply hlo; lia]).
      exact (IH (S n) _ _ hlo' (fun i => hEa i) (fun i => hEb i)).
    + pose proof (hF n ty Ea Eb hlo hEa hEb) as hty.
      assert (hcons : forall x, (forall i, i < S n -> scons x Ea i ≡ scons x Eb i))
        by (intros x [|i] hi; [reflexivity|apply hlo; lia]).
      split.
      * intros [h1 h2]. split; [exact (transpS (fun X => X ∈ 𝕍 k) hty h1)|].
        intros a ha. apply (fstS (IH (S n) (scons a Ea) (scons a Eb) (hcons a) (fun i => hEa i) (fun i => hEb i))).
        exact (h2 a (transpS (fun X => a ∈ X) (sym hty) ha)).
      * intros [h1 h2]. split; [exact (transpS (fun X => X ∈ 𝕍 k) (sym hty) h1)|].
        intros a ha. apply (sndS (IH (S n) (scons a Ea) (scons a Eb) (hcons a) (fun i => hEa i) (fun i => hEb i))).
        exact (h2 a (transpS (fun X => a ∈ X) hty ha)).
Qed.

Lemma zs_tsmall_subst_context k s n Δ E :
  tsmall g v k (List.rev (subst_context s n Δ)) E ↔ tsmall g v k (List.rev Δ) (subst_env g v s n E).
Proof.
  unfold subst_context. rw rev_fold_context_k.
  exact (zs_map_tel_rec_small k _ _ E _ 0 E _ (sem_shift_subst g v s n E)
           (fun i hi => match Nat.nlt_0_r i hi with end) (fun i => eqS_refl _) (fun i => eqS_refl _)).
Qed.

Lemma zs_tsmall_app k T1 T2 γ :
  tsmall g v k (T1 ++ T2) γ ↔
  (tsmall g v k T1 γ ∧ forall bs, tsat g v T1 γ bs -> tsmall g v k T2 (tenv g v T1 γ bs)).
Proof.
  induction T1 as [|d T1 IH] in γ |- *; cbn.
  - split; [intros h; split; [exact ttS|intros _ _; exact h]|intros [_ h]; exact (h [] ttS)].
  - destruct (decl_body d) as [b|]; [apply IH|]. split.
    + intros [h1 h2]. split; [split; [exact h1|]|].
      * intros a ha. exact (fstS (fstS (IH _) (h2 a ha))).
      * intros bs [hb hs]. exact (sndS (fstS (IH _) (h2 _ hb)) _ hs).
    + intros [[h1 h2] h3]. split; [exact h1|]. intros a ha. apply (sndS (IH _)). split; [exact (h2 a ha)|].
      intros bs hs. exact (h3 (a :: bs) (mkAndS ha hs)).
Qed.

Lemma zs_smash_small k Γ : forall acc γ,
  tsmall g v k (List.rev (acc ++ Γ)) γ ↔ tsmall g v k (List.rev (smash_context acc Γ)) γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; intros acc γ.
  - cbn. rw app_nil_r. split; intros h; exact h.
  - cbn [smash_context]. have IH1 := IH (subst_context [b] 0 acc) γ.
    rw rev_app_distr in IH1. rw zs_rev_let. split.
    + intros h. apply (fstS IH1). apply (sndS (zs_tsmall_app _ _ _ _)).
      destruct (fstS (zs_tsmall_app _ _ _ _) h) as [h1 h2]. split; [exact h1|].
      intros bs hs. apply (sndS (zs_tsmall_subst_context k [b] 0 acc _)).
      have h3 := h2 bs hs. cbn [tsmall decl_body] in h3.
      refine (zs_tsmall_ext k (List.rev acc) _ _ _ h3). intros j. exact (sym (zs_subst1_env b _ j)).
    + intros h. apply (sndS IH1) in h.
      destruct (fstS (zs_tsmall_app _ _ _ _) h) as [h1 h2]. apply (sndS (zs_tsmall_app _ _ _ _)).
      split; [exact h1|]. intros bs hs. cbn [tsmall decl_body].
      have h3 := fstS (zs_tsmall_subst_context k [b] 0 acc _) (h2 bs hs).
      refine (zs_tsmall_ext k (List.rev acc) _ _ _ h3). exact (zs_subst1_env b _).
  - cbn [smash_context].
    have e : List.rev (acc ++ {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |} :: Γ) =
             List.rev ((acc ++ [{| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |}]) ++ Γ)
      by now rw -app_assoc.
    rw e. exact (IH _ γ).
Qed.

Lemma zs_tsmall k Γ γ : tsmall g v k (List.rev Γ) γ ↔ tsmall g v k (List.rev (smash_context [] Γ)) γ.
Proof. exact (zs_smash_small k Γ [] γ). Qed.

Lemma zs_tset Γ γ : tset g v (List.rev Γ) γ ≡ tset g v (List.rev (smash_context [] Γ)) γ.
Proof.
  have ea : context_assumptions (List.rev Γ) = context_assumptions (List.rev (smash_context [] Γ)).
  { rw !context_assumptions_rev mvp_zeta_smash_assumptions. reflexivity. }
  apply ZFext; intros x hx; apply in_tset in hx; apply in_tset;
    destruct hx as [bs [h1 [h2 h3]]]; exists bs; split; try exact h1; split.
  - rw -ea. exact h2.
  - exact (fstS (zs_tsat Γ γ bs) h3).
  - rw ea. exact h2.
  - exact (sndS (zs_tsat Γ γ bs) h3).
Qed.

(** ** The zeta map at a depth, semantically *)

Lemma zs_env_agree (j : nat) (E Ea Eb : nat -> ZFSet) :
  (forall i, i < j -> Ea i ≡ Eb i) -> (forall i, Ea (j + i) ≡ E i) -> (forall i, Eb (j + i) ≡ E i) ->
  forall m, Ea m ≡ Eb m.
Proof.
  intros hlo ha hb m. destruct (Nat.ltb_spec m j) as [hm|hm]; [exact (hlo m hm)|].
  replace m with (j + (m - j)) by lia. exact (trans (ha _) (sym (hb _))).
Qed.

Lemma zs_zt_shift Γ : forall γ bs,
  sem_shift g v (fun j => mvp_zt j Γ) (tenv g v (List.rev (smash_context [] Γ)) γ bs) (tenv g v (List.rev Γ) γ bs).
Proof.
  induction Γ as [|d Γ IH]; intros γ bs j t Ea Eb hlo ha hb.
  - cbn in *. apply interp_ext. exact (zs_env_agree j γ Ea Eb hlo ha hb).
  - destruct (decl_body d) as [b|] eqn:hdb.
    + rw (mvp_smash_nil_let _ _ _ hdb) in ha. cbn [mvp_zt]. rw hdb.
      set (Er := tenv g v (List.rev Γ) γ bs).
      set (Ec := fun m => if m <? j then Eb m else Er (m - j)).
      refine (trans (IH γ bs j _ Ea Ec _ ha _) _).
      * intros i hi. unfold Ec. rw (proj2 (Nat.ltb_lt _ _) hi). exact (hlo i hi).
      * intros i. unfold Ec. rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : j <= j + i)).
        replace (j + i - j) with i by lia. reflexivity.
      * have e := sem_shift_subst g v [b] 0 Er j t Ec Eb.
        rw Nat.add_0_r in e. apply e.
        -- intros i hi. unfold Ec. now rw (proj2 (Nat.ltb_lt _ _) hi).
        -- intros i. unfold Ec. rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : j <= j + i)).
           replace (j + i - j) with i by lia. reflexivity.
        -- intros i. refine (trans (hb i) _). refine (trans _ (sym (zs_subst1_env b Er i))).
           cbn [List.rev]. refine (trans (tenv_app g v _ _ _ _ i) _). cbn. rw hdb. reflexivity.
    + rw (mvp_smash_nil_ass _ _ hdb) in ha. cbn [mvp_zt]. rw hdb.
      set (Er := tenv g v (List.rev Γ) γ bs).
      apply (IH γ bs (S j) t Ea Eb).
      * intros i hi. destruct (Nat.ltb_spec i j) as [hij|hij]; [exact (hlo i hij)|].
        replace i with (j + 0) by lia. refine (trans (ha 0) _). refine (trans _ (sym (hb 0))).
        cbn [List.rev]. refine (trans (tenv_app g v _ _ _ _ 0) _). refine (trans _ (sym (tenv_app g v _ _ _ _ 0))).
        cbn. rw hdb. cbn.
        rw !context_assumptions_rev mvp_zeta_smash_assumptions. reflexivity.
      * intros i. replace (S j + i) with (j + S i) by lia. refine (trans (ha (S i)) _).
        cbn [List.rev]. refine (trans (tenv_app g v _ _ _ _ (S i)) _). cbn. rw hdb. reflexivity.
      * intros i. replace (S j + i) with (j + S i) by lia. refine (trans (hb (S i)) _).
        cbn [List.rev]. refine (trans (tenv_app g v _ _ _ _ (S i)) _). cbn. rw hdb. reflexivity.
Qed.

End ZetaSem.


(** ** Interpretations that differ only on the branches of the block *)

Lemma zs_nocase_box g g' v t kn :
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ->
  (forall ind u v args, g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ->
  (forall ind k u v args, g.(g_ctor) ind k u v args ≡ g'.(g_ctor) ind k u v args) ->
  (forall ind k u v pv cv, negb (kn == ind.(inductive_mind)) ->
     g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) ind k u v pv cv) ->
  Box (forall γ, mvp_nocase kn t -> interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hc hi hk hb.
  induction t using term_forall_list_ind; constructor; intros γ ht; cbn in *;
    rtoProp; try reflexivity; try discriminate.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply IHt1|intros a _; now apply IHt2].
    + apply setPi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _ ltac:(assumption)) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ ltac:(assumption)) (IHt4 γ ltac:(assumption))).
  - now apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u v _)).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u v _)).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
    + now apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h _ ltac:(assumption)) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ ltac:(assumption))).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      rtoProp. exact (h γ ltac:(assumption)).
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. rtoProp. exact (h _ ltac:(assumption)).
  - destruct IHt as [IHt]. exact (IHt γ ht).
Qed.

End ModelNestedZetaBlock.
