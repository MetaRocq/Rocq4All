(** * ILStrong.v — strong reduction on open IL terms, at [F], without η
    (DESIGN.md §5, §10 M1)

    M1, ported from [model/theories/ILStrong.v].  [cred] contracts closed
    redexes only (its [isubst] does not lift); the readback reduces under
    binders, so its reductions are stated in this calculus:

    - [lift]/[lsubst]: shifting and parallel substitution *with* lifting,
      on every position [isubst] substitutes in (branch contexts' let
      bodies skipped: Σ-relative, E1);
    - [shead F]: [ihead F]'s six rules with [lsubst] for [isubst] (the ι
      contractum [liota], the unfolding [lunfold_fix]);
    - [sred F]: their closure under [cred]'s positions, no closedness;
    - [strong F]: its reflexive-transitive closure.  **No η**: the old
      [strong] also closed under η-expansion (the [vm_compute] readback
      η-expands partial applications); the lazy product's [force] mode
      never η-expands (§5), and the VM readback's quote mode is related at
      M3 modulo η there.

    [cred_sred]: on closed redexes the two calculi agree.  The old [gmap]
    (renaming with atoms abstracted into variables) is M2's, with the
    readback's fresh variables (R2's note on [tb_atom] beyond the table). *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Fixpoint lift (n k : nat) (t : il) {struct t} : il :=
  match t with
  | Irel i => if Nat.ltb i k then Irel i else Irel (i + n)
  | Iatom g => Iatom g
  | Iprod na A B => Iprod na (lift n k A) (lift n (S k) B)
  | Ilam na A b => Ilam na (lift n k A) (lift n (S k) b)
  | Ilet na d A b => Ilet na (lift n k d) (lift n k A) (lift n (S k) b)
  | Iapp f a => Iapp (lift n k f) (lift n k a)
  | Ictor r => Ictor r
  | Icase ci pars pr c brs =>
      Icase ci (map (lift n k) pars) (lift n (length (ci_pnames ci) + k) pr) (lift n k c)
            (map (fun br => (fst br, lift n (length (fst br) + k) (snd br))) brs)
  | Iproj p c => Iproj p (lift n k c)
  | Ifix mfix i =>
      Ifix (map (fun d => let '(na, ty, ra, b) := d in (na, lift n k ty, ra, lift n (length mfix + k) b)) mfix) i
  | Ithunk p => Ithunk (lift n k p)
  | Iforce p => Iforce (lift n k p)
  end.

Fixpoint lsubst (us : list il) (k : nat) (t : il) {struct t} : il :=
  match t with
  | Irel i =>
      if Nat.ltb i k then Irel i
      else match nth_error us (i - k) with Some u => lift k 0 u | None => Irel (i - length us) end
  | Iatom g => Iatom g
  | Iprod na A B => Iprod na (lsubst us k A) (lsubst us (S k) B)
  | Ilam na A b => Ilam na (lsubst us k A) (lsubst us (S k) b)
  | Ilet na d A b => Ilet na (lsubst us k d) (lsubst us k A) (lsubst us (S k) b)
  | Iapp f a => Iapp (lsubst us k f) (lsubst us k a)
  | Ictor r => Ictor r
  | Icase ci pars pr c brs =>
      Icase ci (map (lsubst us k) pars) (lsubst us (length (ci_pnames ci) + k) pr) (lsubst us k c)
            (map (fun br => (fst br, lsubst us (length (fst br) + k) (snd br))) brs)
  | Iproj p c => Iproj p (lsubst us k c)
  | Ifix mfix i =>
      Ifix (map (fun d => let '(na, ty, ra, b) := d in (na, lsubst us k ty, ra, lsubst us (length mfix + k) b)) mfix) i
  | Ithunk p => Ithunk (lsubst us k p)
  | Iforce p => Iforce (lsubst us k p)
  end.

(** The ι contractum and the unfolding, with lifting ([ictx_subst]/[iiota]/
    [iunfold_fix] of [ILRed.v] with [lsubst]). *)
Fixpoint lctx_subst (pars : list il) (ctx : list (option il)) (rfields : list il) : list il :=
  match ctx with
  | [] => []
  | Some b :: ctx' => let s := lctx_subst pars ctx' rfields in lsubst (s ++ List.rev pars) 0 b :: s
  | None :: ctx' => match rfields with a :: rf => a :: lctx_subst pars ctx' rf | [] => [] end
  end.

Definition liota (npar : nat) (pars args : list il) (br : list (aname * option il) * il) : il :=
  lsubst (lctx_subst pars (map snd (fst br)) (List.rev (skipn npar args))) 0 (snd br).

Definition lunfold_fix (mfix : list (aname * il * nat * il)) (i : nat) : option (nat * il) :=
  match nth_error mfix i with
  | Some d => Some (fd_rarg d, lsubst (ifix_subst mfix) 0 (fd_body d))
  | None => None
  end.

(** ** On closed substituends, [lsubst] is [isubst] (R4 §2.7) *)

Lemma lift_iclosed : forall t n k, iclosed k t = true -> lift n k t = t.
Proof.
  induction t using il_ind'; intros n' k Hcl; cbn -[Nat.ltb] in *.
  - apply Nat.ltb_lt in Hcl. destruct (Nat.ltb_spec n k); [reflexivity|lia].
  - reflexivity.
  - apply andb_prop in Hcl as [H1 H2]. f_equal; eauto.
  - apply andb_prop in Hcl as [H1 H2]. f_equal; eauto.
  - apply andb_prop in Hcl as [Hcl H3]. apply andb_prop in Hcl as [H1 H2]. f_equal; eauto.
  - apply andb_prop in Hcl as [H1 H2]. f_equal; eauto.
  - reflexivity.
  - rename H into Hpars, H0 into Hbrs.
    apply andb_prop in Hcl as [Hcl Hb]. apply andb_prop in Hcl as [Hcl Hc]. apply andb_prop in Hcl as [Hp Hr].
    f_equal; eauto.
    + rewrite forallb_forall in Hp. rewrite Forall_forall in Hpars.
      rewrite <- (map_id pars) at 2. apply map_ext_in. intros a Ha. eapply Hpars; eauto.
    + rewrite forallb_forall in Hb. rewrite Forall_forall in Hbrs.
      rewrite <- (map_id brs) at 2. apply map_ext_in. intros [ctx b] Hx.
      specialize (Hb _ Hx). specialize (Hbrs _ Hx). cbn in *. apply andb_prop in Hb as [_ Hb].
      f_equal. eapply (proj2 Hbrs). exact Hb.
  - f_equal; eauto.
  - rename H into Hm. f_equal. rewrite forallb_forall in Hcl. rewrite Forall_forall in Hm.
    rewrite <- (map_id mfix) at 2. apply map_ext_in. intros [[[na ty] ra] b] Hx.
    specialize (Hcl _ Hx). specialize (Hm _ Hx). cbn in *. apply andb_prop in Hcl as [H1 H2].
    destruct Hm as [Hty Hbd]. rewrite (Hty n' k H1), (Hbd n' _ H2). reflexivity.
  - f_equal; eauto.
  - f_equal; eauto.
Qed.

(** Any [t]: out-of-range indices are [Irel (i - length us)] on both sides,
    and neither touches branch-context let bodies. *)
Lemma lsubst_isubst : forall t us k, forallb (iclosed 0) us = true -> lsubst us k t = isubst us k t.
Proof.
  induction t using il_ind'; intros us k Hus; cbn -[Nat.ltb Nat.leb].
  - destruct (Nat.ltb_spec n k), (Nat.leb_spec k n); try lia; [reflexivity|].
    destruct (nth_error us (n - k)) as [u|] eqn:E; [|reflexivity].
    apply lift_iclosed. eapply iclosed_up; [|rewrite forallb_forall in Hus; apply Hus; eapply nth_error_In; eauto].
    lia.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - reflexivity.
  - rewrite Forall_forall in H, H0. f_equal; auto.
    + apply map_ext_in. intros a Ha. auto.
    + apply map_ext_in. intros [ctx b] Hx. cbn. f_equal. apply (proj2 (H0 _ Hx)). exact Hus.
  - f_equal; auto.
  - rewrite Forall_forall in H. f_equal. apply map_ext_in. intros [[[na ty] ra] b] Hx.
    destruct (H _ Hx) as [H1 H2]. cbn in *. rewrite H1, H2 by exact Hus. reflexivity.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Local Lemma lctx_ictx_subst : forall pars ctx rf, forallb (iclosed 0) pars = true ->
  forallb (iclosed 0) (ictx_subst pars ctx rf) = true -> lctx_subst pars ctx rf = ictx_subst pars ctx rf.
Proof.
  intros pars ctx; induction ctx as [|[b|] ctx IH]; intros rf Hp Hs; cbn in *.
  - reflexivity.
  - apply andb_prop in Hs as [_ Hs']. rewrite (IH rf Hp Hs'). f_equal. apply lsubst_isubst.
    rewrite forallb_app, Hs', forallb_rev'. exact Hp.
  - destruct rf as [|a rf]; [reflexivity|]. cbn in Hs. apply andb_prop in Hs as [_ Hs].
    rewrite (IH rf Hp Hs). reflexivity.
Qed.

Section Strong.
Variables (rd : readings) (glob : nat -> il) (F : flags).

Inductive shead : il -> il -> Prop :=
| sh_beta na A b a : f_beta F = true -> shead (Iapp (Ilam na A b) a) (lsubst [a] 0 b)
| sh_zeta na d A b : f_zeta F = true -> shead (Ilet na d A b) (lsubst [d] 0 b)
| sh_iota ci pars pr r args brs br :
    f_iota F = true -> cr_ind rd r = ci_ind_i ci -> nth_error brs (cr_c rd r) = Some br ->
    length args = ci_npar_i ci + iassum (fst br) ->
    shead (Icase ci pars pr (mkIApps (Ictor r) args) brs) (liota (ci_npar_i ci) pars args br)
| sh_proj p r args a :
    f_proj F p = true -> cr_ind rd r = pr_ind rd p -> cr_c rd r = 0 ->
    nth_error args (pr_npars rd p + pr_arg rd p) = Some a ->
    shead (Iproj p (mkIApps (Ictor r) args)) a
| sh_fix mfix i args narg fn :
    f_fix F = true -> lunfold_fix mfix i = Some (narg, fn) -> iis_constructor narg args = true ->
    shead (mkIApps (Ifix mfix i) args) (mkIApps fn args)
| sh_delta g : f_delta F g = true -> shead (Iatom g) (glob g).

(** [cred]'s positions, open redexes allowed. *)
Inductive sred : il -> il -> Prop :=
| sr_head t u : shead t u -> sred t u
| sr_prod_l na A A' B : sred A A' -> sred (Iprod na A B) (Iprod na A' B)
| sr_prod_r na A B B' : sred B B' -> sred (Iprod na A B) (Iprod na A B')
| sr_lam_l na A A' b : sred A A' -> sred (Ilam na A b) (Ilam na A' b)
| sr_lam_r na A b b' : sred b b' -> sred (Ilam na A b) (Ilam na A b')
| sr_let_d na d d' A b : sred d d' -> sred (Ilet na d A b) (Ilet na d' A b)
| sr_let_ty na d A A' b : sred A A' -> sred (Ilet na d A b) (Ilet na d A' b)
| sr_let_b na d A b b' : sred b b' -> sred (Ilet na d A b) (Ilet na d A b')
| sr_app_l f f' a : sred f f' -> sred (Iapp f a) (Iapp f' a)
| sr_app_r f a a' : sred a a' -> sred (Iapp f a) (Iapp f a')
| sr_case_par ci p1 x x' p2 pr c brs : sred x x' ->
    sred (Icase ci (p1 ++ x :: p2) pr c brs) (Icase ci (p1 ++ x' :: p2) pr c brs)
| sr_case_ret ci pars pr pr' c brs : sred pr pr' -> sred (Icase ci pars pr c brs) (Icase ci pars pr' c brs)
| sr_case_scr ci pars pr c c' brs : sred c c' -> sred (Icase ci pars pr c brs) (Icase ci pars pr c' brs)
| sr_case_br ci pars pr c b1 ctx b b' b2 : sred b b' ->
    sred (Icase ci pars pr c (b1 ++ (ctx, b) :: b2)) (Icase ci pars pr c (b1 ++ (ctx, b') :: b2))
| sr_proj p c c' : sred c c' -> sred (Iproj p c) (Iproj p c')
| sr_fix_ty m1 na ty ty' ra b m2 i : sred ty ty' ->
    sred (Ifix (m1 ++ (na, ty, ra, b) :: m2) i) (Ifix (m1 ++ (na, ty', ra, b) :: m2) i)
| sr_fix_body m1 na ty ra b b' m2 i : sred b b' ->
    sred (Ifix (m1 ++ (na, ty, ra, b) :: m2) i) (Ifix (m1 ++ (na, ty, ra, b') :: m2) i).

Definition strong : il -> il -> Prop := clos_refl_trans il sred.

Local Lemma ihead_shead : forall t u, ihead rd glob F t u -> iclosed 0 t = true -> shead t u.
Proof.
  intros t u H Ht. destruct H.
  - cbn in Ht. apply andb_prop in Ht as [_ Ha].
    rewrite <- lsubst_isubst by (cbn; rewrite Ha; reflexivity). apply sh_beta; assumption.
  - cbn in Ht. apply andb_prop in Ht as [Ht _]. apply andb_prop in Ht as [Hd _].
    rewrite <- lsubst_isubst by (cbn; rewrite Hd; reflexivity). apply sh_zeta; assumption.
  - cbn in Ht. apply andb_prop in Ht as [Ht Hbrs]. apply andb_prop in Ht as [Ht Hc].
    apply andb_prop in Ht as [Hp _]. rewrite iclosed_mkIApps in Hc. apply andb_prop in Hc as [_ Ha].
    rewrite forallb_forall in Hbrs. specialize (Hbrs br (nth_error_In _ _ H1)).
    apply andb_prop in Hbrs as [Hctx _]. rewrite ctxc_ictx_closed in Hctx.
    destruct (ictx_subst_closed pars (map snd (fst br)) (List.rev (skipn (ci_npar_i ci) args)) Hp)
      as [_ E2].
    + rewrite forallb_rev'. rewrite <- (firstn_skipn (ci_npar_i ci) args) in Ha.
      rewrite forallb_app in Ha. apply andb_prop in Ha as [_ Ha]. exact Ha.
    + exact Hctx.
    + rewrite length_rev, length_skipn, <- iassum_nassum_o. lia.
    + replace (iiota (ci_npar_i ci) pars args br) with (liota (ci_npar_i ci) pars args br).
      * apply sh_iota; assumption.
      * unfold liota, iiota. rewrite lctx_ictx_subst by assumption. apply lsubst_isubst. exact E2.
  - apply sh_proj; assumption.
  - rewrite iclosed_mkIApps in Ht. apply andb_prop in Ht as [Hf _].
    apply sh_fix with narg; [assumption| |assumption].
    unfold lunfold_fix. unfold iunfold_fix in H0. destruct (nth_error mfix i); [|discriminate].
    rewrite lsubst_isubst by (eapply ifix_subst_closed; eauto). exact H0.
  - apply sh_delta; assumption.
Qed.

(** On closed redexes the two calculi agree.  (R4 §2.7, approved at R5:
    the former premise "δ bodies closed", [forall g, f_delta F g = true ->
    iclosed 0 (glob g) = true], is used by no case — δ contracts to [glob g]
    on both sides — and is dropped; this strengthens both theorems.) *)
Theorem cred_sred : forall t u, cred rd glob F t u -> sred t u.
Proof.
  intros t u H. induction H; try (constructor; assumption).
  apply sr_head. apply ihead_shead; assumption.
Qed.

Corollary ired_strong : forall t u, ired rd glob F t u -> strong t u.
Proof.
  intros t u H. induction H.
  - apply rt_step, cred_sred. assumption.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

End Strong.
