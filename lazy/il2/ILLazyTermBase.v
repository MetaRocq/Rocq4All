(** * ILLazyTermBase.v — generic lemmas for the halting proof of the tree evaluator (R7c)

    Facts that need none of [ILLazyTerm]'s section hypotheses: the order
    [olt] around application spines and substitutions (a variable the code
    uses is a subterm of the decoding), [fvs] under binders, the atoms of
    code ([acode]), the kernel steps' order ([kcred], [kolt]: §4b), the
    evaluator's one-step unfoldings ([ueval_case_S] and [uapply_S] with
    T1/T2), the prefix structure of the linker's table, and the calculus
    steps of the fired rows (ι, projection, fixpoint) on decodings. *)

From Stdlib Require Import List Arith Lia Relations PArith.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyOrd.
From Stdlib Require Import Wellfounded.
From IL2 Require ILStepCalc.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Local Arguments Thunk.force : simpl never.
Local Arguments Thunk.delay : simpl never.
Local Arguments Thunk.pure : simpl never.

(** ** 1. Subterms and the order *)

Lemma isub_rt_trans : forall a b c, isub_rt a b -> isub_rt b c -> isub_rt a c.
Proof.
  intros a b c H1 H2. unfold isub_rt in *. apply clos_rt_rt1n. apply clos_rt1n_rt in H1, H2.
  eapply rt_trans; eassumption.
Qed.

Lemma isub_rt_refl : forall a, isub_rt a a.
Proof. intros a. constructor. Qed.

Lemma isub_rt_one : forall a b, isubp a b -> isub_rt a b.
Proof. intros a b H. econstructor; [exact H|constructor]. Qed.

Lemma isub_rt_snoc : forall a b c, isub_rt a b -> isubp b c -> isub_rt a c.
Proof. intros a b c H1 H2. eapply isub_rt_trans; [exact H1|apply isub_rt_one; exact H2]. Qed.

Lemma isub_mkIApps_head : forall f args, isub_rt f (mkIApps f args).
Proof.
  intros f args; revert f; induction args as [|a args IH]; intros f; cbn; [constructor|].
  eapply isub_rt_trans; [|apply IH]. apply isub_rt_one. constructor.
Qed.

Lemma isub_mkIApps_arg : forall f args a, In a args -> isub_rt a (mkIApps f args).
Proof.
  intros f args; revert f; induction args as [|b args IH]; intros f a Ha; cbn in *; [contradiction|].
  destruct Ha as [<-|Ha]; [|apply IH; exact Ha].
  eapply isub_rt_trans; [|apply isub_mkIApps_head]. apply isub_rt_one. constructor.
Qed.

Section Ord2.
Variables (rd : readings) (glob : gidx -> il) (F : flags).
Local Abbreviation olt := (olt rd glob F).
Local Abbreviation R := (ired rd glob F).
Local Abbreviation CR := (cred rd glob F).

(** [u] at or below [T]. *)
Definition ole (u T : il) : Prop := u = T \/ olt u T.

Lemma ole_refl : forall u, ole u u.
Proof. left. reflexivity. Qed.

Lemma ole_trans : forall a b c, ole a b -> ole b c -> ole a c.
Proof.
  intros a b c [<-|H1] [<-|H2]; unfold ole; auto. right. eapply olt_trans; eassumption.
Qed.

Lemma olt_ole : forall a b c, olt a b -> ole b c -> olt a c.
Proof. intros a b c H1 [<-|H2]; [exact H1|eapply olt_trans; eassumption]. Qed.

Lemma ole_olt : forall a b c, ole a b -> olt b c -> olt a c.
Proof. intros a b c [<-|H1] H2; [exact H2|eapply olt_trans; eassumption]. Qed.

Lemma ired_ole : forall t u, R t u -> ole u t.
Proof. intros t u H. destruct (ired_olt rd glob F t u H) as [->|H']; [left; reflexivity|right; exact H']. Qed.

Lemma isub_ole : forall a b, isub_rt a b -> ole a b.
Proof.
  intros a b H. induction H as [a|a c b H1 _ IH]; [left; reflexivity|].
  right. eapply olt_ole; [apply olt_sub; exact H1|exact IH].
Qed.

Lemma isubp_isub_olt : forall a b c, isubp a b -> isub_rt b c -> olt a c.
Proof. intros a b c H1 H2. eapply olt_ole; [apply olt_sub; exact H1|apply isub_ole; exact H2]. Qed.

Lemma olt_mkIApps_head : forall f args, args <> [] -> olt f (mkIApps f args).
Proof.
  intros f [|a args] H; [contradiction|]. cbn. eapply isubp_isub_olt; [|apply isub_mkIApps_head]. constructor.
Qed.

Lemma olt_mkIApps_arg : forall f args a, In a args -> olt a (mkIApps f args).
Proof.
  intros f args; revert f; induction args as [|b args IH]; intros f a Ha; cbn in *; [contradiction|].
  destruct Ha as [<-|Ha]; [|apply IH; exact Ha].
  eapply isubp_isub_olt; [|apply isub_mkIApps_head]. constructor.
Qed.

(** A reduct in several steps, then one step. *)
Lemma olt_ired_cred : forall t u v, R t u -> CR u v -> olt v t.
Proof. intros t u v H1 H2. eapply olt_ole; [apply olt_red; exact H2|apply ired_ole; exact H1]. Qed.

End Ord2.

(** ** 2. Free variables *)

Lemma fvs_shift : forall t d k j, In j (fvs (d + k) t) <-> In (j + k) (fvs d t).
Proof.
  induction t using il_ind'; intros d k j; cbn [fvs]; rewrite ?in_app_iff.
  - destruct (Nat.ltb_spec n (d + k)), (Nat.ltb_spec n d); cbn; split; intros H'; try tauto; lia.
  - tauto.
  - rewrite IHt1, <- (IHt2 (S d) k). reflexivity.
  - rewrite IHt1, <- (IHt2 (S d) k). reflexivity.
  - rewrite IHt1, IHt2, <- (IHt3 (S d) k). reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
  - tauto.
  - rename H into Hp, H0 into Hb. rewrite Forall_forall in Hp, Hb. rewrite !in_flat_map.
    replace (length (ci_pnames ci) + (d + k)) with ((length (ci_pnames ci) + d) + k) by lia.
    rewrite IHt1, IHt2.
    assert (E1 : (exists x, In x pars /\ In j (fvs (d + k) x)) <-> (exists x, In x pars /\ In (j + k) (fvs d x))).
    { split; intros (x & Hx & Hi); exists x; split; auto; apply (Hp x Hx d k j); auto. }
    assert (E2 : (exists x, In x brs /\ In j (fvs (length (fst x) + (d + k)) (snd x))) <->
                 (exists x, In x brs /\ In (j + k) (fvs (length (fst x) + d) (snd x)))).
    { split; intros (x & Hx & Hi); exists x; split; auto;
        pose proof (proj2 (Hb x Hx) (length (fst x) + d) k j) as E;
        rewrite <- Nat.add_assoc in E; apply E; auto. }
    rewrite E1, E2. reflexivity.
  - apply IHt.
  - rename H into Hm. rewrite Forall_forall in Hm. rewrite !in_flat_map. split.
    + intros (x & Hx & Hi). exists x. split; [exact Hx|]. rewrite in_app_iff in Hi |- *.
      destruct (Hm x Hx) as [Hty Hbd]. destruct Hi as [Hi|Hi]; [left; apply Hty; exact Hi|right].
      replace (length mfix + (d + k)) with ((length mfix + d) + k) in Hi by lia. apply (Hbd (length mfix + d) k j). exact Hi.
    + intros (x & Hx & Hi). exists x. split; [exact Hx|]. rewrite in_app_iff in Hi |- *.
      destruct (Hm x Hx) as [Hty Hbd]. destruct Hi as [Hi|Hi]; [left; apply Hty; exact Hi|right].
      replace (length mfix + (d + k)) with ((length mfix + d) + k) by lia. apply (Hbd (length mfix + d) k j). exact Hi.
  - apply IHt.
  - apply IHt.
Qed.

Lemma fvs_under : forall t k i, In i (fvs k t) <-> In (i + k) (fvs 0 t).
Proof. intros t k i. exact (fvs_shift t 0 k i). Qed.

Lemma fvs_under1 : forall t i, In i (fvs 1 t) <-> In (S i) (fvs 0 t).
Proof. intros t i. rewrite fvs_under. rewrite Nat.add_1_r. reflexivity. Qed.

Lemma fvs_strip : forall t k, fvs k (strip t) = fvs k t.
Proof.
  induction t using il_ind'; intros k; cbn [strip fvs]; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  - rename H into Hp, H0 into Hb. rewrite Forall_forall in Hp, Hb. rewrite ?length_map. f_equal.
    + rewrite flat_map_concat_map, map_map, <- flat_map_concat_map. apply flat_map_ext_in'. intros; apply Hp; auto.
    + f_equal. f_equal. rewrite flat_map_concat_map, map_map, <- flat_map_concat_map.
      apply flat_map_ext_in'. intros [ctx b] Hx. cbn. rewrite length_map. apply (proj2 (Hb _ Hx)).
  - rename H into Hm. rewrite Forall_forall in Hm. rewrite flat_map_concat_map, map_map, <- flat_map_concat_map.
    apply flat_map_ext_in'. intros [[[na ty] ra] b] Hx. destruct (Hm _ Hx) as [H1 H2].
    cbn in *. rewrite length_map, H1, H2. reflexivity.
Qed.

Lemma fvs_lt : forall t n i, iclosed n t = true -> In i (fvs 0 t) -> i < n.
Proof.
  intros t n i Hc Hi. apply iclosed_nc_iclosed in Hc. apply fvs_iclosed in Hc.
  rewrite Forall_forall in Hc. apply Hc, Hi.
Qed.

(** A variable the code uses: its value's decoding is a subterm of the
    code's decoding. *)
Lemma isub_isubst : forall t k s j u, In j (fvs k t) -> nth_error s j = Some u ->
  isub_rt u (isubst s k (strip t)).
Proof.
  induction t using il_ind'; intros k s j u Hj Hu; cbn [fvs strip isubst] in *; rewrite ?in_app_iff in Hj.
  - destruct (Nat.ltb_spec n k); [contradiction|]. destruct Hj as [<-|[]].
    destruct (Nat.leb_spec k n); [|lia]. rewrite Hu. constructor.
  - contradiction.
  - destruct Hj as [Hj|Hj]; [eapply isub_rt_snoc; [eapply IHt1; eauto|constructor]|
                              eapply isub_rt_snoc; [eapply IHt2; eauto|constructor]].
  - destruct Hj as [Hj|Hj]; [eapply isub_rt_snoc; [eapply IHt1; eauto|constructor]|
                              eapply isub_rt_snoc; [eapply IHt2; eauto|constructor]].
  - destruct Hj as [Hj|[Hj|Hj]]; [eapply isub_rt_snoc; [eapply IHt1; eauto|constructor]|
      eapply isub_rt_snoc; [eapply IHt2; eauto|constructor]|eapply isub_rt_snoc; [eapply IHt3; eauto|constructor]].
  - destruct Hj as [Hj|Hj]; [eapply isub_rt_snoc; [eapply IHt1; eauto|constructor]|
                              eapply isub_rt_snoc; [eapply IHt2; eauto|constructor]].
  - contradiction.
  - rename H into Hp, H0 into Hb. rewrite Forall_forall in Hp, Hb. rewrite !in_flat_map in Hj.
    destruct Hj as [(x & Hx & Hj)|[Hj|[Hj|(x & Hx & Hj)]]].
    + eapply isub_rt_snoc; [eapply Hp; eauto|]. rewrite map_map.
      destruct (in_split x pars Hx) as (p1 & p2 & ->). rewrite map_app. cbn [map]. constructor.
    + eapply isub_rt_snoc; [eapply IHt1; eauto|]. constructor.
    + eapply isub_rt_snoc; [eapply IHt2; eauto|]. constructor.
    + destruct x as [ctx b]. cbn in Hj. eapply isub_rt_snoc; [eapply (proj2 (Hb _ Hx)); eauto|].
      destruct (in_split _ brs Hx) as (b1 & b2 & ->). rewrite !map_app. cbn [map fst snd].
      rewrite length_map. apply is_case_br.
  - eapply isub_rt_snoc; [eapply IHt; eauto|]. constructor.
  - rename H into Hm. rewrite Forall_forall in Hm. rewrite in_flat_map in Hj. destruct Hj as (x & Hx & Hj).
    destruct (Hm x Hx) as [Hty Hbd]. destruct x as [[[na ty] ra] b]. cbn in Hj, Hty, Hbd.
    rewrite map_map. rewrite length_map. destruct (in_split _ mfix Hx) as (m1 & m2 & E).
    rewrite E, map_app. cbn [map]. rewrite in_app_iff in Hj. destruct Hj as [Hj|Hj].
    + eapply isub_rt_snoc; [eapply Hty; eauto|]. rewrite <- E. constructor.
    + eapply isub_rt_snoc; [eapply Hbd; eauto|]. rewrite <- E. constructor.
  - eapply IHt; eauto.
  - eapply IHt; eauto.
Qed.

Lemma isub_dsubst : forall t k es j u, In j (fvs k t) -> nth_error es j = Some u -> isub_rt u (dsubst es k t).
Proof. intros. unfold dsubst. eapply isub_isubst; eauto. Qed.

(** ** 3. Atoms of code *)

Definition acode (k : nat) (t : il) : Prop := Forall (fun g => gidx_to_nat g < k) (atoms_of t).

Lemma acode_mono : forall k k' t, k <= k' -> acode k t -> acode k' t.
Proof. intros k k' t Hk H. unfold acode in *. rewrite Forall_forall in *. intros g Hg. specialize (H g Hg). lia. Qed.

Lemma acode_app : forall k l1 l2, Forall (fun g => gidx_to_nat g < k) (l1 ++ l2) <->
  Forall (fun g => gidx_to_nat g < k) l1 /\ Forall (fun g => gidx_to_nat g < k) l2.
Proof. intros. apply Forall_app. Qed.

Lemma acode_strip : forall k t, acode k (strip t) <-> acode k t.
Proof. intros. unfold acode. rewrite atoms_of_strip. reflexivity. Qed.

Lemma Forall_flat_map_in {A B} (P : B -> Prop) (f : A -> list B) l x :
  Forall P (flat_map f l) -> In x l -> Forall P (f x).
Proof.
  intros H Hx. rewrite Forall_forall in *. intros y Hy. apply H. apply in_flat_map. eauto.
Qed.

(** ** 4. Lists *)

Lemma inth_nth_error : forall {A} i (l : list A), inth i l = nth_error l i.
Proof. intros A i; induction i; intros [|x l]; cbn; auto. Qed.

Lemma envh_nil_list {P : tvalue -> Prop} : forall rho, (forall i v, In i [] -> nth_error rho i = Some v -> P v).
Proof. intros rho i v []. Qed.

(** ** 4b. The kernel steps and the halting order of the machine with kernel steps (ARCH-A)

    [kcred rd glob F O]: [cred_nb] (the non-block fragment of [cred])
    extended by an ORACLE head relation [O] (the kernel steps T1/T2 take,
    [lazy/gates/ARCH-PLAN.md] §1: case inversion and the quotient step,
    whose instance the lazy chain gives), closed under every congruence of
    [cred_nb] (W3-HALT H1: no fixpoint block congruence).  [kired] is its
    reflexive–transitive closure: the reduction [ILLazySound]'s abstract
    [R] is instantiated with in [ILLazyTerm] (a preorder, a congruence,
    containing [cred_nb F] steps; [kired_*]).  The order of the halting
    proof is [ILLazyOrd]'s over [kcred]: [kostep] is "a [kcred]-reduct or
    an immediate subterm" (O ⊆ ostep: ARCH-PLAN §4, ARCH-A), [kolt] its
    transitive closure.  Its accessibility is the halting hypothesis: at an
    oracle inside [cred_nb] it follows from [ILLazyOrd.olt_nb]'s
    ([acc_kolt_nb]), at an oracle inside [cred] from root strong
    normalisation for [cred] ([acc_kolt_cred]) (packet M: formerly [ILKOrd]). *)

Section KCred.
Variables (rd : readings) (glob : gidx -> il) (F : flags) (O : il -> il -> Prop).

Inductive kcred : il -> il -> Prop :=
| kc_cred t u : cred_nb rd glob F t u -> kcred t u
| kc_oracle t u : O t u -> kcred t u
| kc_prod_l na A A' B : kcred A A' -> kcred (Iprod na A B) (Iprod na A' B)
| kc_prod_r na A B B' : kcred B B' -> kcred (Iprod na A B) (Iprod na A B')
| kc_lam_l na A A' b : kcred A A' -> kcred (Ilam na A b) (Ilam na A' b)
| kc_lam_r na A b b' : kcred b b' -> kcred (Ilam na A b) (Ilam na A b')
| kc_let_d na d d' A b : kcred d d' -> kcred (Ilet na d A b) (Ilet na d' A b)
| kc_let_ty na d A A' b : kcred A A' -> kcred (Ilet na d A b) (Ilet na d A' b)
| kc_let_b na d A b b' : kcred b b' -> kcred (Ilet na d A b) (Ilet na d A b')
| kc_app_l f f' a : kcred f f' -> kcred (Iapp f a) (Iapp f' a)
| kc_app_r f a a' : kcred a a' -> kcred (Iapp f a) (Iapp f a')
| kc_case_par ci p1 x x' p2 pr c brs : kcred x x' ->
    kcred (Icase ci (p1 ++ x :: p2) pr c brs) (Icase ci (p1 ++ x' :: p2) pr c brs)
| kc_case_ret ci pars pr pr' c brs : kcred pr pr' ->
    kcred (Icase ci pars pr c brs) (Icase ci pars pr' c brs)
| kc_case_scr ci pars pr c c' brs : kcred c c' ->
    kcred (Icase ci pars pr c brs) (Icase ci pars pr c' brs)
| kc_case_br ci pars pr c b1 ctx b b' b2 : kcred b b' ->
    kcred (Icase ci pars pr c (b1 ++ (ctx, b) :: b2)) (Icase ci pars pr c (b1 ++ (ctx, b') :: b2))
| kc_proj p c c' : kcred c c' -> kcred (Iproj p c) (Iproj p c').

Definition kired : il -> il -> Prop := clos_refl_trans il kcred.

Local Abbreviation CR := kcred.
Local Abbreviation R := kired.

Lemma kired_refl : forall t, R t t.
Proof. intros. apply rt_refl. Qed.
Lemma kired_step : forall t u, CR t u -> R t u.
Proof. intros. apply rt_step. assumption. Qed.
Lemma kired_trans : forall t u v, R t u -> R u v -> R t v.
Proof. intros. eapply rt_trans; eauto. Qed.

Lemma kired_cong (C : il -> il) : (forall t u, CR t u -> CR (C t) (C u)) -> forall t u, R t u -> R (C t) (C u).
Proof.
  intros HC t u H. induction H as [t u H|t|t u v _ IH1 _ IH2].
  - apply rt_step. apply HC. exact H.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Lemma kired_cred_nb : forall t u, ired_nb rd glob F t u -> R t u.
Proof.
  intros t u H. induction H as [t u H|t|t u v _ IH1 _ IH2].
  - apply rt_step. apply kc_cred. exact H.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

(** At an oracle containing [cred], [kired] contains [ired]. *)
Lemma kired_cred : (forall t u, cred rd glob F t u -> O t u) -> forall t u, ired rd glob F t u -> R t u.
Proof.
  intros HO t u H. induction H as [t u H|t|t u v _ IH1 _ IH2].
  - apply rt_step. apply kc_oracle, HO. exact H.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Lemma kired_app_r : forall f a a', R a a' -> R (Iapp f a) (Iapp f a').
Proof. intros f. apply (kired_cong (Iapp f)). intros; apply kc_app_r; auto. Qed.
Lemma kired_prod_l : forall na A A' B, R A A' -> R (Iprod na A B) (Iprod na A' B).
Proof. intros na A A' B. apply (kired_cong (fun x => Iprod na x B)). intros; apply kc_prod_l; auto. Qed.
Lemma kired_let_d : forall na d d' A b, R d d' -> R (Ilet na d A b) (Ilet na d' A b).
Proof. intros na d d' A b. apply (kired_cong (fun x => Ilet na x A b)). intros; apply kc_let_d; auto. Qed.
Lemma kired_case_scr : forall ci pars pr c c' brs, R c c' -> R (Icase ci pars pr c brs) (Icase ci pars pr c' brs).
Proof. intros ci pars pr c c' brs. apply (kired_cong (fun x => Icase ci pars pr x brs)). intros; apply kc_case_scr; auto. Qed.
Lemma kired_proj : forall p c c', R c c' -> R (Iproj p c) (Iproj p c').
Proof. intros p. apply (kired_cong (Iproj p)). intros; apply kc_proj; auto. Qed.

Lemma kcred_mkIApps_head : forall f f' args, CR f f' -> CR (mkIApps f args) (mkIApps f' args).
Proof.
  intros f f' args; revert f f'; induction args as [|a args IH]; intros f f' H; cbn; [exact H|].
  apply IH. apply kc_app_l. exact H.
Qed.

Lemma kired_mkIApps_head : forall f f' args, R f f' -> R (mkIApps f args) (mkIApps f' args).
Proof. intros f f' args. apply (kired_cong (fun x => mkIApps x args)). intros; apply kcred_mkIApps_head; auto. Qed.

(** ** The order *)

Definition kostep (u v : il) : Prop := CR v u \/ isubp u v.

Definition kolt : il -> il -> Prop := clos_trans il kostep.

(** [kcred] inside [cred_nb] resp. [cred], by the oracle. *)
Lemma kcred_nb_of : (forall t u, O t u -> cred_nb rd glob F t u) -> forall t u, CR t u -> cred_nb rd glob F t u.
Proof.
  intros HO t u H. induction H; first [exact H | apply HO; exact H | constructor; assumption].
Qed.

Lemma kcred_cred_of : (forall t u, O t u -> cred rd glob F t u) -> forall t u, CR t u -> cred rd glob F t u.
Proof.
  intros HO t u H. induction H; first [apply cred_nb_cred; exact H | apply HO; exact H | constructor; assumption].
Qed.

Lemma kolt_olt_nb : (forall t u, O t u -> cred_nb rd glob F t u) -> forall u t, kolt u t -> olt_nb rd glob F u t.
Proof.
  intros HO u t H. induction H as [u t [Hr|Hs]|u w t _ IH1 _ IH2].
  - apply olt_nb_red. exact (kcred_nb_of HO t u Hr).
  - apply olt_nb_sub. exact Hs.
  - eapply olt_nb_trans; eassumption.
Qed.

Lemma kolt_olt : (forall t u, O t u -> cred rd glob F t u) -> forall u t, kolt u t -> olt rd glob F u t.
Proof.
  intros HO u t H. induction H as [u t [Hr|Hs]|u w t _ IH1 _ IH2].
  - apply olt_red. exact (kcred_cred_of HO t u Hr).
  - apply olt_sub. exact Hs.
  - eapply olt_trans; eassumption.
Qed.

Lemma acc_incl : forall (r1 r2 : il -> il -> Prop), (forall u t, r2 u t -> r1 u t) -> forall T, Acc r1 T -> Acc r2 T.
Proof.
  intros r1 r2 H T HT. induction HT as [T _ IH]. constructor. intros u Hu. apply IH, H, Hu.
Qed.

(** The halting hypothesis: hereditary non-block accessibility
    ([ILLazyOrd.olt_nb]), or the old root accessibility for [cred]. *)
Corollary acc_kolt_nb : (forall t u, O t u -> cred_nb rd glob F t u) -> forall T, Acc (olt_nb rd glob F) T -> Acc kolt T.
Proof. intros HO. apply acc_incl. exact (kolt_olt_nb HO). Qed.

Corollary acc_kolt_cred : (forall t u, O t u -> cred rd glob F t u) ->
  forall T, Acc (fun u v => cred rd glob F v u) T -> Acc kolt T.
Proof. intros HO T HT. apply (acc_incl (olt rd glob F)); [exact (kolt_olt HO)|]. exact (sn_olt rd glob F T HT). Qed.

Lemma kolt_red : forall t u, CR t u -> kolt u t.
Proof. intros t u H. apply t_step. left. exact H. Qed.

Lemma kolt_sub : forall u t, isubp u t -> kolt u t.
Proof. intros u t H. apply t_step. right. exact H. Qed.

Lemma kolt_trans : forall a b c, kolt a b -> kolt b c -> kolt a c.
Proof. intros a b c H1 H2. eapply t_trans; eassumption. Qed.

Lemma kired_olt : forall t u, R t u -> t = u \/ kolt u t.
Proof.
  intros t u H. apply clos_rt_rt1n in H. induction H as [t|t t1 u H1 _ [<-|IH]].
  - left. reflexivity.
  - right. apply kolt_red. exact H1.
  - right. eapply kolt_trans; [exact IH|]. apply kolt_red. exact H1.
Qed.

Definition kole (u T : il) : Prop := u = T \/ kolt u T.

Lemma kole_refl : forall u, kole u u.
Proof. left. reflexivity. Qed.

Lemma kole_trans : forall a b c, kole a b -> kole b c -> kole a c.
Proof.
  intros a b c [<-|H1] [<-|H2]; unfold kole; auto. right. eapply kolt_trans; eassumption.
Qed.

Lemma kolt_ole : forall a b c, kolt a b -> kole b c -> kolt a c.
Proof. intros a b c H1 [<-|H2]; [exact H1|eapply kolt_trans; eassumption]. Qed.

Lemma kole_olt : forall a b c, kole a b -> kolt b c -> kolt a c.
Proof. intros a b c [<-|H1] H2; [exact H2|eapply kolt_trans; eassumption]. Qed.

Lemma kired_ole : forall t u, R t u -> kole u t.
Proof. intros t u H. destruct (kired_olt t u H) as [->|H']; [left; reflexivity|right; exact H']. Qed.

Lemma kisub_ole : forall a b, isub_rt a b -> kole a b.
Proof.
  intros a b H. induction H as [a|a c b H1 _ IH]; [left; reflexivity|].
  right. eapply kolt_ole; [apply kolt_sub; exact H1|exact IH].
Qed.

Lemma kisubp_isub_olt : forall a b c, isubp a b -> isub_rt b c -> kolt a c.
Proof. intros a b c H1 H2. eapply kolt_ole; [apply kolt_sub; exact H1|apply kisub_ole; exact H2]. Qed.

Lemma kolt_mkIApps_head : forall f args, args <> [] -> kolt f (mkIApps f args).
Proof.
  intros f [|a args] H; [contradiction|]. cbn. eapply kisubp_isub_olt; [|apply isub_mkIApps_head]. constructor.
Qed.

Lemma kolt_mkIApps_arg : forall f args a, In a args -> kolt a (mkIApps f args).
Proof.
  intros f args; revert f; induction args as [|b args IH]; intros f a Ha; cbn in *; [contradiction|].
  destruct Ha as [<-|Ha]; [|apply IH; exact Ha].
  eapply kisubp_isub_olt; [|apply isub_mkIApps_head]. constructor.
Qed.

Lemma kolt_ired_cred : forall t u v, R t u -> CR u v -> kolt v t.
Proof. intros t u v H1 H2. eapply kolt_ole; [apply kolt_red; exact H2|apply kired_ole; exact H1]. Qed.

End KCred.

(** ** 5. The linker's table: prefixes *)

Section Link.
Variables (F : flags) (mr : mreadings) (gr : grules) (hk : hooks) (gcode : gidx -> il).

Lemma tlink_S : forall k M, tlink F mr gr hk gcode (S k) M =
  gset (tlink F mr gr hk gcode k M) (gidx_of_nat k) (tlink_slot F mr gr hk gcode M (tlink F mr gr hk gcode k M) (gidx_of_nat k)).
Proof. intros k M. unfold tlink. rewrite !gidx_seq_spec, seq_S, map_app, fold_left_app. reflexivity. Qed.

(** WP-V7 step 7: slot [g] is built over the prefix of the [gidx_to_nat g]
    slots below it. *)
Lemma gget_tlink : forall k M g, gget (tlink F mr gr hk gcode k M) g =
  if Nat.ltb (gidx_to_nat g) k then Some (tlink_slot F mr gr hk gcode M (tlink F mr gr hk gcode (gidx_to_nat g) M) g) else None.
Proof.
  induction k as [|k IH]; intros M g.
  - cbn. apply gget_leaf.
  - rewrite tlink_S, gget_gset, gidx_to_of. destruct (Nat.eqb_spec k (gidx_to_nat g)) as [E|Hne].
    + rewrite (proj2 (Nat.ltb_lt (gidx_to_nat g) (S k))) by lia. rewrite E, gidx_of_to. reflexivity.
    + rewrite IH. destruct (Nat.ltb_spec (gidx_to_nat g) k), (Nat.ltb_spec (gidx_to_nat g) (S k)); auto; lia.
Qed.

Lemma gget_tlink_lt : forall k M g, gidx_to_nat g < k ->
  gget (tlink F mr gr hk gcode k M) g = Some (tlink_slot F mr gr hk gcode M (tlink F mr gr hk gcode (gidx_to_nat g) M) g).
Proof. intros k M g H. rewrite gget_tlink. apply Nat.ltb_lt in H. rewrite H. reflexivity. Qed.

Lemma gget_tlink_some : forall k M g v, gget (tlink F mr gr hk gcode k M) g = Some v -> gidx_to_nat g < k.
Proof. intros k M g v H. rewrite gget_tlink in H. destruct (Nat.ltb_spec (gidx_to_nat g) k); [lia|discriminate]. Qed.

(** Prefix tables agree below the prefix. *)
Lemma gget_tlink_prefix : forall k k' M g, gidx_to_nat g < k -> k <= k' ->
  gget (tlink F mr gr hk gcode k M) g = gget (tlink F mr gr hk gcode k' M) g.
Proof. intros k k' M g H1 H2. rewrite !gget_tlink_lt by lia. reflexivity. Qed.

End Link.

(** ** 6. One-step unfoldings of the evaluator *)

Section Unfold.
Variables (F : flags) (mr : mreadings) (gr : grules) (hk : hooks).
Variables (n : nat) (G : gtab).

Lemma uapply_S : forall v a args, apply F mr gr hk (S n) G v (a :: args) =
  match v with
  | Tthunk _ th => apply F mr gr hk n G (Thunk.force th) (a :: args)
  | Tclos t rho => grab F mr gr hk n G v t rho (a :: args) false
  | Tfix mfix rho i => enter_fix F mr gr hk n G v mfix rho i (a :: args) false
  | Tpap f pargs skip =>
      match f with
      | Tclos t rho => if skip then eval F mr gr hk n G (tnest_body t) rho (pargs ++ a :: args)
                       else grab F mr gr hk n G f t rho (pargs ++ a :: args) false
      | Tfix mfix rho i => enter_fix F mr gr hk n G f mfix rho i (pargs ++ a :: args) skip
      | _ => Tbot
      end
  | Tblock r np bt prho fs => Taccu (TActor r) (mkthunks F mr gr hk n G (tblock_pars np bt) prho ++ fs ++ a :: args)
  | Tprod _ _ _ => Taccu (TAapp v) (a :: args)
  | Taccu a0 old =>
      match quot_pos gr a0 with
      | Some p =>
          match nth_error (old ++ a :: args) p, nth_error (old ++ a :: args) 3 with
          | Some node, Some fn =>
              match hk_whnf hk n G node with
              | Some w =>
                  match quot_mk_arg gr w with
                  | Some m3 => apply F mr gr hk n G fn (m3 :: skipn (S p) (old ++ a :: args))
                  | None => Taccu a0 (old ++ a :: args)
                  end
              | None => Tbot
              end
          | _, _ => Taccu a0 (old ++ a :: args)
          end
      | None => Taccu a0 (old ++ a :: args)
      end
  | Tbot => Tbot
  end.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ugrab_S : forall fn t rho all skip, grab F mr gr hk (S n) G fn t rho all skip =
  match t with
  | Ilam _ _ _ => if f_beta F then bind_nest F mr gr hk n G fn t rho all all skip else Taccu (TAclos fn) all
  | _ => eval F mr gr hk n G t rho all
  end.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ubind_nest_S : forall fn t env rest all skip, bind_nest F mr gr hk (S n) G fn t env rest all skip =
  match t with
  | Ilam _ _ b =>
      match rest with
      | a :: rest' => bind_nest F mr gr hk n G fn b (a :: env) rest' all skip
      | nil => Tpap fn all skip
      end
  | _ => eval F mr gr hk n G t env rest
  end.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma uenter_fix_S : forall fn mfix rho i all skip, enter_fix F mr gr hk (S n) G fn mfix rho i all skip =
  match nth_error mfix i with
  | None => Tbot
  | Some d =>
      if skip then grab F mr gr hk n G fn (fd_body d) (tfix_env_from mfix rho (length mfix)) all true
      else
        if f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length all) then
          match nth_error all (fd_rarg d) with
          | Some (Tthunk _ th) =>
              if is_bot (Thunk.force th) then Tbot
              else grabrec F mr gr hk n G fn d (tfix_env_from mfix rho (length mfix)) (treplace (fd_rarg d) (Thunk.force th) all)
          | Some _ => grabrec F mr gr hk n G fn d (tfix_env_from mfix rho (length mfix)) all
          | None => Tbot
          end
        else grabrec F mr gr hk n G fn d (tfix_env_from mfix rho (length mfix)) all
  end.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ugrabrec_S : forall fn d rho all, grabrec F mr gr hk (S n) G fn d rho all =
  if f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length all) &&
     match nth_error all (fd_rarg d) with Some a => tis_ctor a | None => false end then
    if f_beta F || Nat.eqb (tnest_arity (fd_body d)) 0 then grab F mr gr hk n G fn (fd_body d) rho all true
    else Taccu (TAclos (Tclos (fd_body d) rho)) all
  else if Nat.leb (length all) (fd_rarg d) then Tpap fn all false
  else
    match nth_error all (fd_rarg d) with
    | Some recarg => Taccu (TAfix recarg (Tpap fn (firstn (fd_rarg d) all) true)) (skipn (S (fd_rarg d)) all)
    | None => Tbot
    end.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Definition case_fields (npar : nat) (sc : tvalue) : list tvalue :=
  match sc with
  | Tblock _ np bt prho fs =>
      if Nat.leb np npar then skipn (npar - np) fs
      else mkthunks F mr gr hk n G (skipn npar (tblock_pars np bt)) prho ++ fs
  | Taccu _ cargs => skipn npar cargs
  | _ => nil
  end.

Lemma ueval_case_S : forall ci pars pr c brs env args,
  eval F mr gr hk (S n) G (Icase ci pars pr c brs) env args =
  if is_bot (force_val (eval F mr gr hk n G c env [])) then Tbot else
  match iota_br F mr ci brs (force_val (eval F mr gr hk n G c env [])) with
  | Some (ctx, b) =>
      if has_let ctx then
        eval F mr gr hk n G b (bind_ctx F mr gr hk n G (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk n G pars env) ctx
                           (List.rev (case_fields (ci_npar_i ci) (force_val (eval F mr gr hk n G c env [])))) ++ env) args
      else eval F mr gr hk n G b (List.rev_append (case_fields (ci_npar_i ci) (force_val (eval F mr gr hk n G c env []))) env) args
  | None =>
      match sing_fires F gr ci brs with
      | Some (nidx, b) =>
          match nidx with
          | O => eval F mr gr hk n G b env args
          | S _ =>
              match hk_guard hk n G ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env with
              | Some true => eval F mr gr hk n G b env args
              | Some false => apply F mr gr hk n G (Taccu (TAswitch ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env) nil) args
              | None => Tbot
              end
          end
      | None => apply F mr gr hk n G (Taccu (TAswitch ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env) nil) args
      end
  end.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ueval_proj_S : forall p c env args,
  eval F mr gr hk (S n) G (Iproj p c) env args =
  if is_bot (force_val (eval F mr gr hk n G c env [])) then Tbot else
  if proj_fires F mr p (force_val (eval F mr gr hk n G c env [])) then
    match force_val (eval F mr gr hk n G c env []) with
    | Tblock _ np bt prho fs =>
        if Nat.ltb (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) np then
          match nth_error (tblock_pars np bt) (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with
          | Some q => apply F mr gr hk n G (mkthunk F mr gr hk n G q prho) args
          | None => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
          end
        else
          match nth_error fs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p - np) with
          | Some a => apply F mr gr hk n G a args
          | None => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
          end
    | Taccu _ cargs =>
        match nth_error cargs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with
        | Some a => apply F mr gr hk n G a args
        | None => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
        end
    | _ => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
    end
  else apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ueval_app_S : forall f a env args,
  eval F mr gr hk (S n) G (Iapp f a) env args =
  match ctor_head f with
  | Some r =>
      if Nat.eqb (spine_len (Iapp f a)) (mr_npars mr r + mr_arity mr r) then
        match evfields F mr gr hk n G (Iapp f a) (mr_arity mr r) env nil with
        | Some fs => apply F mr gr hk n G (Tblock r (mr_npars mr r) (Iapp f a)
                                       (tblock_env (Iapp f a) (mr_arity mr r) env) fs) args
        | None => Tbot
        end
      else
        match evargs F mr gr hk n G (snd (spine (Iapp f a))) env with
        | Some vs => eval F mr gr hk n G (Ictor r) env (vs ++ args)
        | None => Tbot
        end
  | None =>
      if is_bot (eval F mr gr hk n G a env nil) then Tbot else eval F mr gr hk n G f env (eval F mr gr hk n G a env nil :: args)
  end.
Proof.
  intros f a env args. rewrite eval_app_S. reflexivity.
Qed.

Lemma ueval_ctor_S : forall r env args, eval F mr gr hk (S n) G (Ictor r) env args =
  if Nat.eqb (mr_npars mr r + mr_arity mr r) 0 then apply F mr gr hk n G (Tblock r 0 (Ictor r) nil nil) args
  else apply F mr gr hk n G (Taccu (TActor r) nil) args.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

End Unfold.

Section Unfold2.
Variables (F : flags) (mr : mreadings) (gr : grules) (hk : hooks) (G : gtab).

Lemma umkthunk_S : forall n p e, mkthunk F mr gr hk (S n) G p e =
  Tthunk (None, p, e) (Thunk.delay (fun _ => force_val (eval F mr gr hk n G p e []))).
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma umkthunk_0' : forall p e, mkthunk F mr gr hk 0 G p e = botthunk p e.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma umkthunks_0 : forall ps e, mkthunks F mr gr hk 0 G ps e = botthunks ps e.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma umkthunks_S_nil : forall n e, mkthunks F mr gr hk (S n) G [] e = [].
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma umkthunks_S_cons : forall n p ps e, mkthunks F mr gr hk (S n) G (p :: ps) e = mkthunk F mr gr hk n G p e :: mkthunks F mr gr hk n G ps e.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ubind_ctx_0 : forall mask parv cx rf, bind_ctx F mr gr hk 0 G mask parv cx rf = bind_ctx_bot parv cx rf.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ubind_ctx_S_nil : forall n mask parv rf, bind_ctx F mr gr hk (S n) G mask parv [] rf = [].
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ubind_ctx_S_let : forall n mask parv na bd cx rf, bind_ctx F mr gr hk (S n) G mask parv ((na, Some bd) :: cx) rf =
  (if hd false mask then mkthunk F mr gr hk n G bd (bind_ctx F mr gr hk n G (tl mask) parv cx rf ++ List.rev parv)
   else botthunk bd (bind_ctx F mr gr hk n G (tl mask) parv cx rf ++ List.rev parv)) :: bind_ctx F mr gr hk n G (tl mask) parv cx rf.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ubind_ctx_S_ass : forall n mask parv na cx a rf, bind_ctx F mr gr hk (S n) G mask parv ((na, None) :: cx) (a :: rf) =
  a :: bind_ctx F mr gr hk n G (tl mask) parv cx rf.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ubind_ctx_S_ass_nil : forall n mask parv na cx, bind_ctx F mr gr hk (S n) G mask parv ((na, None) :: cx) [] = [].
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma uevfields_0 : forall n t env acc, evfields F mr gr hk n G t 0 env acc = Some acc.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma uevfields_S : forall n t k env acc, evfields F mr gr hk (S n) G t (S k) env acc =
  match t with
  | Iapp f a => if is_bot (eval F mr gr hk n G a env []) then None else evfields F mr gr hk n G f k env (eval F mr gr hk n G a env [] :: acc)
  | _ => None
  end.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma uapply_nil : forall n v, apply F mr gr hk n G v [] = v.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ueval_rel_S : forall n i env args, eval F mr gr hk (S n) G (Irel i) env args =
  match inth i env with Some v => apply F mr gr hk n G v args | None => Tbot end.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ueval_atom_S : forall n g env args, eval F mr gr hk (S n) G (Iatom g) env args =
  match gget G g with Some v => apply F mr gr hk n G v args | None => if f_delta F g then Tbot else apply F mr gr hk n G (Taccu (TAid g) nil) args end.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ueval_prod_S : forall n na A B env args, eval F mr gr hk (S n) G (Iprod na A B) env args =
  if is_bot (eval F mr gr hk n G A env nil) then Tbot
  else apply F mr gr hk n G (Tprod na (eval F mr gr hk n G A env nil) (Tclos (Ilam na A B) env)) args.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ueval_lam_S : forall n na A b env args, eval F mr gr hk (S n) G (Ilam na A b) env args =
  apply F mr gr hk n G (Tclos (Ilam na A b) env) args.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ueval_let_S : forall n na d A b env args, eval F mr gr hk (S n) G (Ilet na d A b) env args =
  if f_zeta F then
    if is_bot (eval F mr gr hk n G d env nil) then Tbot else eval F mr gr hk n G b (eval F mr gr hk n G d env nil :: env) args
  else apply F mr gr hk n G (Taccu (TAlet na d A b env) nil) args.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ueval_fix_S : forall n mfix i env args, eval F mr gr hk (S n) G (Ifix mfix i) env args =
  apply F mr gr hk n G (Tfix mfix env i) args.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ueval_thunk_S : forall n p env args, eval F mr gr hk (S n) G (Ithunk p) env args =
  apply F mr gr hk n G (mkthunk F mr gr hk n G p env) args.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

Lemma ueval_force_S : forall n p env args, eval F mr gr hk (S n) G (Iforce p) env args =
  apply F mr gr hk n G (force_val (eval F mr gr hk n G p env nil)) args.
Proof. intros; autorewrite with machineS machine0; reflexivity. Qed.

End Unfold2.

(** ** 7. Calculus steps on decodings *)

Lemma iassum_dctx' : forall ctx, iassum (dctx ctx) = iassum ctx.
Proof. induction ctx as [|[na [b|]] ctx IH]; cbn; auto. Qed.

Lemma length_ictx_subst : forall ps ctx rf, length rf = nassum_o ctx -> length (ictx_subst ps ctx rf) = length ctx.
Proof.
  intros ps ctx; induction ctx as [|[b|] ctx IH]; intros rf Hl; cbn in *; auto.
  destruct rf; cbn in *; [discriminate|]. rewrite IH; auto.
Qed.

Lemma ictx_subst_none : forall ps ctx rf, (forall d, In d ctx -> d = None) -> length rf = length ctx ->
  ictx_subst ps ctx rf = rf.
Proof.
  intros ps ctx; induction ctx as [|[b|] ctx IH]; intros rf H Hl; cbn in *.
  - destruct rf; [reflexivity|discriminate].
  - specialize (H (Some b) (or_introl eq_refl)). discriminate.
  - destruct rf as [|a rf]; [discriminate|]. f_equal. apply IH; [intros; apply H; auto|]. cbn in Hl. lia.
Qed.

Lemma skipn_app' {A} : forall n (l1 l2 : list A), skipn n (l1 ++ l2) = skipn n l1 ++ skipn (n - length l1) l2.
Proof.
  induction n as [|n IH]; intros l1 l2; cbn; [reflexivity|]. destruct l1 as [|x l1]; cbn; [reflexivity|]. apply IH.
Qed.

Lemma mkIApps_ctor_inj' : forall r r' a a', mkIApps (Ictor r) a = mkIApps (Ictor r') a' -> r = r' /\ a = a'.
Proof. exact ILStepCalc.mkIApps_ctor_inj. Qed.

Lemma map_skipn' {A B} (f : A -> B) : forall n l, map f (skipn n l) = skipn n (map f l).
Proof. induction n as [|n IH]; intros [|x l]; cbn; auto. Qed.

Section Steps.
(** The steps are the machine's (at [F]); the values' invariant is at the
    thunks' flags [Ft] (§2.9, G-mix; no lemma reads them). *)
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).
Variables (gr : grules) (hk : hooks) (KR : il -> il -> Prop).
Local Abbreviation CR := (cred_nb (mr_rd mr) glob F).
Local Abbreviation R := (ired (mr_rd mr) glob F).
Local Abbreviation twf := (ktwf F dA Ft mr KR).

Lemma beta_step : forall es na A b ta trest, f_beta F = true -> forallb (iclosed 0) es = true ->
  iclosed 0 ta = true -> iclosed (length es) (Ilam na A b) = true ->
  CR (mkIApps (dsubst es 0 (Ilam na A b)) (ta :: trest)) (mkIApps (dsubst (ta :: es) 0 b) trest).
Proof.
  intros es na A b ta trest Hb Hes Hta Hc. cbn [mkIApps]. apply cred_nb_mkIApps_head.
  rewrite ILStepCalc.dsubst_lam. rewrite <- dsubst_cons by exact Hes. apply crn_head.
  - apply ih_beta. exact Hb.
  - cbn [iclosed]. rewrite Hta, Bool.andb_true_r.
    apply (dsubst_closed es 0 (Ilam na A b)); [exact Hes|]. rewrite Nat.add_0_r. exact Hc.
Qed.

Lemma zeta_step : forall es na d A b u, f_zeta F = true -> forallb (iclosed 0) es = true ->
  iclosed 0 u = true -> iclosed (length es) (Ilet na d A b) = true ->
  CR (Ilet na u (dsubst es 0 A) (dsubst es 1 b)) (dsubst (u :: es) 0 b).
Proof.
  intros es na d A b u Hz Hes Hu Hc. rewrite <- dsubst_cons by exact Hes. apply crn_head.
  - apply ih_zeta. exact Hz.
  - pose proof (dsubst_closed es 0 (Ilet na d A b) Hes ltac:(rewrite Nat.add_0_r; exact Hc)) as H.
    unfold dsubst in H |- *. cbn [strip isubst iclosed] in H |- *. rewrite Hu.
    apply andb_prop in H as [H1 H2]. apply andb_prop in H1 as [_ H1]. rewrite H1, H2. reflexivity.
Qed.

Lemma delta_step : forall g, f_delta F g = true -> CR (Iatom g) (glob g).
Proof. intros g H. apply crn_head; [apply ih_delta; exact H|reflexivity]. Qed.

Lemma tis_ctor_dec' : forall v t, tis_ctor v = true -> tdec v t -> iis_ctor_app t = true.
Proof.
  intros v t Hc Hd. destruct v as [| | | |r np bt prho fs| |a args|]; try discriminate.
  - inversion Hd; subst. apply ILStepCalc.iis_ctor_app_mkIApps.
  - destruct a; try discriminate. inversion Hd as [| | | | | | |? ? ta ts Ha Hts]; subst.
    inversion Ha; subst. apply ILStepCalc.iis_ctor_app_mkIApps.
Qed.

Lemma ctor_dec : forall v u, twf v -> tis_ctor v = true -> tdec v u ->
  exists args, u = mkIApps (Ictor (tctor_r v)) args /\ length args = tctor_n v.
Proof.
  intros v u Hw Hc Hd. destruct v as [| | | |r np bt prho fs| |a args|]; try discriminate.
  - inversion Hd; subst. inversion Hw; subst. cbn. eexists; split; [reflexivity|].
    rewrite length_app, length_map. match goal with H : tdecs fs _ |- _ => rewrite <- (tdecs_length _ _ H) end.
    match goal with H : length (tblock_pars _ _) = _ |- _ => rewrite H end. reflexivity.
  - destruct a; try discriminate. inversion Hd as [| | | | | | |? ? ta ts Ha Hts]; subst.
    inversion Ha; subst. cbn. eexists; split; [reflexivity|]. symmetry. apply (tdecs_length _ _ Hts).
Qed.

(** ι on the decoding of a forced scrutinee: the fields the branch binds
    decode to the constructor's arguments after the parameters. *)
Lemma iota_step : forall n G ci pars pr brs sc usc env es ctx b,
  twf sc -> tdec sc usc -> iota_br F mr ci brs sc = Some (ctx, b) ->
  tdecs env es -> switch_closed (length env) ci pars pr brs = true ->
  exists fl, tdecs (case_fields F mr gr hk n G (ci_npar_i ci) sc) fl /\ length fl = iassum ctx /\
    CR (switch_term es ci pars pr usc brs)
       (isubst (ictx_subst (map (dsubst es 0) pars) (map (option_map strip) (map snd ctx)) (List.rev fl)) 0
               (dsubst es (length ctx) b)).
Proof.
  intros n G ci pars pr brs sc usc env es ctx b Hw Hd Hi He Hc.
  rewrite iota_br_eq in Hi. unfold ILLazyMachine.trd in Hi.
  destruct (f_iota F && tis_ctor sc && gidx_eqb (cr_ind (mr_rd mr) (tctor_r sc)) (ci_ind_i ci)) eqn:E1; [|discriminate].
  apply andb_prop in E1 as [E1 E3]. apply andb_prop in E1 as [Eio Ec]. apply gidx_eqb_eq in E3.
  destruct (nth_error brs (cr_c (mr_rd mr) (tctor_r sc))) as [[ctx0 b0]|] eqn:Eb; [|discriminate].
  destruct (Nat.eqb_spec (tctor_n sc) (ci_npar_i ci + iassum (fst (ctx0, b0)))) as [En|]; [|discriminate].
  injection Hi as -> ->. cbn [fst] in En.
  destruct (ctor_dec sc usc Hw Ec Hd) as (args & Eu & Hl).
  assert (Hfl : tdecs (case_fields F mr gr hk n G (ci_npar_i ci) sc) (skipn (ci_npar_i ci) args)).
  { clear -Hw Hd Eu Ec. revert Eu.
    destruct sc as [| | | |r np bt prho fs| |a cargs|]; try discriminate; cbn [case_fields tctor_r]; intros Eu; subst usc.
    - assert (Hlp : length (tblock_pars np bt) = np) by (inversion Hw; assumption).
      assert (Hfb : exists es0 ts0, tdecs prho es0 /\ forallb (iclosed (length prho)) (tblock_pars np bt) = true /\
                     tdecs fs ts0 /\ mkIApps (Ictor r) (map (dsubst es0 0) (tblock_pars np bt) ++ ts0) = mkIApps (Ictor r) args).
      { remember (mkIApps (Ictor r) args) as U eqn:Eu. inversion Hd; subst. eauto 10. }
      destruct Hfb as (es0 & ts0 & Hes0 & Hcl0 & Hts0 & Eu).
      apply mkIApps_ctor_inj' in Eu. destruct Eu as [_ <-].
      rewrite skipn_app', length_map, Hlp.
      destruct (Nat.leb_spec np (ci_npar_i ci)).
      + rewrite (@skipn_all2 _ (ci_npar_i ci) (map (dsubst es0 0) (tblock_pars np bt))) by (rewrite length_map, Hlp; lia).
        cbn. apply tdecs_split. assumption.
      + replace (ci_npar_i ci - np) with 0 by lia. cbn [skipn]. rewrite <- map_skipn'. apply tdecs_app; [|assumption].
        apply ILLazySound.mkthunks_dec; [assumption|]. apply forallb_skipn. assumption.
    - destruct a as [|r0| | | | | | ]; try discriminate. remember (mkIApps (Ictor r0) args) as U eqn:Eu.
      inversion Hd as [| | | | | | |? ? ta ts Ha Hts]; subst.
      inversion Ha; subst.
      match goal with E : mkIApps _ _ = mkIApps _ _ |- _ => apply mkIApps_ctor_inj' in E; destruct E as [_ E] end.
      subst args.
      apply tdecs_split. exact Hts. }
  exists (skipn (ci_npar_i ci) args). split; [exact Hfl|]. split; [rewrite length_skipn; lia|].
  rewrite Eu. apply crn_head.
  - unfold switch_term. replace (map (option_map strip) (map snd ctx)) with (map snd (fst (dctx ctx, dsubst es (length ctx) b)))
      by (cbn; unfold dctx; rewrite !map_map; reflexivity).
    apply ih_iota; [exact Eio|exact E3| |].
    + unfold dbrs. rewrite nth_error_map, Eb. reflexivity.
    + cbn [fst]. rewrite iassum_dctx'. lia.
  - rewrite <- Eu. apply switch_term_closed.
    + exact (tdecs_closed _ _ He).
    + rewrite <- (tdecs_length _ _ He). exact Hc.
    + exact (tdec_closed _ _ Hd).
Qed.

Lemma proj_step : forall p sc args x, proj_fires F mr p sc = true ->
  nth_error args (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) = Some x ->
  iclosed 0 (mkIApps (Ictor (tctor_r sc)) args) = true ->
  CR (Iproj p (mkIApps (Ictor (tctor_r sc)) args)) x.
Proof.
  intros p sc args x Hp Hx Hc. unfold proj_fires, ILLazyMachine.trd in Hp.
  apply andb_prop in Hp as [Hp E2]. apply andb_prop in Hp as [Hp E1]. apply andb_prop in Hp as [Hp _].
  apply gidx_eqb_eq in E1. apply Nat.eqb_eq in E2. apply crn_head; [|exact Hc]. eapply ih_proj; eassumption.
Qed.

End Steps.
