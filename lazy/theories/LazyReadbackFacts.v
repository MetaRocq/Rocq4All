(* Distributed under the terms of the MIT license. *)
(** * LazyReadbackFacts.v — the weak-head readback's facts (WP-D3)

    - [trbw_mono]: the readback is monotone on the nose: a value that is
      further evaluated ([ILLazyMono.tle]) reads back the same.
    - [trbw_sound]: the readback of a well-formed value is closed and an
      [ired]-reduct of every decoding of the value. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv.
From IL2 Require ILStepCalc ILLazyMono.
From MetaRocq.Lazy Require Import LazyReadback.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

(** ** 1. Unfolding equations *)

Lemma trbws_nil : trbws [] = Some [].
Proof. reflexivity. Qed.

Lemma trbws_cons : forall v vs, trbws (v :: vs) = let* t := trbw v in let* ts := trbws vs in Some (t :: ts).
Proof. reflexivity. Qed.

Lemma trbw_clos : forall t rho, trbw (Tclos t rho) = let* es := trbws rho in Some (dsubst es 0 t).
Proof. reflexivity. Qed.

(** A pap read back as the application of its pieces. *)
Definition trbw_app (f : tvalue) (args : list tvalue) : option il :=
  let* ts := trbws args in let* tf := trbw f in Some (mkIApps tf ts).

Lemma trbw_pap : forall f args skip, trbw (Tpap f args skip) =
  let* ts := trbws args in
  match f, skip with
  | Tclos t rho, false =>
      let* es := trbws rho in
      if Nat.ltb (length args) (tnest_arity t) then Some (dsubst (List.rev ts ++ es) 0 (drop_lams (length args) t))
      else let* tf := trbw f in Some (mkIApps tf ts)
  | Tfix mfix rho i, true =>
      let* es := trbws rho in
      match nth_error mfix i with
      | Some d =>
          if Nat.ltb (fd_rarg d) (length args) && Nat.ltb (length args) (tnest_arity (fd_body d)) then
            Some (dsubst (List.rev ts ++ fix_env_dec mfix es) 0 (drop_lams (length args) (fd_body d)))
          else let* tf := trbw f in Some (mkIApps tf ts)
      | None => let* tf := trbw f in Some (mkIApps tf ts)
      end
  | _, _ => let* tf := trbw f in Some (mkIApps tf ts)
  end.
Proof. reflexivity. Qed.

Lemma trbw_fix : forall mfix rho i, trbw (Tfix mfix rho i) = let* es := trbws rho in Some (dsubst es 0 (Ifix mfix i)).
Proof. reflexivity. Qed.

Lemma trbw_thunk : forall p e th, trbw (Tthunk (None, p, e) th) = let* es := trbws e in Some (dsubst es 0 p).
Proof. reflexivity. Qed.

Lemma trbw_gthunk : forall g p e th, trbw (Tthunk (Some g, p, e) th) = Some (Iatom g).
Proof. reflexivity. Qed.

Lemma trbw_blk : forall r np bt prho fs, trbw (Tblock r np bt prho fs) =
  let* es := trbws prho in let* ts := trbws fs in
  Some (mkIApps (Ictor r) (map (dsubst es 0) (tblock_pars np bt) ++ ts)).
Proof. reflexivity. Qed.

Lemma trbw_prod : forall na vA vB, trbw (Tprod na vA vB) =
  let* tA := trbw vA in let* tB := trbw vB in
  match tB with Ilam _ _ B' => Some (Iprod na tA B') | _ => None end.
Proof. reflexivity. Qed.

Lemma trbw_accu : forall a args, trbw (Taccu a args) =
  let* ta := trbw_atom a in let* ts := trbws args in Some (mkIApps ta ts).
Proof. reflexivity. Qed.

Lemma trbw_bot : trbw Tbot = None.
Proof. reflexivity. Qed.

Lemma trbw_afix : forall r fp, trbw_atom (TAfix r fp) =
  let* tr := trbw r in
  let* tfp := match fp with
              | Tpap f args _ => let* tf := trbw f in let* ts := trbws args in Some (mkIApps tf ts)
              | _ => trbw fp
              end in
  Some (Iapp tfp tr).
Proof. reflexivity. Qed.

Lemma trbw_alet : forall na d A b rho, trbw_atom (TAlet na d A b rho) =
  let* es := trbws rho in Some (dsubst es 0 (Ilet na d A b)).
Proof. reflexivity. Qed.

Lemma trbw_aswitch : forall ci pars pr v brs rho, trbw_atom (TAswitch ci pars pr v brs rho) =
  let* tv := trbw v in let* es := trbws rho in Some (switch_term es ci pars pr tv brs).
Proof. reflexivity. Qed.

Lemma trbws_length : forall vs ts, trbws vs = Some ts -> length ts = length vs.
Proof.
  induction vs as [|v vs IH]; intros ts H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (trbw v); [|discriminate]. destruct (trbws vs) as [ts'|] eqn:E; [|discriminate].
    injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Lemma trbws_app : forall vs1 vs2 ts1 ts2, trbws vs1 = Some ts1 -> trbws vs2 = Some ts2 -> trbws (vs1 ++ vs2) = Some (ts1 ++ ts2).
Proof.
  induction vs1 as [|v vs1 IH]; intros vs2 ts1 ts2 H1 H2; cbn in H1 |- *.
  - injection H1 as <-. exact H2.
  - destruct (trbw v) as [t|]; [|discriminate]. destruct (trbws vs1) as [ts1'|] eqn:E; [|discriminate].
    injection H1 as <-. fold trbws. rewrite (IH vs2 ts1' ts2 eq_refl H2). reflexivity.
Qed.

Lemma trbws_nth : forall vs ts i v, trbws vs = Some ts -> nth_error vs i = Some v ->
  exists t, nth_error ts i = Some t /\ trbw v = Some t.
Proof.
  induction vs as [|w vs IH]; intros ts i v H Hi; [destruct i; discriminate|].
  rewrite trbws_cons in H. destruct (trbw w) as [t|] eqn:Ew; [|discriminate].
  destruct (trbws vs) as [ts'|] eqn:E; [|discriminate]. injection H as <-.
  destruct i as [|i]; cbn in Hi |- *.
  - injection Hi as <-. eauto.
  - eapply IH; eauto.
Qed.

(** ** 2. Monotonicity *)

Import ILLazyMono.

(** The statement, strengthened by the pieces the pap clauses read. *)
Definition MonoV (v v' : tvalue) : Prop :=
  (forall u, trbw v = Some u -> trbw v' = Some u) /\
  match v, v' with
  | Tclos _ rho, Tclos _ rho' | Tfix _ rho _, Tfix _ rho' _ =>
      forall es, trbws rho = Some es -> trbws rho' = Some es
  | Tpap f args _, Tpap f' args' _ =>
      (forall u, trbw f = Some u -> trbw f' = Some u) /\
      (forall ts, trbws args = Some ts -> trbws args' = Some ts)
  | _, _ => True
  end.

Lemma trbw_mono_mut :
  (forall v v', tle v v' -> MonoV v v') /\
  (forall a a', tle_atom a a' -> forall u, trbw_atom a = Some u -> trbw_atom a' = Some u) /\
  (forall vs vs', tles vs vs' -> forall ts, trbws vs = Some ts -> trbws vs' = Some ts).
Proof.
  apply tle_mutind.
  - (* bot *) intros v. split; [intros u H; discriminate|]. exact I.
  - (* clos *) intros t rho rho' _ IH. split; [|exact IH].
    intros u. rewrite !trbw_clos. destruct (trbws rho) as [es|] eqn:E; [|discriminate].
    rewrite (IH es eq_refl). exact (fun H => H).
  - (* pap *) intros f f' args args' skip Hf [IHf IHf2] Hta IHa. split; [|split; [exact IHf|exact IHa]].
    intros u. rewrite !trbw_pap. destruct (trbws args) as [ts|] eqn:Ea; [|discriminate].
    rewrite (IHa ts eq_refl). rewrite (tles_length _ _ Hta) in *.
    revert IHf2. inversion Hf as [| t rho rho' Hr| | mfix rho rho' i Hr| | | |]; subst; intros IHf2.
    + intros H. destruct skip; cbn in H; destruct (trbw Tbot); discriminate.
    + destruct skip.
      * intros H. destruct (trbw (Tclos t rho)) as [tf|] eqn:E; [|discriminate]. rewrite (IHf tf eq_refl). exact H.
      * destruct (trbws rho) as [es|] eqn:E; [|discriminate]. rewrite (IHf2 es eq_refl).
        destruct (Nat.ltb _ _); [exact (fun H => H)|].
        intros H. destruct (trbw (Tclos t rho)) as [tf|] eqn:E'; [|discriminate]. rewrite (IHf tf eq_refl). exact H.
    + intros Hu; match type of Hu with context [trbw ?f0] =>
             destruct (trbw f0) as [tf|] eqn:E; [|destruct skip; discriminate] end;
           rewrite (IHf tf eq_refl); destruct skip; exact Hu.
    + destruct skip.
      * destruct (trbws rho) as [es|] eqn:E; [|discriminate]. rewrite (IHf2 es eq_refl).
        destruct (nth_error _ _) as [d|]; [destruct (_ && _)|]; try exact (fun H => H);
          intros H; destruct (trbw (Tfix _ _ _)) as [tf|] eqn:E'; try discriminate;
          rewrite (IHf tf eq_refl); exact H.
      * intros H. destruct (trbw (Tfix _ _ _)) as [tf|] eqn:E; [|discriminate]. rewrite (IHf tf eq_refl). exact H.
    + intros Hu; match type of Hu with context [trbw ?f0] =>
             destruct (trbw f0) as [tf|] eqn:E; [|destruct skip; discriminate] end;
           rewrite (IHf tf eq_refl); destruct skip; exact Hu.
    + intros Hu; match type of Hu with context [trbw ?f0] =>
             destruct (trbw f0) as [tf|] eqn:E; [|destruct skip; discriminate] end;
           rewrite (IHf tf eq_refl); destruct skip; exact Hu.
    + intros Hu; match type of Hu with context [trbw ?f0] =>
             destruct (trbw f0) as [tf|] eqn:E; [|destruct skip; discriminate] end;
           rewrite (IHf tf eq_refl); destruct skip; exact Hu.
    + intros Hu; match type of Hu with context [trbw ?f0] =>
             destruct (trbw f0) as [tf|] eqn:E; [|destruct skip; discriminate] end;
           rewrite (IHf tf eq_refl); destruct skip; exact Hu.
  - (* fix *) intros mfix rho rho' i _ IH. split; [|exact IH].
    intros u. rewrite !trbw_fix. destruct (trbws rho) as [es|] eqn:E; [|discriminate].
    rewrite (IH es eq_refl). exact (fun H => H).
  - (* thunk *) intros og p e e' th th' _ IH _ _. split; [|exact I].
    intros u. destruct og as [g|]; [rewrite !trbw_gthunk; exact (fun H => H)|].
    rewrite !trbw_thunk. destruct (trbws e) as [es|] eqn:E; [|discriminate]. rewrite (IH es eq_refl). exact (fun H => H).
  - (* block *) intros r np bt prho prho' fs fs' _ IHp _ IHf. split; [|exact I].
    intros u. rewrite !trbw_blk. destruct (trbws prho) as [es|] eqn:E; [|discriminate]. rewrite (IHp es eq_refl).
    destruct (trbws fs) as [ts|] eqn:E'; [|discriminate]. rewrite (IHf ts eq_refl). exact (fun H => H).
  - (* prod *) intros na vA vA' vB vB' _ [IHA _] _ [IHB _]. split; [|exact I].
    intros u. rewrite !trbw_prod. destruct (trbw vA) as [tA|] eqn:EA; [|discriminate]. rewrite (IHA tA eq_refl).
    destruct (trbw vB) as [tB|] eqn:EB; [|discriminate]. rewrite (IHB tB eq_refl). exact (fun H => H).
  - (* accu *) intros a a' args args' _ IHa _ IHs. split; [|exact I].
    intros u. rewrite !trbw_accu. destruct (trbw_atom a) as [ta|] eqn:Ea; [|discriminate]. rewrite (IHa ta eq_refl).
    destruct (trbws args) as [ts|] eqn:Es; [|discriminate]. rewrite (IHs ts eq_refl). exact (fun H => H).
  - (* id *) intros g u H. exact H.
  - (* ctor *) intros r u H. exact H.
  - (* clos *) intros v v' _ [IH _] u. exact (IH u).
  - (* let *) intros na d A b rho rho' _ IH u. rewrite !trbw_alet. destruct (trbws rho) as [es|] eqn:E; [|discriminate].
    rewrite (IH es eq_refl). exact (fun H => H).
  - (* fix *) intros r r' fp fp' _ [IHr _] Hfp [IHfp IHfp2] u. rewrite !trbw_afix.
    destruct (trbw r) as [tr|]; [|discriminate]. rewrite (IHr tr eq_refl).
    revert IHfp IHfp2. destruct Hfp as [v0| | f f' args args' skip _ _| | | | |]; intros IHfp IHfp2.
    3:{ destruct IHfp2 as [IH1 IH2].
        destruct (trbw f) as [tf|] eqn:Ef; [|discriminate]. rewrite (IH1 tf eq_refl).
        destruct (trbws args) as [ts|] eqn:Es; [|discriminate]. rewrite (IH2 ts eq_refl). exact (fun H => H). }
    1: { rewrite trbw_bot. intros Hx; discriminate Hx. }
    all: match goal with |- context [trbw ?x] => destruct (trbw x) as [tfp|] eqn:Efp end; [|intros Hx; cbn in Hx; discriminate Hx]; rewrite (IHfp tfp eq_refl); exact (fun H => H).
  - (* proj *) intros p v v' _ [IH _] u. cbn [trbw_atom]. destruct (trbw v) as [t|] eqn:E; [|discriminate].
    rewrite (IH t eq_refl). exact (fun H => H).
  - (* switch *) intros ci pars pr v v' brs rho rho' _ [IHv _] _ IHr u. rewrite !trbw_aswitch.
    destruct (trbw v) as [tv|] eqn:Ev; [|discriminate]. rewrite (IHv tv eq_refl).
    destruct (trbws rho) as [es|] eqn:Er; [|discriminate]. rewrite (IHr es eq_refl). exact (fun H => H).
  - (* app *) intros v v' _ [IH _] u. exact (IH u).
  - (* nil *) intros ts H. exact H.
  - (* cons *) intros v v' vs vs' _ [IH _] _ _ IHs ts. rewrite !trbws_cons.
    destruct (trbw v) as [t|] eqn:E; [|discriminate]. rewrite (IH t eq_refl).
    destruct (trbws vs) as [ts'|] eqn:Es; [|discriminate]. rewrite (IHs ts' eq_refl). exact (fun H => H).
Qed.

(** WP-D3, for [reduce_mono] (L2). *)
Theorem trbw_mono : forall v v' u, trbw v = Some u -> tle v v' -> trbw v' = Some u.
Proof. intros v v' u H Hle. exact (proj1 (proj1 trbw_mono_mut v v' Hle) u H). Qed.

Theorem trbws_mono : forall vs vs' us, trbws vs = Some us -> tles vs vs' -> trbws vs' = Some us.
Proof. intros vs vs' us H Hle. exact (proj2 (proj2 trbw_mono_mut) vs vs' Hle us H). Qed.

(** ** 3. Congruences and substitution *)

Lemma Forall2_map_same {A B} (R : B -> B -> Prop) (f g : A -> B) :
  forall l, (forall x, In x l -> R (f x) (g x)) -> Forall2 R (map f l) (map g l).
Proof. induction l as [|x l IH]; intros H; cbn; constructor; [apply H; left; reflexivity|apply IH; intros; apply H; right; auto]. Qed.

Lemma Forall2_nth_cases {A B} (R : A -> B -> Prop) : forall l l', Forall2 R l l' -> forall i,
  (nth_error l i = None /\ nth_error l' i = None) \/
  exists x x', nth_error l i = Some x /\ nth_error l' i = Some x' /\ R x x'.
Proof.
  induction 1 as [|x x' l l' Hx _ IH]; intros i; [left; destruct i; split; reflexivity|].
  destruct i as [|i]; cbn; [right; eauto|apply IH].
Qed.

Section Cong.
Variables (rd : readings) (glob : gidx -> il) (F : flags).
Local Notation IR := (ired rd glob F).

Lemma ired_list {A} (C : list A -> il) (R : A -> A -> Prop) :
  (forall l1 x x' l2, R x x' -> IR (C (l1 ++ x :: l2)) (C (l1 ++ x' :: l2))) ->
  forall l l', Forall2 R l l' -> IR (C l) (C l').
Proof.
  intros HC l l' H. enough (E : forall l1, IR (C (l1 ++ l)) (C (l1 ++ l'))) by exact (E []).
  induction H as [|x x' l l' Hx _ IH]; intros l1; [apply ired_refl|].
  eapply ired_trans; [apply HC; exact Hx|]. specialize (IH (l1 ++ [x'])). rewrite <- !app_assoc in IH. exact IH.
Qed.

Lemma ired_mkIApps_args : forall f ts us, Forall2 IR ts us -> IR (mkIApps f ts) (mkIApps f us).
Proof. intros f. apply (ired_list (mkIApps f)). intros. apply ired_mkIApps_arg. assumption. Qed.

Lemma ired_mkIApps : forall f f' ts us, IR f f' -> Forall2 IR ts us -> IR (mkIApps f ts) (mkIApps f' us).
Proof.
  intros f f' ts us Hf Hts. eapply ired_trans; [apply ired_mkIApps_head; exact Hf|]. apply ired_mkIApps_args. exact Hts.
Qed.

Lemma ired_prod : forall na A A' B B', IR A A' -> IR B B' -> IR (Iprod na A B) (Iprod na A' B').
Proof.
  intros. eapply ired_trans; [apply ired_prod_l; eassumption|].
  apply (ired_cong rd glob F (Iprod na A')); [intros; apply cr_prod_r; assumption|assumption].
Qed.

Lemma ired_lam : forall na A A' B B', IR A A' -> IR B B' -> IR (Ilam na A B) (Ilam na A' B').
Proof.
  intros. eapply ired_trans.
  - apply (ired_cong rd glob F (fun x => Ilam na x B)); [intros; apply cr_lam_l; assumption|eassumption].
  - apply (ired_cong rd glob F (Ilam na A')); [intros; apply cr_lam_r; assumption|assumption].
Qed.

Lemma ired_let : forall na d d' A A' b b', IR d d' -> IR A A' -> IR b b' -> IR (Ilet na d A b) (Ilet na d' A' b').
Proof.
  intros. eapply ired_trans; [apply ired_let_d; eassumption|]. eapply ired_trans.
  - apply (ired_cong rd glob F (fun x => Ilet na d' x b)); [intros; apply cr_let_ty; assumption|eassumption].
  - apply (ired_cong rd glob F (Ilet na d' A')); [intros; apply cr_let_b; assumption|assumption].
Qed.

Lemma ired_app : forall f f' a a', IR f f' -> IR a a' -> IR (Iapp f a) (Iapp f' a').
Proof. intros. eapply ired_trans; [apply ired_app_l; eassumption|apply ired_app_r; assumption]. Qed.

Definition BR (b b' : list (aname * option il) * il) : Prop := fst b = fst b' /\ IR (snd b) (snd b').

Lemma ired_case_parts : forall ci pars pars' pr pr' c c' brs brs',
  Forall2 IR pars pars' -> IR pr pr' -> IR c c' -> Forall2 BR brs brs' ->
  IR (Icase ci pars pr c brs) (Icase ci pars' pr' c' brs').
Proof.
  intros ci pars pars' pr pr' c c' brs brs' Hp Hr Hc Hb. eapply ired_trans; [|eapply ired_trans; [|eapply ired_trans]].
  - apply (ired_list (fun l => Icase ci l pr c brs) IR); [|exact Hp].
    intros l1 x x' l2 H. apply (ired_cong rd glob F (fun y => Icase ci (l1 ++ y :: l2) pr c brs)); [|exact H].
    intros; apply cr_case_par; assumption.
  - apply (ired_cong rd glob F (fun y => Icase ci pars' y c brs)); [intros; apply cr_case_ret; assumption|exact Hr].
  - apply ired_case_scr. exact Hc.
  - apply (ired_list (fun l => Icase ci pars' pr' c' l) BR); [|exact Hb].
    intros l1 [ctx b] [ctx' b'] l2 [E H]. cbn in E, H. subst ctx'.
    apply (ired_cong rd glob F (fun y => Icase ci pars' pr' c' (l1 ++ (ctx, y) :: l2))); [|exact H].
    intros; apply cr_case_br; assumption.
Qed.

Definition FR (d d' : aname * il * nat * il) : Prop :=
  fd_name d = fd_name d' /\ fd_rarg d = fd_rarg d' /\ IR (fd_type d) (fd_type d') /\ IR (fd_body d) (fd_body d').

Lemma ired_fix_parts : forall mfix mfix' i, Forall2 FR mfix mfix' -> IR (Ifix mfix i) (Ifix mfix' i).
Proof.
  intros mfix mfix' i H. apply (ired_list (fun l => Ifix l i) FR); [|exact H].
  intros l1 [[[na ty] ra] b] [[[na' ty'] ra'] b'] l2 (E1 & E2 & Hty & Hb). cbn in *. subst na' ra'.
  eapply ired_trans.
  - apply (ired_cong rd glob F (fun y => Ifix (l1 ++ (na, y, ra, b) :: l2) i)); [|exact Hty].
    intros; apply cr_fix_ty; assumption.
  - apply (ired_cong rd glob F (fun y => Ifix (l1 ++ (na, ty', ra, y) :: l2) i)); [|exact Hb].
    intros; apply cr_fix_body; assumption.
Qed.

(** Substituting reducts reduces (on stripped code: [cred] has no
    congruence under the markers). *)
Lemma ired_isubst : forall t s s' k, Forall2 IR s s' -> IR (isubst s k (strip t)) (isubst s' k (strip t)).
Proof.
  induction t using il_ind'; intros s s' k Hs; cbn [strip isubst].
  - destruct (Nat.leb k n); [|apply ired_refl].
    destruct (Forall2_nth_cases _ _ _ Hs (n - k)) as [[E1 E2]|(x & x' & E1 & E2 & H)]; rewrite E1, E2.
    + rewrite (Forall2_length Hs). apply ired_refl.
    + exact H.
  - apply ired_refl.
  - apply ired_prod; auto.
  - apply ired_lam; auto.
  - apply ired_let; auto.
  - apply ired_app; auto.
  - apply ired_refl.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs. apply ired_case_parts; auto.
    + rewrite !map_map. apply Forall2_map_same. intros x Hx. apply Hpars; auto.
    + rewrite !map_map. apply Forall2_map_same. intros [ctx b] Hx. split; [reflexivity|]. cbn.
      apply (proj2 (Hbrs _ Hx)). exact Hs.
  - apply ired_proj. auto.
  - rename H into Hm. rewrite Forall_forall in Hm. apply ired_fix_parts. rewrite !map_map, !length_map.
    apply Forall2_map_same. intros [[[na ty] ra] b] Hx. destruct (Hm _ Hx) as [Hty Hb]. cbn in *.
    repeat split; cbn [fd_type fd_body]; auto.
  - auto.
  - auto.
Qed.

Lemma ired_dsubst : forall t es es' k, Forall2 IR es es' -> IR (dsubst es k t) (dsubst es' k t).
Proof. intros. apply ired_isubst. assumption. Qed.

(** β over the first [#|ts|] binders of a λ-nest. *)
Lemma ired_drop_lams : f_beta F = true -> forall ts t es, length ts <= tnest_arity t ->
  forallb (iclosed 0) es = true -> forallb (iclosed 0) ts = true -> iclosed (length es) t = true ->
  IR (mkIApps (dsubst es 0 t) ts) (dsubst (List.rev ts ++ es) 0 (drop_lams (length ts) t)).
Proof.
  intros Hb ts. induction ts as [|x ts IH]; intros t es Hl Hes Hts Hcl; [apply ired_refl|].
  destruct t as [| | |na A b| | | | | | | |]; cbn [tnest_arity length] in Hl; try lia.
  cbn in Hts. apply andb_prop in Hts as [Hx Hts]. cbn in Hcl. apply andb_prop in Hcl as [HclA Hclb].
  cbn [mkIApps drop_lams length List.rev]. rewrite <- app_assoc. cbn [app].
  eapply ired_trans; [|apply IH; cbn [length]; auto; [lia|cbn; rewrite Hx; exact Hes]].
  apply ired_mkIApps_head. apply ired_step.
  replace (dsubst (x :: es) 0 b) with (isubst [x] 0 (dsubst es 1 b))
    by (unfold dsubst; rewrite <- (isubst_compose0 _ [x] es Hes); reflexivity).
  apply cr_head.
  - apply ih_beta. exact Hb.
  - cbn [iclosed]. rewrite Hx, Bool.andb_true_r.
    apply (dsubst_closed es 0 (Ilam na A b)); [exact Hes|]. cbn. rewrite Nat.add_0_r, HclA.
    replace (length es + 1) with (S (length es)) by lia. exact Hclb.
Qed.

(** [ired_drop_lams] as a non-block chain: every step is a head β under an application spine. *)
Lemma ired_drop_lams_nb : f_beta F = true -> forall ts t es, length ts <= tnest_arity t ->
  forallb (iclosed 0) es = true -> forallb (iclosed 0) ts = true -> iclosed (length es) t = true ->
  ired_nb rd glob F (mkIApps (dsubst es 0 t) ts) (dsubst (List.rev ts ++ es) 0 (drop_lams (length ts) t)).
Proof.
  intros Hb ts. induction ts as [|x ts IH]; intros t es Hl Hes Hts Hcl; [apply ired_nb_refl|].
  destruct t as [| | |na A b| | | | | | | |]; cbn [tnest_arity length] in Hl; try lia.
  cbn in Hts. apply andb_prop in Hts as [Hx Hts]. cbn in Hcl. apply andb_prop in Hcl as [HclA Hclb].
  cbn [mkIApps drop_lams length List.rev]. rewrite <- app_assoc. cbn [app].
  eapply ired_nb_trans; [|apply IH; cbn [length]; auto; [lia|cbn; rewrite Hx; exact Hes]].
  apply ired_nb_mkIApps_head. apply ired_nb_step.
  replace (dsubst (x :: es) 0 b) with (isubst [x] 0 (dsubst es 1 b))
    by (unfold dsubst; rewrite <- (isubst_compose0 _ [x] es Hes); reflexivity).
  apply crn_head.
  - apply ih_beta. exact Hb.
  - cbn [iclosed]. rewrite Hx, Bool.andb_true_r.
    apply (dsubst_closed es 0 (Ilam na A b)); [exact Hes|]. cbn. rewrite Nat.add_0_r, HclA.
    replace (length es + 1) with (S (length es)) by lia. exact Hclb.
Qed.

End Cong.

Lemma iclosed_drop_lams : forall n t k, n <= tnest_arity t -> iclosed k t = true -> iclosed (n + k) (drop_lams n t) = true.
Proof.
  induction n as [|n IH]; intros t k Hn H; [exact H|].
  destruct t as [| | |na A b| | | | | | | |]; cbn [tnest_arity] in Hn; try lia.
  cbn [drop_lams]. cbn in H. apply andb_prop in H as [_ H]. replace (S n + k) with (n + S k) by lia.
  apply IH; [lia|exact H].
Qed.

(** GF-4: the scoping of the domain code of a pap's λ (the kernel's suspension over the
    extended environment, cClosure.ml:798-815). *)
Lemma ifix_ok_drop_lams : forall n t, ifix_ok t = true -> ifix_ok (drop_lams n t) = true.
Proof.
  induction n as [|n IH]; intros t H; [exact H|].
  destruct t as [| | |na A b| | | | | | | |]; cbn [drop_lams]; try exact H.
  cbn in H. apply andb_prop in H as [_ H]. exact (IH b H).
Qed.

Lemma fix_body_scoped : forall k mfix i d, nth_error mfix i = Some d -> iclosed k (Ifix mfix i) = true ->
  ifix_ok (Ifix mfix i) = true -> iclosed (length mfix + k) (fd_body d) = true /\ ifix_ok (fd_body d) = true.
Proof.
  intros k mfix i d E Hc Hf. apply nth_error_In in E. cbn [iclosed] in Hc. cbn [ifix_ok] in Hf.
  apply andb_prop in Hf as [_ Hf]. rewrite forallb_forall in Hc, Hf. specialize (Hc _ E). specialize (Hf _ E).
  destruct d as [[[na ty] r] b]. cbn in Hc, Hf |- *. apply andb_prop in Hc as [_ Hc]. apply andb_prop in Hf as [_ Hf].
  split; assumption.
Qed.

Lemma fix_env_dec_eq : forall mfix es, fix_env_dec mfix es = ifix_subst (ILStepCalc.fix_dec es mfix) ++ es.
Proof.
  intros mfix es. unfold fix_env_dec. rewrite ifix_subst_fsub, ILStepCalc.length_fix_dec.
  induction (length mfix) as [|n IH]; cbn -[dsubst]; [reflexivity|]. rewrite ILStepCalc.dsubst_fix, IH. reflexivity.
Qed.

Lemma length_fix_env_dec : forall mfix es, length (fix_env_dec mfix es) = length mfix + length es.
Proof.
  intros. rewrite fix_env_dec_eq, length_app, length_ifix_subst, ILStepCalc.length_fix_dec. reflexivity.
Qed.

Lemma tis_ctor_trbw : forall a x, tis_ctor a = true -> trbw a = Some x -> iis_ctor_app x = true.
Proof.
  intros a x Hc H. destruct a as [| | | |r np bt prho fs| |[]  args|]; try discriminate.
  - rewrite trbw_blk in H. destruct (trbws prho); [|discriminate]. destruct (trbws fs); [|discriminate].
    injection H as <-. apply ILStepCalc.iis_ctor_app_mkIApps.
  - rewrite trbw_accu in H. cbn [trbw_atom] in H. destruct (trbws args); [|discriminate].
    injection H as <-. apply ILStepCalc.iis_ctor_app_mkIApps.
Qed.

Lemma fix_body_closed : forall k mfix i j d, iclosed k (Ifix mfix i) = true -> nth_error mfix j = Some d ->
  iclosed (length mfix + k) (fd_body d) = true.
Proof.
  intros k mfix i j d H E. cbn [iclosed] in H. rewrite forallb_forall in H.
  specialize (H d (nth_error_In _ _ E)). destruct d as [[[na ty] ra] b]. apply andb_prop in H as [_ H]. exact H.
Qed.

Lemma ired_lam_inv : forall rd glob F na A B X, ired rd glob F (Ilam na A B) X ->
  exists A' B', X = Ilam na A' B' /\ ired rd glob F A A' /\ ired rd glob F B B'.
Proof.
  intros rd glob F na A B X H. apply clos_rt_rt1n in H. remember (Ilam na A B) as L eqn:EL. revert A B EL.
  induction H as [x|x y z Hxy _ IH]; intros A B ->.
  - exists A, B. split; [reflexivity|split; apply ired_refl].
  - inversion Hxy as [t u Hh _| | | | | | | | | | | | | | | |]; subst.
    + exfalso. inversion Hh. destruct args using rev_ind; [discriminate|]. rewrite mkIApps_snoc in *. discriminate.
    + destruct (IH _ _ eq_refl) as (A2 & B2 & -> & H1 & H2). exists A2, B2. split; [reflexivity|].
      split; [eapply ired_trans; [apply ired_step; eassumption|exact H1]|exact H2].
    + destruct (IH _ _ eq_refl) as (A2 & B2 & -> & H1 & H2). exists A2, B2. split; [reflexivity|].
      split; [exact H1|eapply ired_trans; [apply ired_step; eassumption|exact H2]].
Qed.

(** ** 4. Soundness *)

Section Sound.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).
Local Notation IR := (ired (mr_rd mr) glob F).
Local Notation TW := (twf F dA Ft mr glob).
Local Notation TWA := (twf_atom F dA Ft mr glob).

(** A readback [u] of a value decoding to [T]: closed, a reduct of [T]. *)
Definition Rc (T u : il) : Prop := iclosed 0 u = true /\ IR T u.

Lemma Forall2_Rc_ired : forall ts us, Forall2 Rc ts us -> Forall2 IR ts us.
Proof. induction 1; constructor; [apply H|assumption]. Qed.

Lemma Forall2_Rc_closed : forall ts us, Forall2 Rc ts us -> forallb (iclosed 0) us = true.
Proof. induction 1; cbn; [reflexivity|]. rewrite (proj1 H). exact IHForall2. Qed.

Definition SV (v : tvalue) (T : il) : Prop :=
  (TW v -> forall u, trbw v = Some u -> Rc T u) /\
  match v with
  | Tclos t rho =>
      exists es, T = dsubst es 0 t /\ forallb (iclosed 0) es = true /\ length es = length rho /\
        (Forall TW rho -> forall us, trbws rho = Some us -> Forall2 Rc es us)
  | Tfix mfix rho i =>
      exists es, T = dsubst es 0 (Ifix mfix i) /\ forallb (iclosed 0) es = true /\ length es = length rho /\
        (Forall TW rho -> forall us, trbws rho = Some us -> Forall2 Rc es us)
  | Tpap f args _ =>
      forall uf us, TW f -> Forall TW args -> trbw f = Some uf -> trbws args = Some us -> Rc T (mkIApps uf us)
  | _ => True
  end.

Definition SA (a : tatom) (T : il) : Prop := TWA a -> forall u, trbw_atom a = Some u -> Rc T u.

Definition SL (vs : list tvalue) (ts : list il) : Prop :=
  Forall TW vs -> forall us, trbws vs = Some us -> Forall2 Rc ts us.

Lemma Rc_dsubst : forall es us t, Forall2 Rc es us -> forallb (iclosed 0) es = true ->
  iclosed (length es) t = true -> Rc (dsubst es 0 t) (dsubst us 0 t).
Proof.
  intros es us t H Hes Hc. split.
  - apply dsubst_closed; [exact (Forall2_Rc_closed _ _ H)|]. rewrite Nat.add_0_r, <- (Forall2_length H). exact Hc.
  - apply ired_dsubst. apply Forall2_Rc_ired. exact H.
Qed.

Lemma Rc_mkIApps : forall tf uf ts us, Rc tf uf -> Forall2 Rc ts us -> Rc (mkIApps tf ts) (mkIApps uf us).
Proof.
  intros tf uf ts us [Hc Hr] H. split.
  - rewrite iclosed_mkIApps, Hc. exact (Forall2_Rc_closed _ _ H).
  - apply ired_mkIApps; [exact Hr|]. apply Forall2_Rc_ired. exact H.
Qed.

Lemma Rc_refl : forall t, iclosed 0 t = true -> Rc t t.
Proof. intros t H. split; [exact H|apply ired_refl]. Qed.

Lemma Rc_trans : forall t u w, IR t u -> Rc u w -> Rc t w.
Proof. intros t u w H [Hc Hr]. split; [exact Hc|eapply ired_trans; eassumption]. Qed.

Lemma trbw_sound_mut :
  (forall v T, tdec v T -> SV v T) /\ (forall a T, tdec_atom a T -> SA a T) /\ (forall vs ts, tdecs vs ts -> SL vs ts).
Proof.
  apply tdec_mutind.
  - (* clos *) intros t rho es Hd IH Hc Hl. pose proof (tdecs_closed _ _ Hd) as Hes. split.
    + intros Hw u Hu. inversion Hw; subst. rewrite trbw_clos in Hu.
      destruct (trbws rho) as [us|] eqn:E; [|discriminate]. injection Hu as <-.
      apply Rc_dsubst; [exact (IH ltac:(assumption) us ltac:(first [reflexivity|assumption]))|exact Hes|rewrite <- (tdecs_length _ _ Hd); exact Hc].
    + exists es. repeat split; [exact Hes|symmetry; exact (tdecs_length _ _ Hd)|exact IH].
  - (* pap *) intros f args skip tf ts Hdf IHf Hda IHa. destruct IHf as [IHf IHf2].
    assert (Plain : forall uf us, TW f -> Forall TW args -> trbw f = Some uf -> trbws args = Some us ->
              Rc (mkIApps tf ts) (mkIApps uf us)).
    { intros uf us Hwf Hwa Ef Ea. apply Rc_mkIApps; [exact (IHf Hwf uf Ef)|exact (IHa Hwa us ltac:(first [reflexivity|assumption]))]. }
    split; [|exact Plain].
    intros Hw u Hu. inversion Hw as [| ? ? ? Hwf Hwa Hpap| | | | |]; subst.
    rewrite trbw_pap in Hu. destruct (trbws args) as [us|] eqn:Ea; [|discriminate].
    pose proof (IHa Hwa us ltac:(first [reflexivity|assumption])) as Has. pose proof (trbws_length _ _ Ea) as Hlu.
    pose proof (Forall2_Rc_closed _ _ Has) as Hus.
    assert (Else : forall uf, trbw f = Some uf -> Some (mkIApps uf us) = Some u -> Rc (mkIApps tf ts) u).
    { intros uf Ef E. injection E as <-. exact (Plain uf us Hwf Hwa Ef eq_refl). }
    destruct f as [t rho| | mfix rho i| | | | |]; cbn [pap_ok] in Hpap; try contradiction.
    + (* closure pap *) destruct Hpap as (-> & Hb & Hlt).
      destruct IHf2 as (es & -> & Hes & Hles & IHr). inversion Hwf as [? ? Hwr Hct _ _| | | | | |]; subst.
      destruct (trbws rho) as [esU|] eqn:Er; [|discriminate]. rewrite (proj2 (Nat.ltb_lt _ _) Hlt) in Hu.
      injection Hu as <-. pose proof (IHr Hwr esU eq_refl) as Hr.
      pose proof (Forall2_Rc_closed _ _ Hr) as HesU. pose proof (trbws_length _ _ Er) as HlU.
      eapply Rc_trans.
      { apply ired_mkIApps; [apply ired_dsubst; exact (Forall2_Rc_ired _ _ Hr)|exact (Forall2_Rc_ired _ _ Has)]. }
      rewrite <- Hlu. split.
      * apply dsubst_closed; [rewrite forallb_app, ILRed.forallb_rev', Hus, HesU; reflexivity|].
        rewrite length_app, length_rev, Nat.add_0_r, HlU. apply iclosed_drop_lams; [lia|exact Hct].
      * apply ired_drop_lams; [exact Hb|lia|exact HesU|exact Hus|rewrite HlU; exact Hct].
    + (* fixpoint pap *) destruct Hpap as (d & Ed & Hpap). destruct skip.
      2:{ destruct (trbw (Tfix mfix rho i)) as [uf|] eqn:Ef; [|discriminate]. exact (Else uf eq_refl Hu). }
      destruct Hpap as (Hf & Hrel & Hb & (a & Ena & Hca) & Hlt).
      destruct IHf2 as (es & -> & Hes & Hles & IHr). inversion Hwf as [| |? ? ? Hwr Hct Hfo| | | |]; subst.
      destruct (trbws rho) as [esU|] eqn:Er; [|discriminate]. rewrite Ed in Hu.
      assert (Hra : fd_rarg d < length args) by (apply nth_error_Some; congruence).
      rewrite (proj2 (Nat.ltb_lt _ _) Hra), (proj2 (Nat.ltb_lt _ _) Hlt) in Hu. cbn in Hu. injection Hu as <-.
      pose proof (IHr Hwr esU eq_refl) as Hr.
      pose proof (Forall2_Rc_closed _ _ Hr) as HesU. pose proof (trbws_length _ _ Er) as HlU.
      destruct (trbws_nth _ _ _ _ Ea Ena) as (tc & Etc & Ea').
      eapply Rc_trans.
      { apply ired_mkIApps; [apply ired_dsubst; exact (Forall2_Rc_ired _ _ Hr)|exact (Forall2_Rc_ired _ _ Has)]. }
      eapply Rc_trans.
      { apply ired_step. eapply ILStepCalc.fix_red; try eassumption.
        - rewrite HlU. exact Hct.
        - eapply tis_ctor_trbw; eassumption. }
      rewrite fix_env_dec_eq, <- Hlu.
      assert (Hcb : iclosed (length (ifix_subst (ILStepCalc.fix_dec esU mfix)) + length esU) (fd_body d) = true).
      { rewrite length_ifix_subst, ILStepCalc.length_fix_dec, HlU. eapply fix_body_closed; eassumption. }
      assert (Hfs : forallb (iclosed 0) (ifix_subst (ILStepCalc.fix_dec esU mfix)) = true).
      { apply (ifix_subst_closed _ i). rewrite <- ILStepCalc.dsubst_fix. apply dsubst_closed; [exact HesU|].
        rewrite Nat.add_0_r, HlU. exact Hct. }
      split.
      * apply dsubst_closed; [rewrite !forallb_app, ILRed.forallb_rev', Hus, Hfs, HesU; reflexivity|].
        rewrite !length_app, length_rev, Nat.add_0_r. apply iclosed_drop_lams; [lia|].
        exact Hcb.
      * apply ired_drop_lams; [exact Hb|lia| |exact Hus|rewrite length_app; exact Hcb].
        rewrite forallb_app, Hfs, HesU. reflexivity.
  - (* fix *) intros mfix rho i es Hd IH Hc Hi. pose proof (tdecs_closed _ _ Hd) as Hes. split.
    + intros Hw u Hu. inversion Hw; subst. rewrite trbw_fix in Hu.
      destruct (trbws rho) as [us|] eqn:E; [|discriminate]. injection Hu as <-.
      apply Rc_dsubst; [exact (IH ltac:(assumption) us ltac:(first [reflexivity|assumption]))|exact Hes|rewrite <- (tdecs_length _ _ Hd); exact Hc].
    + exists es. repeat split; [exact Hes|symmetry; exact (tdecs_length _ _ Hd)|exact IH].
  - (* thunk *) intros p e th es Hd IH Hc. split; [|exact I].
    intros Hw u Hu. inversion Hw; subst. rewrite trbw_thunk in Hu.
    destruct (trbws e) as [us|] eqn:E; [|discriminate]. injection Hu as <-.
    apply Rc_dsubst; [exact (IH ltac:(assumption) us ltac:(first [reflexivity|assumption]))|exact (tdecs_closed _ _ Hd)|rewrite <- (tdecs_length _ _ Hd); exact Hc].
  - (* global thunk *) intros g p e th. split; [|exact I]. intros _ u Hu. rewrite trbw_gthunk in Hu.
    injection Hu as <-. apply Rc_refl. reflexivity.
  - (* block *) intros r np bt prho fs es ts Hd IH Hc Hdf IHf. split; [|exact I].
    intros Hw u Hu. inversion Hw; subst. rewrite trbw_blk in Hu.
    destruct (trbws prho) as [esU|] eqn:E; [|discriminate]. destruct (trbws fs) as [us|] eqn:Ef; [|discriminate].
    injection Hu as <-. apply Rc_mkIApps; [apply Rc_refl; reflexivity|]. apply Forall2_app; [|exact (IHf ltac:(assumption) us ltac:(first [reflexivity|assumption]))].
    apply Forall2_map_same. intros p Hp. rewrite forallb_forall in Hc.
    apply Rc_dsubst; [exact (IH ltac:(assumption) esU ltac:(first [reflexivity|assumption]))|exact (tdecs_closed _ _ Hd)|].
    rewrite <- (tdecs_length _ _ Hd). apply Hc, Hp.
  - (* prod *) intros na vA vB tA na' A' B' _ [IHA _] _ [IHB _]. split; [|exact I].
    intros Hw u Hu. inversion Hw as [| | | | |? ? t rho HwA HwB|]; subst. rewrite trbw_prod in Hu.
    destruct (trbw vA) as [uA|] eqn:EA; [|discriminate]. destruct (trbw (Tclos t rho)) as [uB|] eqn:EB; [|discriminate].
    destruct (IHA HwA uA ltac:(first [reflexivity|assumption])) as [HcA HrA]. destruct (IHB HwB uB ltac:(first [reflexivity|assumption])) as [HcB HrB].
    destruct (ired_lam_inv _ _ _ _ _ _ _ HrB) as (A2 & B2 & -> & _ & HrB'). injection Hu as <-.
    split.
    + cbn in HcB |- *. apply andb_prop in HcB as [_ HcB]. rewrite HcA, HcB. reflexivity.
    + apply ired_prod; assumption.
  - (* accu *) intros a args ta ts _ IHa _ IHs. split; [|exact I].
    intros Hw u Hu. inversion Hw; subst. rewrite trbw_accu in Hu.
    destruct (trbw_atom a) as [ua|] eqn:Ea; [|discriminate]. destruct (trbws args) as [us|] eqn:Es; [|discriminate].
    injection Hu as <-. apply Rc_mkIApps; [exact (IHa ltac:(assumption) ua ltac:(first [reflexivity|assumption]))|exact (IHs ltac:(assumption) us ltac:(first [reflexivity|assumption]))].
  - (* id *) intros g _ u Hu. injection Hu as <-. apply Rc_refl. reflexivity.
  - (* ctor *) intros r _ u Hu. injection Hu as <-. apply Rc_refl. reflexivity.
  - (* clos *) intros v t _ [IH _] Hw u Hu. inversion Hw; subst. exact (IH ltac:(assumption) u Hu).
  - (* let *) intros na d A b rho es Hd IH Hc Hw u Hu. inversion Hw; subst. rewrite trbw_alet in Hu.
    destruct (trbws rho) as [us|] eqn:E; [|discriminate]. injection Hu as <-.
    apply Rc_dsubst; [exact (IH ltac:(assumption) us ltac:(first [reflexivity|assumption]))|exact (tdecs_closed _ _ Hd)|rewrite <- (tdecs_length _ _ Hd); exact Hc].
  - (* fix *) intros r fp tr tfp _ [IHr _] _ [_ IHfp] Hw u Hu.
    inversion Hw as [| | | |? mfix rho i args d Hwr Hwf Hwa _ _ _| | |]; subst. rewrite trbw_afix in Hu.
    destruct (trbw r) as [ur|] eqn:Er; [|discriminate].
    destruct (trbw (Tfix mfix rho i)) as [uf|] eqn:Ef; [|discriminate].
    destruct (trbws args) as [us|] eqn:Ea; [|discriminate]. injection Hu as <-.
    destruct (IHr Hwr ur ltac:(first [reflexivity|assumption])) as [Hc1 Hr1]. destruct (IHfp uf us Hwf Hwa ltac:(first [reflexivity|assumption]) ltac:(first [reflexivity|assumption])) as [Hc2 Hr2].
    split; [cbn; rewrite Hc1, Hc2; reflexivity|apply ired_app; assumption].
  - (* proj *) intros p v t _ [IH _] Hw u Hu. inversion Hw; subst. cbn [trbw_atom] in Hu.
    destruct (trbw v) as [uv|] eqn:E; [|discriminate]. injection Hu as <-.
    destruct (IH ltac:(assumption) uv ltac:(first [reflexivity|assumption])) as [Hc Hr]. split; [exact Hc|apply ired_proj; exact Hr].
  - (* switch *) intros ci pars pr v brs rho tv es _ [IHv _] Hd IH Hc Hw u Hu. inversion Hw; subst.
    rewrite trbw_aswitch in Hu. destruct (trbw v) as [uv|] eqn:Ev; [|discriminate].
    destruct (trbws rho) as [us|] eqn:E; [|discriminate]. injection Hu as <-.
    destruct (IHv ltac:(assumption) uv ltac:(first [reflexivity|assumption])) as [Hcv Hrv]. pose proof (IH ltac:(assumption) us ltac:(first [reflexivity|assumption])) as Hes.
    split.
    + apply switch_term_closed; [exact (Forall2_Rc_closed _ _ Hes)| |exact Hcv].
      rewrite <- (Forall2_length Hes), <- (tdecs_length _ _ Hd). exact Hc.
    + unfold switch_term. apply ired_case_parts.
      * apply Forall2_map_same. intros x _. apply ired_dsubst. exact (Forall2_Rc_ired _ _ Hes).
      * apply ired_dsubst. exact (Forall2_Rc_ired _ _ Hes).
      * exact Hrv.
      * unfold dbrs. apply Forall2_map_same. intros x _. split; [reflexivity|]. apply ired_dsubst. exact (Forall2_Rc_ired _ _ Hes).
  - (* app *) intros v t _ [IH _] Hw u Hu. inversion Hw; subst. exact (IH ltac:(assumption) u Hu).
  - (* nil *) intros _ us Hu. injection Hu as <-. constructor.
  - (* cons *) intros v vs t ts _ [IH _] _ IHs Hw us Hu. inversion Hw; subst. rewrite trbws_cons in Hu.
    destruct (trbw v) as [u|] eqn:E; [|discriminate]. destruct (trbws vs) as [us'|] eqn:Es; [|discriminate].
    injection Hu as <-. constructor; [exact (IH ltac:(assumption) u ltac:(first [reflexivity|assumption]))|exact (IHs ltac:(assumption) us' ltac:(first [reflexivity|assumption]))].
Qed.

(** WP-D3: the readback of a well-formed value is a closed reduct of every
    decoding of the value (WP-B1 review's statement, with closedness). *)
Theorem trbw_sound : forall v T u, twf F dA Ft mr glob v -> tdec v T -> trbw v = Some u ->
  ired (mr_rd mr) glob F T u /\ iclosed 0 u = true.
Proof.
  intros v T u Hw Hd Hu. destruct (proj1 (proj1 trbw_sound_mut v T Hd) Hw u Hu) as [Hc Hr]. split; assumption.
Qed.

End Sound.

(** ** 5. Head normality on the IL

    [ihnf]: the shapes the readback produces from a forced value, each a
    weak-head normal form of the calculus ([ihnf_redex_head]); the
    neutral spines record their stuck position: a fixpoint short of its
    recursive argument, blocked on an irrelevant one, or stuck on a
    head-normal non-constructor; a projection or match on a head-normal
    scrutinee on which its rule does not fire. *)

Section Hnf.
Variables (rd : readings) (F : flags).

Inductive ihnf : il -> Prop :=
| ihn_lam na A b : ihnf (Ilam na A b)
| ihn_prod na A B args : ihnf (mkIApps (Iprod na A B) args)
| ihn_ctor r args : ihnf (mkIApps (Ictor r) args)
| ihn_atom g args : f_delta F g = false -> ihnf (mkIApps (Iatom g) args)
| ihn_fix_short mfix i d args :
    nth_error mfix i = Some d -> length args <= fd_rarg d -> ihnf (mkIApps (Ifix mfix i) args)
| ihn_fix_irrel mfix i d args :
    nth_error mfix i = Some d -> fd_rel_ok d = false -> fd_rarg d < length args -> ihnf (mkIApps (Ifix mfix i) args)
| ihn_fix_stuck mfix i d args a :
    nth_error mfix i = Some d -> nth_error args (fd_rarg d) = Some a -> ihnf a -> iis_ctor_app a = false ->
    ihnf (mkIApps (Ifix mfix i) args)
| ihn_proj p c args : ihnf c -> redex_head rd F (Iproj p c) = false -> ihnf (mkIApps (Iproj p c) args)
| ihn_case ci pars pr c brs args :
    ihnf c -> redex_head rd F (Icase ci pars pr c brs) = false -> ihnf (mkIApps (Icase ci pars pr c brs) args).

Lemma mkIApps_cons_app : forall h x l, exists f b, mkIApps h (x :: l) = Iapp f b.
Proof.
  intros h x l. destruct l as [|y l] using rev_ind; [cbn; eauto|].
  rewrite app_comm_cons, mkIApps_snoc. eauto.
Qed.

Lemma redex_head_spine : forall h args, (forall f a, h <> Iapp f a) -> args <> [] ->
  redex_head rd F (mkIApps h args) =
  (match h, args with Ilam _ _ _, [_] => f_beta F | _, _ => false end) ||
  match h with
  | Ifix mfix i =>
      f_fix F && fix_rel_ok mfix i && match iunfold_fix mfix i with Some (narg, _) => iis_constructor narg args | None => false end
  | _ => false
  end.
Proof.
  intros h args Hh Hne. destruct args as [|a0 args0] using rev_ind; [contradiction|clear IHargs0].
  rewrite mkIApps_snoc. cbn [redex_head]. rewrite <- mkIApps_snoc, spine_mkIApps_head by exact Hh.
  f_equal. destruct args0 as [|x l].
  - destruct h; reflexivity.
  - destruct (mkIApps_cons_app h x l) as (f & b & E). rewrite E.
    destruct l; cbn [app]; destruct h; reflexivity.
Qed.

Theorem ihnf_redex_head : forall u, ihnf u -> redex_head rd F u = false.
Proof.
  intros u H. destruct H.
  - reflexivity.
  - destruct args as [|a args]; [reflexivity|]. rewrite redex_head_spine by (discriminate || congruence). reflexivity.
  - destruct args as [|a args]; [reflexivity|]. rewrite redex_head_spine by (discriminate || congruence). reflexivity.
  - destruct args as [|a args]; [exact H|]. rewrite redex_head_spine by (discriminate || congruence). reflexivity.
  - destruct args as [|a args]; [reflexivity|]. rewrite redex_head_spine by (discriminate || congruence). cbn [orb].
    unfold iunfold_fix. rewrite H. unfold iis_constructor. rewrite (proj2 (nth_error_None _ _) H0).
    rewrite !Bool.andb_false_r. reflexivity.
  - destruct args as [|a args]; [cbn in H1; lia|]. rewrite redex_head_spine by (discriminate || congruence). cbn [orb].
    unfold fix_rel_ok. rewrite H, H0, Bool.andb_false_r. reflexivity.
  - destruct args as [|b args]; [destruct (fd_rarg d); discriminate|].
    rewrite redex_head_spine by (discriminate || congruence). cbn [orb].
    unfold iunfold_fix. rewrite H. unfold iis_constructor. rewrite H0, H2. rewrite !Bool.andb_false_r. reflexivity.
  - destruct args as [|a args]; [exact H0|]. rewrite redex_head_spine by (discriminate || congruence). reflexivity.
  - destruct args as [|a args]; [exact H0|]. rewrite redex_head_spine by (discriminate || congruence). reflexivity.
Qed.

End Hnf.

(** *** The readback of a forced value is head normal *)

Scheme tvalue_ind2 := Induction for tvalue Sort Prop
  with tatom_ind2 := Induction for tatom Sort Prop.
Combined Scheme tvalue_mutind from tvalue_ind2, tatom_ind2.

Lemma itele_ok_binder : forall t k, itele_ok k t = true -> itele_binder k t <> None.
Proof.
  induction t; intros k H; cbn [itele_ok itele_binder] in *; try discriminate; auto.
  destruct k; [discriminate|auto].
Qed.

Lemma fst_spine_acc : forall t acc acc', fst (spine_acc t acc) = fst (spine_acc t acc').
Proof. induction t; intros; cbn; auto. Qed.

Lemma iis_ctor_app_mkIApps_gen : forall t xs, iis_ctor_app (mkIApps t xs) = iis_ctor_app t.
Proof.
  intros t xs. revert t. induction xs as [|x xs IH]; intros t; [reflexivity|]. cbn [mkIApps]. rewrite IH.
  unfold iis_ctor_app, spine. cbn [spine_acc]. rewrite (fst_spine_acc t [x] []). reflexivity.
Qed.

Lemma iis_ctor_app_head : forall h, (forall f a, h <> Iapp f a) -> iis_ctor_app h = match h with Ictor _ => true | _ => false end.
Proof. intros h Hh. destruct h; try reflexivity. exfalso; eapply Hh; reflexivity. Qed.

Lemma drop_lams_lam : forall n t, n < tnest_arity t -> exists na A b, drop_lams n t = Ilam na A b.
Proof.
  induction n as [|n IH]; intros t H; destruct t as [| | |na A b| | | | | | | |]; cbn in H; try lia.
  - exists na, A, b. reflexivity.
  - cbn [drop_lams]. apply IH. lia.
Qed.

Lemma fix_dec_nth : forall es mfix i d, nth_error mfix i = Some d ->
  exists d', nth_error (ILStepCalc.fix_dec es mfix) i = Some d' /\ fd_rarg d' = fd_rarg d /\
    (fd_tele_ok d = true -> fd_rel_ok d' = fd_rel_ok d).
Proof.
  intros es mfix i d E. unfold ILStepCalc.fix_dec. rewrite nth_error_map, E.
  destruct d as [[[na ty] ra] b]. eexists; split; [reflexivity|]. split; [reflexivity|].
  intros Ht. apply fd_rel_ok_dsubst_eq. apply itele_ok_binder. exact Ht.
Qed.

Lemma fix_tele_nth : forall mfix i d, ifix_ok (Ifix mfix i) = true -> nth_error mfix i = Some d -> fd_tele_ok d = true.
Proof.
  intros mfix i d H E. cbn [ifix_ok] in H. unfold fix_hdr_ok in H.
  apply andb_prop in H as [H _]. apply andb_prop in H as [_ H]. rewrite forallb_forall in H.
  apply H. eapply nth_error_In; eassumption.
Qed.

Lemma iassum_dctx : forall ctx, iassum (dctx ctx) = iassum ctx.
Proof. induction ctx as [|[na [b|]] ctx IH]; cbn; auto. Qed.

Lemma ctor_redex_not_ctor : forall t k, iis_ctor_app t = false ->
  (let '(h, args) := spine t in ctor_redex h k args) = false.
Proof.
  intros t k H. unfold iis_ctor_app in H. destruct (spine t) as [h args]. cbn in H.
  destruct h; try reflexivity. discriminate.
Qed.

Section HnfRb.
(** WP-V6a (G-mix): the invariant at the machine flags [F] with the
    blocked atoms [dA]; the normal form at any [F'] with [F]'s ι and
    projections whose δ atoms are not blocked ([HdA']).  The evaluator's
    instantiation is [F' = F], [dA = f_delta F]; a δ-off reading of a
    mixed value ([dA = fun _ => false]) is at [F' = nodelta F]. *)
Variables (F F' : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).
Hypotheses (Hbeta : f_beta F = true) (Hzeta : f_zeta F = true) (Hfix : f_fix F = true).
Hypotheses (HdA' : forall g, dA g = false -> f_delta F' g = false) (Hiota' : f_iota F' = f_iota F)
  (Hproj' : forall p, f_proj F' p = f_proj F p).
Local Notation TW := (twf F dA Ft mr glob).
Local Notation TWA := (twf_atom F dA Ft mr glob).
Local Notation rd := (mr_rd mr).

Definition HV (v : tvalue) : Prop :=
  TW v -> is_thunk v = false -> forall u, trbw v = Some u ->
  ihnf rd F' u /\ (tis_ctor v = false -> iis_ctor_app u = false) /\
  (tis_ctor v = true -> exists xs, u = mkIApps (Ictor (tctor_r v)) xs /\ length xs = tctor_n v).

Definition HA (a : tatom) : Prop :=
  match a with
  | TActor _ => True
  | _ => TWA a -> forall args us ua, trbws args = Some us -> trbw_atom a = Some ua ->
          ihnf rd F' (mkIApps ua us) /\ iis_ctor_app (mkIApps ua us) = false
  end.

Lemma trbw_hnf_mut : (forall v, HV v) /\ (forall a, HA a).
Proof.
  apply tvalue_mutind.
  - (* clos *) intros t rho Hw _ u Hu. inversion Hw as [? ? _ _ _ Hl| | | | | |]; subst.
    rewrite trbw_clos in Hu. destruct (trbws rho) as [es|]; [|discriminate]. injection Hu as <-.
    destruct t; try discriminate. split; [apply ihn_lam|]. split; [reflexivity|discriminate].
  - (* pap *) intros f _ args skip Hw _ u Hu. inversion Hw as [|? ? ? Hwf Hwa Hpap| | | | |]; subst.
    rewrite trbw_pap in Hu. destruct (trbws args) as [us|] eqn:Ea; [|discriminate].
    cut (ihnf rd F' u /\ iis_ctor_app u = false).
    { intros [H1 H2]. split; [exact H1|split; [intros _; exact H2|discriminate]]. }
    destruct f as [t rho| | mfix rho i| | | | |]; cbn [pap_ok] in Hpap; try contradiction.
    + destruct Hpap as (-> & _ & Hlt). destruct (trbws rho) as [es|]; [|discriminate].
      rewrite (proj2 (Nat.ltb_lt _ _) Hlt) in Hu. injection Hu as <-.
      destruct (drop_lams_lam _ _ Hlt) as (na & A & b & ->). split; [apply ihn_lam|reflexivity].
    + destruct Hpap as (d & Ed & Hpap). inversion Hwf as [| |? ? ? _ _ Hfo| | | |]; subst.
      destruct skip.
      * destruct Hpap as (_ & _ & _ & (a & Ena & _) & Hlt).
        destruct (trbws rho) as [es|]; [|discriminate]. rewrite Ed in Hu.
        assert (Hra : fd_rarg d < length args) by (apply nth_error_Some; congruence).
        rewrite (proj2 (Nat.ltb_lt _ _) Hra), (proj2 (Nat.ltb_lt _ _) Hlt) in Hu. cbn in Hu. injection Hu as <-.
        destruct (drop_lams_lam _ _ Hlt) as (na & A & b & ->). split; [apply ihn_lam|reflexivity].
      * rewrite trbw_fix in Hu. destruct (trbws rho) as [es|]; [|discriminate]. injection Hu as <-.
        rewrite ILStepCalc.dsubst_fix. destruct (fix_dec_nth es _ _ _ Ed) as (d' & Ed' & Er & _).
        split; [|rewrite iis_ctor_app_mkIApps_gen; reflexivity].
        eapply ihn_fix_short; [exact Ed'|]. rewrite Er, (trbws_length _ _ Ea). exact Hpap.
  - (* fix *) intros mfix rho i Hw _ u Hu. inversion Hw as [| |? ? ? _ _ Hfo| | | |]; subst.
    rewrite trbw_fix in Hu. destruct (trbws rho) as [es|]; [|discriminate]. injection Hu as <-.
    rewrite ILStepCalc.dsubst_fix.
    assert (Hi : exists d, nth_error mfix i = Some d).
    { cbn [ifix_ok] in Hfo. unfold fix_hdr_ok in Hfo. apply andb_prop in Hfo as [Hfo _]. apply andb_prop in Hfo as [Hfo _].
      apply Nat.ltb_lt in Hfo. destruct (nth_error mfix i) eqn:E; [eauto|]. apply nth_error_None in E. lia. }
    destruct Hi as (d & Ed). destruct (fix_dec_nth es _ _ _ Ed) as (d' & Ed' & _ & _).
    split; [apply (ihn_fix_short _ _ _ _ d' []); [exact Ed'|cbn; lia]|]. split; [reflexivity|discriminate].
  - (* thunk *) intros p th _ Ht. discriminate.
  - (* block *) intros r np bt prho fs Hw _ u Hu. inversion Hw as [| | | |? ? ? ? ? _ _ Hlp _ _ _ _| |]; subst.
    rewrite trbw_blk in Hu. destruct (trbws prho) as [es|]; [|discriminate].
    destruct (trbws fs) as [ts|] eqn:Ef; [|discriminate]. injection Hu as <-.
    split; [apply ihn_ctor|]. split; [discriminate|]. intros _. eexists; split; [reflexivity|].
    cbn [tctor_n]. rewrite length_app, length_map, Hlp, (trbws_length _ _ Ef). reflexivity.
  - (* prod *) intros na vA _ vB _ Hw _ u Hu. rewrite trbw_prod in Hu.
    destruct (trbw vA); [|discriminate]. destruct (trbw vB) as [[]|]; try discriminate. injection Hu as <-.
    split; [apply (ihn_prod _ _ _ _ _ [])|]. split; [reflexivity|discriminate].
  - (* accu *) intros a IHa args Hw _ u Hu. inversion Hw as [| | | | | |? ? Hwa Hwargs]; subst.
    rewrite trbw_accu in Hu. destruct (trbw_atom a) as [ua|] eqn:Eua; [|discriminate].
    destruct (trbws args) as [us|] eqn:Es; [|discriminate]. injection Hu as <-.
    destruct a as [g|r|v|na d A b rho|r fp|p v|ci pars pr v brs rho|v];
      try (destruct (IHa Hwa args us ua Es Eua) as [H1 H2]; split; [exact H1|split; [intros _; exact H2|discriminate]]).
    cbn in Eua. injection Eua as <-. split; [apply ihn_ctor|]. split; [discriminate|].
    intros _. eexists; split; [reflexivity|]. cbn. exact (trbws_length _ _ Es).
  - (* bot *) intros _ _ u Hu. discriminate.
  - (* id *) intros g Hw args us ua Es Hu. cbn in Hu. injection Hu as <-. inversion Hw; subst.
    split; [apply ihn_atom; apply HdA'; assumption|]. rewrite iis_ctor_app_mkIApps_gen. reflexivity.
  - (* ctor *) intros; exact I.
  - (* clos *) intros v _ Hw. inversion Hw. congruence.
  - (* let *) intros na d A b rho Hw. inversion Hw. congruence.
  - (* fix *) intros r IHr fp _ Hw args us ua Es Hu.
    inversion Hw as [| | | |? mfix rho i args' d Hwr Hwf Hwa' Ed Hlen Hrel| | |]; subst.
    rewrite trbw_afix in Hu. destruct (trbw r) as [ur|] eqn:Er; [|discriminate].
    rewrite trbw_fix in Hu. destruct (trbws rho) as [es|]; [|discriminate].
    destruct (trbws args') as [us'|] eqn:Ea'; [|discriminate]. cbn -[dsubst] in Hu. injection Hu as <-.
    inversion Hwf as [| |? ? ? _ _ Hfo| | | |]; subst.
    rewrite ILStepCalc.dsubst_fix.
    replace (mkIApps (Iapp (mkIApps (Ifix (ILStepCalc.fix_dec es mfix) i) us') ur) us)
      with (mkIApps (Ifix (ILStepCalc.fix_dec es mfix) i) (us' ++ ur :: us))
      by (rewrite mkIApps_app; reflexivity).
    split; [|rewrite iis_ctor_app_mkIApps_gen; reflexivity].
    destruct (fix_dec_nth es _ _ _ Ed) as (d' & Ed' & Era & Erel).
    pose proof (Erel (fix_tele_nth _ _ _ Hfo Ed)) as Erel'.
    assert (Hlu : length us' = fd_rarg d) by (rewrite (trbws_length _ _ Ea'); exact Hlen).
    destruct (fd_rel_ok d) eqn:Hr.
    + destruct (Hrel Hfix eq_refl) as [Hnc Hnt].
      destruct (IHr Hwr Hnt ur Er) as (Hh & Hnc' & _).
      eapply ihn_fix_stuck; [exact Ed'| |exact Hh|exact (Hnc' Hnc)].
      rewrite Era, <- Hlu, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
    + eapply ihn_fix_irrel; [exact Ed'|congruence|]. rewrite Era, length_app. cbn. lia.
  - (* proj *) intros p v IHv Hw args us ua Es Hu.
    inversion Hw as [| | | | |? ? Hwv Hnt Hpf| |]; subst. cbn [trbw_atom] in Hu.
    destruct (trbw v) as [uv|] eqn:Ev; [|discriminate]. injection Hu as <-.
    split; [|rewrite iis_ctor_app_mkIApps_gen; reflexivity].
    destruct (IHv Hwv Hnt uv Ev) as (Hh & Hnc & Hc). apply ihn_proj; [exact Hh|].
    cbn [redex_head]. destruct (tis_ctor v) eqn:Ec.
    + destruct (Hc eq_refl) as (xs & -> & Hl). rewrite spine_mkIApps_head by discriminate. cbn [ctor_redex].
      unfold proj_fires in Hpf. rewrite Ec in Hpf. cbn in Hpf.
      rewrite Hproj'. destruct (f_proj F p); [|reflexivity]. cbn.
      destruct (gidx_eqb (cr_ind _ _) _), (Nat.eqb (cr_c _ _) 0); cbn in *; try reflexivity.
      rewrite (proj2 (nth_error_None _ _)); [reflexivity|]. specialize (Hpf eq_refl). unfold ILLazyMachine.trd in Hpf. lia.
    + rewrite ctor_redex_not_ctor by exact (Hnc eq_refl). apply Bool.andb_false_r.
  - (* switch *) intros ci pars pr v IHv brs rho Hw args us ua Es Hu.
    inversion Hw as [| | | | | |? ? ? ? ? ? Hwv Hnt Hio _ _ _|]; subst. rewrite trbw_aswitch in Hu.
    destruct (trbw v) as [uv|] eqn:Ev; [|discriminate]. destruct (trbws rho) as [es|]; [|discriminate].
    injection Hu as <-. split; [|unfold switch_term; rewrite iis_ctor_app_mkIApps_gen; reflexivity].
    destruct (IHv Hwv Hnt uv Ev) as (Hh & Hnc & Hc). unfold switch_term. apply ihn_case; [exact Hh|].
    cbn [redex_head]. destruct (tis_ctor v) eqn:Ec.
    + destruct (Hc eq_refl) as (xs & -> & Hl). rewrite spine_mkIApps_head by discriminate. cbn [ctor_redex].
      rewrite iota_br_eq in Hio. rewrite Ec in Hio. unfold ILLazyMachine.trd in Hio.
      rewrite Hiota'. destruct (f_iota F); [|reflexivity]. cbn in Hio |- *.
      destruct (gidx_eqb (cr_ind _ _) _); [|reflexivity]. cbn.
      unfold dbrs. rewrite nth_error_map. destruct (nth_error brs _) as [br|]; [|reflexivity]. cbn.
      rewrite iassum_dctx, Hl. destruct (Nat.eqb _ _); [discriminate|reflexivity].
    + rewrite ctor_redex_not_ctor by exact (Hnc eq_refl). apply Bool.andb_false_r.
  - (* app *) intros v _ Hw args us ua Es Hu. inversion Hw as [| | | | | | |? ? ? Hwp]; subst. cbn [trbw_atom] in Hu.
    rewrite trbw_prod in Hu. destruct (trbw vA); [|discriminate]. destruct (trbw vB) as [[]|]; try discriminate.
    injection Hu as <-. split; [apply ihn_prod|]. rewrite iis_ctor_app_mkIApps_gen. reflexivity.
Qed.

(** WP-D3: the readback of a forced well-formed value is a weak-head
    normal form of the calculus ([ihnf]; hence [redex_head = false]). *)
Theorem trbw_hnf : forall v u, twf F dA Ft mr glob v -> is_thunk v = false -> trbw v = Some u -> ihnf (mr_rd mr) F' u.
Proof. intros v u Hw Ht Hu. exact (proj1 (proj1 trbw_hnf_mut v Hw Ht u Hu)). Qed.

Corollary trbw_head_normal : forall v u, twf F dA Ft mr glob v -> is_thunk v = false -> trbw v = Some u ->
  redex_head (mr_rd mr) F' u = false.
Proof. intros. apply ihnf_redex_head. eapply trbw_hnf; eassumption. Qed.

(** The relevant-but-stuck case's lemma (WP-A2 review). *)
Corollary trbw_not_ctor : forall r ur, twf F dA Ft mr glob r -> tis_ctor r = false -> is_thunk r = false ->
  trbw r = Some ur -> iis_ctor_app ur = false.
Proof. intros r ur Hw Hc Ht Hu. exact (proj1 (proj2 (proj1 trbw_hnf_mut r Hw Ht ur Hu)) Hc). Qed.

End HnfRb.
