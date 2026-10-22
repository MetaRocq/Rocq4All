(* Distributed under the terms of the MIT license. *)
(** * ValueIdem.v — [whnf_idem] for the eager instance without [spec_env]

    [ValueWhnf.whnfc_idem] takes [spec_env] (through [whnfc_holds]) only
    to know that the value after a cofixpoint step is not a thunk.  Here
    the same is read off the well-formedness alone ([twf], part of
    [vholds]): the readback of a well-formed value is closed and has its
    fixpoint headers in order ([trbw_ok]), [credex] keeps both
    ([credex_ok]), so the step's code is scoped and its forcing is
    [Tbot] or a well-formed non-thunk ([ILLazySound.whnf_sound]). *)


From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontOk LazyReflect LazyReadback LazyReadbackFacts LazyReadbackTrans
  LazyFrontFacts LazyFrontEnv LazyFrontTotal LazyEngineProofs LazyEngine ValueDepth.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization ValueRep ValueOrigin
  Red1aMeta ValueCofix ValueInstance ValueOps.
From MetaRocq.Lazy Require ValueView.

Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.Lazy Require Import ValueWhnf.

Import ListNotations.
Open Scope bool_scope.

(** ** 1. Fixpoint headers under substitution and [strip] *)

Section IL.
Import IL.

Definition rok (u : il) : Prop := iclosed 0 u = true /\ ifix_ok u = true.

Lemma itele_ok_strip : forall t k, itele_ok k t = true -> itele_ok k (strip t) = true.
Proof.
  induction t; intros k H; cbn [itele_ok strip] in H |- *; try discriminate; auto.
  destruct k; [reflexivity|auto].
Qed.

Lemma itele_ok_isubst : forall t s j k, itele_ok k t = true -> itele_ok k (isubst s j t) = true.
Proof.
  induction t; intros s j k H; cbn [itele_ok isubst] in H |- *; try discriminate; auto.
  destruct k; [reflexivity|auto].
Qed.

Lemma ifix_ok_strip : forall t, ifix_ok t = true -> ifix_ok (strip t) = true.
Proof.
  induction t using il_ind'; intros Ht; cbn [ifix_ok strip] in Ht |- *; rewrite ?Bool.andb_true_iff in Ht |- *;
    try tauto; auto.
  - rename H into Hp, H0 into Hb. destruct Ht as [[[Hpa Hpr] Hc] Hbr]. split; [split; [split|]|]; auto.
    + rewrite forallb_map. rewrite forallb_forall in Hpa |- *. rewrite Forall_forall in Hp. auto.
    + rewrite forallb_map. rewrite forallb_forall in Hbr |- *. rewrite Forall_forall in Hb. intros [ctx b] Hx.
      specialize (Hbr _ Hx). specialize (Hb _ Hx). cbn in Hbr, Hb |- *. apply andb_prop in Hbr as [H1 H2].
      destruct Hb as [Hc1 Hc2]. rewrite (Hc2 H2), Bool.andb_true_r. rewrite forallb_map.
      rewrite forallb_forall in H1 |- *. rewrite Forall_forall in Hc1. intros [na [d|]] Hd; [|reflexivity].
      specialize (H1 _ Hd). specialize (Hc1 _ Hd). cbn in *. auto.
  - rename H into Hm. destruct Ht as [Hh Hm']. unfold fix_hdr_ok in Hh |- *. rewrite !Bool.andb_true_iff in Hh |- *.
    rewrite length_map. destruct Hh as [Hi Ht]. split; [split; [exact Hi|]|].
    + rewrite forallb_map. rewrite forallb_forall in Ht |- *. intros [[[na ty] ra] b] Hd. specialize (Ht _ Hd).
      unfold fd_tele_ok in *. cbn in *. apply itele_ok_strip. exact Ht.
    + rewrite forallb_map. rewrite forallb_forall in Hm' |- *. rewrite Forall_forall in Hm.
      intros [[[na ty] ra] b] Hd. specialize (Hm' _ Hd). specialize (Hm _ Hd). cbn in *.
      apply andb_prop in Hm' as [H1 H2]. destruct Hm as [Hm1 Hm2]. rewrite Hm1, Hm2; auto.
Qed.

Lemma ifix_ok_isubst : forall t s k, forallb ifix_ok s = true -> ifix_ok t = true -> ifix_ok (isubst s k t) = true.
Proof.
  induction t using il_ind'; intros s k Hs Ht; cbn [ifix_ok isubst] in Ht |- *; rewrite ?Bool.andb_true_iff in Ht |- *;
    try tauto; auto.
  - destruct (Nat.leb k n); [|reflexivity]. destruct (nth_error s (n - k)) eqn:E; [|reflexivity].
    rewrite forallb_forall in Hs. exact (Hs _ (nth_error_In _ _ E)).
  - destruct Ht as [H1 H2]. split; auto.
  - destruct Ht as [H1 H2]. split; auto.
  - destruct Ht as [[H1 H2] H3]. split; [split|]; auto.
  - destruct Ht as [H1 H2]. split; auto.
  - rename H into Hp, H0 into Hb. destruct Ht as [[[Hpa Hpr] Hc] Hbr]. split; [split; [split|]|]; auto.
    + rewrite forallb_map. rewrite forallb_forall in Hpa |- *. rewrite Forall_forall in Hp. auto.
    + rewrite forallb_map. rewrite forallb_forall in Hbr |- *. rewrite Forall_forall in Hb. intros [ctx b] Hx.
      specialize (Hbr _ Hx). specialize (Hb _ Hx). cbn in Hbr, Hb |- *. apply andb_prop in Hbr as [H1 H2].
      destruct Hb as [Hc1 Hc2]. rewrite H1, (Hc2 _ _ Hs H2). reflexivity.
  - rename H into Hm. destruct Ht as [Hh Hm']. unfold fix_hdr_ok in Hh |- *. rewrite !Bool.andb_true_iff in Hh |- *.
    rewrite length_map. destruct Hh as [Hi Ht]. split; [split; [exact Hi|]|].
    + rewrite forallb_map. rewrite forallb_forall in Ht |- *. intros [[[na ty] ra] b] Hd. specialize (Ht _ Hd).
      unfold fd_tele_ok in *. cbn in *. apply itele_ok_isubst. exact Ht.
    + rewrite forallb_map. rewrite forallb_forall in Hm' |- *. rewrite Forall_forall in Hm.
      intros [[[na ty] ra] b] Hd. specialize (Hm' _ Hd). specialize (Hm _ Hd). cbn in *.
      apply andb_prop in Hm' as [H1 H2]. destruct Hm as [Hm1 Hm2]. rewrite Hm1, Hm2; auto.
Qed.

Lemma ifix_ok_dsubst es k t : forallb ifix_ok es = true -> ifix_ok t = true -> ifix_ok (ILDecode.dsubst es k t) = true.
Proof. intros H1 H2. unfold ILDecode.dsubst. apply ifix_ok_isubst; [exact H1|]. apply ifix_ok_strip. exact H2. Qed.

Lemma rok_dsubst es t : Forall rok es -> iclosed (length es) t = true -> ifix_ok t = true -> rok (ILDecode.dsubst es 0 t).
Proof.
  intros H Hc Hf. assert (Hc' : forallb (iclosed 0) es = true /\ forallb ifix_ok es = true).
  { rewrite !forallb_forall. rewrite Forall_forall in H. split; intros x Hx; apply (H x Hx). }
  split.
  - apply ILDecode.dsubst_closed; [apply Hc'|]. rewrite Nat.add_0_r. exact Hc.
  - apply ifix_ok_dsubst; [apply Hc'|exact Hf].
Qed.

Lemma rok_mkIApps f args : rok f -> Forall rok args -> rok (mkIApps f args).
Proof.
  intros [H1 H2] H. unfold rok. rewrite iclosed_mkIApps, LazyFrontTotal.ifix_ok_mkIApps, H1, H2. cbn.
  rewrite !forallb_forall. rewrite Forall_forall in H. split; intros x Hx; apply (H x Hx).
Qed.

Lemma ifix_ok_drop_lams : forall n t, ifix_ok t = true -> ifix_ok (LazyReadback.drop_lams n t) = true.
Proof.
  induction n; intros t H; [exact H|]. destruct t; cbn [LazyReadback.drop_lams]; try exact H.
  cbn [ifix_ok] in H. apply andb_prop in H as [_ H]. auto.
Qed.

End IL.

(** ** 2. The readback of a well-formed value is scoped *)

Section Readback.
Import IL ILLazyMachine LazyReadback LazyReadbackFacts.
Variables (F : ILRed.flags) (mr : ILMachine.mreadings) (glob : GIdx.gidx -> il).
Local Notation TW := (ILLazyInv.twf F (ILRed.f_delta F) F mr glob).
Local Notation TWA := (ILLazyInv.twf_atom F (ILRed.f_delta F) F mr glob).

Definition PV (v : tvalue) : Prop := TW v -> forall u, trbw v = Some u -> rok u.
Definition PA (a : tatom) : Prop := TWA a -> forall u, trbw_atom a = Some u -> rok u.
Definition PL (vs : list tvalue) : Prop := Forall TW vs -> forall us, trbws vs = Some us -> Forall rok us.

Lemma PL_nil : PL [].
Proof. intros _ us E. injection E as <-. constructor. Qed.

Lemma PL_cons v vs : PV v -> PL vs -> PL (v :: vs).
Proof.
  intros Hv Hvs Hw us E. inversion Hw as [|? ? Hw1 Hw2]; subst. rewrite trbws_cons in E.
  destruct (trbw v) as [t|] eqn:Et; [|discriminate]. destruct (trbws vs) as [ts|] eqn:Ets; [|discriminate].
  injection E as <-. constructor; [exact (Hv Hw1 _ Et)|exact (Hvs Hw2 _ Ets)].
Qed.

Definition fenv (mfix : list (aname * il * nat * il)) (es : list il) : nat -> list il :=
  fix go (k : nat) : list il := match k with O => es | S k' => ILDecode.dsubst es 0 (Ifix mfix k') :: go k' end.

Lemma fix_env_dec_fenv mfix es : fix_env_dec mfix es = fenv mfix es (length mfix).
Proof. reflexivity. Qed.

Lemma fenv_ok mfix i es : Forall rok es -> iclosed (length es) (Ifix mfix i) = true -> ifix_ok (Ifix mfix i) = true ->
  forall k, (k <= length mfix)%nat -> Forall rok (fenv mfix es k) /\ length (fenv mfix es k) = (k + length es)%nat.
Proof.
  intros Hes Hc Hf. induction k as [|k IH]; intros Hk; [split; [exact Hes|reflexivity]|].
  change (fenv mfix es (S k)) with (ILDecode.dsubst es 0 (Ifix mfix k) :: fenv mfix es k).
  destruct IH as [IH1 IH2]; [lia|]. split; [|cbn [length]; rewrite IH2; reflexivity].
  constructor; [|exact IH1]. apply rok_dsubst; [exact Hes| |].
  - rewrite <- Hc. reflexivity.
  - apply (ILLazyInv.ifix_ok_fix_any _ i); [lia|exact Hf].
Qed.

Lemma rok_case_scr ci a b c c' brs : rok (Icase ci a b c brs) -> rok c' -> rok (Icase ci a b c' brs).
Proof. unfold rok. cbn [iclosed ifix_ok]. rewrite !Bool.andb_true_iff. tauto. Qed.

Lemma Forall_rok_rev_app ts es : Forall rok ts -> Forall rok es -> Forall rok (List.rev ts ++ es).
Proof. intros H1 H2. apply List.Forall_app. split; [apply Forall_rev; exact H1|exact H2]. Qed.

Local Ltac lst rec l :=
  pose proof ((fix L (l0 : list tvalue) : PL l0 :=
                 match l0 return PL l0 with [] => PL_nil | v0 :: l' => PL_cons v0 l' (rec v0) (L l') end) l).

Local Ltac gen_case := match goal with
  | Hu : context [trbw ?x] , Gen : forall tf, trbw ?x = Some tf -> _ |- _ =>
      destruct (trbw x) as [tf|] eqn:Etf; [|discriminate]; injection Hu as <-; apply Gen; reflexivity
  end.

Fixpoint trbw_ok (v : tvalue) {struct v} : PV v
with trbw_atom_ok (a : tatom) {struct a} : PA a.
Proof.
  - destruct v as [t rho|f args skip|mfix rho i|[[og p] e] th|r np bt prho fs|na vA vB|a args|].
    + lst trbw_ok rho. intros Hw u Hu. inversion Hw; subst. rewrite trbw_clos in Hu.
      destruct (trbws rho) as [es|] eqn:Ees; [|discriminate]. injection Hu as <-.
      apply rok_dsubst; [eauto|rewrite (trbws_length _ _ Ees); assumption|assumption].
    + pose proof (trbw_ok f) as IHf. lst trbw_ok args. rename H into HLa.
      intros Hw u Hu. inversion Hw as [| ? ? ? Hwf Hwa _| | | | |]; subst. rewrite trbw_pap in Hu.
      destruct (trbws args) as [ts|] eqn:Ets; [|discriminate]. pose proof (HLa Hwa _ Ets) as Hts.
      assert (Gen : forall tf, trbw f = Some tf -> rok (mkIApps tf ts)).
      { intros tf Etf. apply rok_mkIApps; [exact (IHf Hwf _ Etf)|exact Hts]. }
      destruct f as [t rho| |mfix rho i| | | | |]; destruct skip;
        try (gen_case).
      * lst trbw_ok rho. destruct (trbws rho) as [es|] eqn:Ees; [|discriminate].
        destruct (Nat.ltb_spec (length args) (tnest_arity t)) as [Hlt|_].
        -- injection Hu as <-. inversion Hwf; subst.
           apply rok_dsubst; [apply Forall_rok_rev_app; eauto| |apply ifix_ok_drop_lams; assumption].
           rewrite length_app, List.length_rev, (trbws_length _ _ Ets), (trbws_length _ _ Ees).
           apply iclosed_drop_lams; [lia|assumption].
        -- destruct (trbw _) as [tf|] eqn:Etf; [|discriminate]. injection Hu as <-. apply Gen; reflexivity.
      * lst trbw_ok rho. destruct (trbws rho) as [es|] eqn:Ees; [|discriminate].
        destruct (nth_error mfix i) as [d|] eqn:Ed;
          [|gen_case].
        destruct (Nat.ltb (fd_rarg d) (length args) && Nat.ltb (length args) (tnest_arity (fd_body d))) eqn:Ec;
          [|gen_case].
        injection Hu as <-. apply andb_prop in Ec as [_ Ec]. apply Nat.ltb_lt in Ec.
        inversion Hwf as [| |? ? ? Hrho Hc Hf| | | |]; subst.
        pose proof (H Hrho _ Ees) as Hes. rewrite <- (trbws_length _ _ Ees) in Hc.
        destruct (fenv_ok mfix i es Hes Hc Hf (length mfix) (le_n _)) as [Hf1 Hf2].
        rewrite fix_env_dec_fenv.
        apply rok_dsubst; [apply Forall_rok_rev_app; eauto| |].
        -- rewrite length_app, List.length_rev, (trbws_length _ _ Ets), Hf2.
           apply iclosed_drop_lams; [lia|]. exact (fix_body_closed _ _ _ _ _ Hc Ed).
        -- apply ifix_ok_drop_lams. exact (ILLazySound.fix_body_ok _ _ _ _ Hf Ed).
    + lst trbw_ok rho. intros Hw u Hu. inversion Hw; subst. rewrite trbw_fix in Hu.
      destruct (trbws rho) as [es|] eqn:Ees; [|discriminate]. injection Hu as <-.
      apply rok_dsubst; [eauto|rewrite (trbws_length _ _ Ees); assumption|assumption].
    + lst trbw_ok e. intros Hw u Hu. destruct og as [g|].
      * rewrite trbw_gthunk in Hu. injection Hu as <-. split; reflexivity.
      * inversion Hw as [| | |? ? ? ? He Hpe _| | |]; subst. destruct Hpe as [Hc Hf]. rewrite trbw_thunk in Hu.
        destruct (trbws e) as [es|] eqn:Ees; [|discriminate]. injection Hu as <-.
        apply rok_dsubst; [eauto|rewrite (trbws_length _ _ Ees); assumption|assumption].
    + lst trbw_ok prho. rename H into Hp. lst trbw_ok fs. rename H into Hfs.
      intros Hw u Hu. inversion Hw as [| | | |? ? ? ? ? Hwp Hwf _ Hpc Hpf _ _| |]; subst. rewrite trbw_blk in Hu.
      destruct (trbws prho) as [es|] eqn:Ees; [|discriminate]. destruct (trbws fs) as [ts|] eqn:Ets; [|discriminate].
      injection Hu as <-. apply rok_mkIApps; [split; reflexivity|]. apply List.Forall_app. split; [|eauto].
      apply Forall_map. apply Forall_forall. intros x Hx. rewrite forallb_forall in Hpc, Hpf.
      apply rok_dsubst; [eauto|rewrite (trbws_length _ _ Ees); auto|auto].
    + pose proof (trbw_ok vA) as IHA. pose proof (trbw_ok vB) as IHB. intros Hw u Hu.
      inversion Hw as [| | | | |? ? ? ? HA HB|]; subst. rewrite trbw_prod in Hu.
      destruct (trbw vA) as [tA|] eqn:EA; [|discriminate]. destruct (trbw (Tclos _ _)) as [tB|] eqn:EB; [|discriminate].
      destruct tB as [| | |na' A' B'| | | | | | | |]; try discriminate. injection Hu as <-.
      destruct (IHA HA _ EA) as [Ha1 Ha2]. destruct (IHB HB _ EB) as [Hb1 Hb2].
      unfold rok in *. cbn [iclosed ifix_ok] in *. rewrite Bool.andb_true_iff in *. rewrite Ha1, Ha2. tauto.
    + pose proof (trbw_atom_ok a) as IHa. lst trbw_ok args. intros Hw u Hu.
      inversion Hw as [| | | | | |? ? Ha Hargs]; subst. rewrite trbw_accu in Hu.
      destruct (trbw_atom a) as [ta|] eqn:Ea; [|discriminate]. destruct (trbws args) as [ts|] eqn:Ets; [|discriminate].
      injection Hu as <-. apply rok_mkIApps; eauto.
    + intros Hw. exfalso. exact (ILLazyInv.twf_not_bot _ _ _ _ _ Hw).
  - destruct a as [g|r|v|na d A b rho|r fp|p v|ci pars pr v brs rho|v].
    + intros _ u Hu. injection Hu as <-. split; reflexivity.
    + intros _ u Hu. injection Hu as <-. split; reflexivity.
    + pose proof (trbw_ok v) as IHv. intros Hw u Hu. inversion Hw; subst. exact (IHv ltac:(assumption) _ Hu).
    + lst trbw_ok rho. intros Hw u Hu. inversion Hw; subst. rewrite trbw_alet in Hu.
      destruct (trbws rho) as [es|] eqn:Ees; [|discriminate]. injection Hu as <-.
      apply rok_dsubst; [eauto|rewrite (trbws_length _ _ Ees); assumption|assumption].
    + pose proof (trbw_ok r) as IHr. destruct fp as [|f args skip| | | | | |];
        try (intros Hw; exfalso; inversion Hw; fail).
      pose proof (trbw_ok f) as IHf. lst trbw_ok args. rename H into HLa.
      intros Hw u Hu. inversion Hw as [| | | |? mfix rho i ? d Hr Hf Ha _ _ _| | |]; subst. rewrite trbw_afix in Hu.
      destruct (trbw r) as [tr|] eqn:Er; [|discriminate]. destruct (trbw (Tfix _ _ _)) as [tf|] eqn:Ef; [|discriminate].
      destruct (trbws args) as [ts|] eqn:Ets; [|discriminate]. injection Hu as <-.
      destruct (rok_mkIApps _ _ (IHf Hf _ Ef) (HLa Ha _ Ets)) as [H1 H2]. destruct (IHr Hr _ Er) as [H3 H4].
      split; cbn [iclosed ifix_ok]; rewrite Bool.andb_true_iff; auto.
    + pose proof (trbw_ok v) as IHv. intros Hw u Hu. inversion Hw as [| | | | |? ? Hv _ _| |]; subst.
      cbn [trbw_atom] in Hu. destruct (trbw v) as [t|] eqn:Et; [|discriminate]. injection Hu as <-.
      exact (IHv Hv _ Et).
    + pose proof (trbw_ok v) as IHv. lst trbw_ok rho. intros Hw u Hu.
      inversion Hw as [| | | | | |? ? ? ? ? ? Hv _ _ Hrho Hsc Hsf|]; subst. rewrite trbw_aswitch in Hu.
      destruct (trbw v) as [tv|] eqn:Ev; [|discriminate]. destruct (trbws rho) as [es|] eqn:Ees; [|discriminate].
      injection Hu as <-.
      assert (E0 : ILDecode.switch_term es ci pars pr (Ictor GIdx.gidx_first) brs = ILDecode.dsubst es 0 (Icase ci pars pr (Ictor GIdx.gidx_first) brs))
        by (rewrite ILDecode.dsubst_case; reflexivity).
      unfold ILDecode.switch_term in E0 |- *. eapply rok_case_scr; [rewrite E0|exact (IHv Hv _ Ev)].
      apply rok_dsubst; [eauto|rewrite (trbws_length _ _ Ees); exact Hsc|exact Hsf].
    + pose proof (trbw_ok v) as IHv. intros Hw u Hu. inversion Hw; subst. exact (IHv ltac:(assumption) _ Hu).
Qed.

End Readback.

(** ** 3. The cofixpoint step keeps a code scoped *)

Section Credex.
Import IL.
Variables (Tc : LazyFront.tables) (ng : gidx).

Lemma rok_app f a : rok (Iapp f a) <-> rok f /\ rok a.
Proof. unfold rok. cbn [iclosed ifix_ok]. rewrite !Bool.andb_true_iff. tauto. Qed.

Lemma rok_mkIApps_inv f args : rok (mkIApps f args) -> rok f /\ Forall rok args.
Proof.
  unfold rok. rewrite iclosed_mkIApps, LazyFrontTotal.ifix_ok_mkIApps, !Bool.andb_true_iff, !forallb_forall.
  intros [[H1 H2] [H3 H4]]. split; [tauto|]. apply Forall_forall. intros x Hx. auto.
Qed.

Lemma strip_ilams_ok : forall k t b j, strip_ilams k t = Some b -> iclosed j t = true -> ifix_ok t = true ->
  iclosed (k + j) b = true /\ ifix_ok b = true.
Proof.
  induction k as [|k IH]; intros t b j E Hc Hf; cbn [strip_ilams] in E.
  - injection E as <-. auto.
  - destruct t; try discriminate. cbn [iclosed ifix_ok] in Hc, Hf. apply andb_prop in Hc as [_ Hc].
    apply andb_prop in Hf as [_ Hf]. destruct (IH _ _ _ E Hc Hf) as [H1 H2]. rewrite Nat.add_succ_r in H1. auto.
Qed.

Lemma cofix_unfold_ok c c' : rok c -> cofix_unfold Tc ng c = Some c' -> rok c'.
Proof.
  intros Hc E. unfold cofix_unfold in E. pose proof (spine_acc_mkIApps c []) as Hs. unfold spine in E.
  destruct (spine_acc c []) as [h cargs]. cbn [mkIApps] in Hs. rewrite <- Hs in Hc.
  apply rok_mkIApps_inv in Hc as [_ Hargs].
  destruct h; try discriminate. destruct (gidx_ltb _ ng); [|discriminate].
  destruct (LazyFront.tb_atom_of Tc _) as [| | | |meta i|]; try discriminate.
  all: try (destruct (Nat.leb _ _); [|discriminate]).
  all: try discriminate.
  match type of E with context [nth_error (firstn ?m cargs) ?q] =>
    destruct (nth_error (firstn m cargs) q) as [hb|] eqn:Eh; [|discriminate];
    rewrite <- (firstn_skipn m cargs) in Hargs; apply List.Forall_app in Hargs as [Henc Hrest] end.
  destruct (strip_ilams _ hb) as [b|] eqn:Eb; [|discriminate]. injection E as <-.
  pose proof (proj1 (Forall_forall _ _) Henc hb (nth_error_In _ _ Eh)) as [Hb1 Hb2].
  destruct (strip_ilams_ok _ _ _ 0 Eb Hb1 Hb2) as [Hb3 Hb4].
  assert (Hcs : Forall rok (List.rev (ccomps Tc meta (firstn (2 * #|meta|) cargs)))).
  { apply Forall_rev. unfold ccomps. apply Forall_map. apply Forall_forall. intros j _.
    apply rok_mkIApps; [split; reflexivity|exact Henc]. }
  assert (Hl : #|List.rev (ccomps Tc meta (firstn (2 * #|meta|) cargs))| = #|meta|).
  { rewrite List.length_rev. unfold ccomps. rewrite length_map, length_seq. reflexivity. }
  change (#|meta| + (#|meta| + 0))%nat with (2 * #|meta|)%nat.
  apply rok_mkIApps; [|exact Hrest]. rewrite Forall_forall in Hcs. split.
  - apply isubst_iclosed; [apply forallb_forall; intros x Hx; apply (Hcs x Hx)|]. rewrite Hl. exact Hb3.
  - apply ifix_ok_isubst; [apply forallb_forall; intros x Hx; apply (Hcs x Hx)|exact Hb4].
Qed.

Lemma credex_ok : forall x x', rok x -> credex Tc ng x = Some x' -> rok x'.
Proof.
  induction x; intros x' Hx E; cbn [credex] in E; try discriminate.
  - apply rok_app in Hx as [Hf Ha]. destruct (spine x1) as [h fargs].
    assert (Gf : forall f', credex Tc ng x1 = Some f' -> rok (Iapp f' x2)).
    { intros f' Ef. apply rok_app. split; [exact (IHx1 _ Hf Ef)|exact Ha]. }
    assert (Ga : forall a', credex Tc ng x2 = Some a' -> rok (Iapp x1 a')).
    { intros a' Ea. apply rok_app. split; [exact Hf|exact (IHx2 _ Ha Ea)]. }
    destruct h;
      try (destruct (credex Tc ng x1) as [f'|] eqn:Ef; [|discriminate]; injection E as <-; exact (Gf _ eq_refl)).
    destruct (ILRed.fix_rel_ok _ _); [|discriminate]. destruct (nth_error _ _); [|discriminate].
    destruct (Nat.eqb _ _).
    + destruct (credex Tc ng x2) as [a'|] eqn:Ea; [|discriminate]. injection E as <-. exact (Ga _ eq_refl).
    + destruct (Nat.ltb _ _); [|discriminate].
      destruct (credex Tc ng x1) as [f'|] eqn:Ef; [|discriminate]. injection E as <-. exact (Gf _ eq_refl).
  - destruct (credex Tc ng x2) as [c'|] eqn:Ec; destruct (frozen_ci Tc _); try discriminate.
    injection E as <-. eapply rok_case_scr; [exact Hx|]. apply (IHx2 _); [|reflexivity].
    unfold rok in Hx |- *. cbn [iclosed ifix_ok] in Hx. rewrite !Bool.andb_true_iff in Hx. tauto.
  - assert (Hc : rok x) by exact Hx.
    destruct (cofix_unfold Tc ng x) as [c'|] eqn:Eu.
    + injection E as <-. exact (cofix_unfold_ok _ _ Hc Eu).
    + destruct (credex Tc ng x) as [c'|] eqn:Ec; [|discriminate]. injection E as <-. exact (IHx _ Hc eq_refl).
Qed.

End Credex.

(** ** 4. The loop's values are well formed and not thunks *)

Section Loop.
Import ILLazyMachine.
Variable P : vprog.
Local Notation TW := (ILLazyInv.twf (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (LazyFront.lp_F (vp_P P))) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
Hypothesis HG : ILLazyInv.gtab_ok (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (LazyFront.lp_F (vp_P P))) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))
  (vlink (vp_fuel P) (vp_P P)).

Lemma vstep_wf w w' : TW w -> vstep P w = Some (Some w') -> TW w' /\ ILLazyInv.is_thunk w' = false.
Proof.
  intros Hw E. rewrite vstep_eq in E; unfold vstep_rb in E.
  destruct (LazyReadback.trbw w) as [x|] eqn:Ex; [|discriminate].
  destruct (credex _ _ x) as [x'|] eqn:Ec; [|discriminate].
  destruct (is_bot (force_val (vthunkc P x'))) eqn:Eb; [discriminate|]. injection E as <-.
  destruct (trbw_ok _ _ _ w Hw x Ex) as [Hc Hf].
  destruct (credex_ok _ _ x x' (conj Hc Hf) Ec) as [Hc' Hf'].
  unfold vthunkc, vsthunk in *. rewrite (vp_G_eq P) in *. cbn [force_val] in *. rewrite Thunk.Thunk.force_delay in *.
  destruct (ILLazySound.whnf_sound _ _ _ _ _ (fun t u h => h) _ _ _ [] HG (Forall_nil _) Hc' Hf' (ILLazySound.is_bot_false _ Eb))
    as (Hw' & Hnt & _).
  split; [exact Hw'|exact (LazyEngineProofs.not_thunk _ Hnt)].
Qed.

Lemma vloop_wf : forall k w r, TW w -> ILLazyInv.is_thunk w = false -> vloop k P w = Some r ->
  TW r /\ ILLazyInv.is_thunk r = false.
Proof.
  induction k as [|k IH]; intros w r Hw Hnt E; [discriminate|]. cbn [vloop] in E.
  destruct (vstep P w) as [[w'|]|] eqn:Es; [|injection E as <-; auto|discriminate].
  destruct (vstep_wf w w' Hw Es) as [Hw' Hnt']. exact (IH w' r Hw' Hnt' E).
Qed.

End Loop.

(** ** 5. [whnf_idem] without [spec_env] *)

Theorem whnfc_idem_nohs {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations} :
  forall P Γ t n v v', vholds Σ declarations P Γ v t -> vwhnfc n P v = Some v' -> vwhnfc n P v' = Some v'.
Proof.
  intros P Γ t n v v' Hh E. destruct Hh as (Hc & Hw & _).
  pose proof Hc as (Ed & Er & _). rewrite Ed in Er.
  pose proof (LazyEngineProofs.link_ok (vp_P P) (LazyFrontFacts.fo_gcode_ok _ _ _ _ (f_FF P Er)) (vp_fuel P)) as HG.
  unfold vwhnfc in E |- *. destruct (vwhnf' n P v) as [w|] eqn:Ew; [|discriminate].
  unfold vwhnf', vwhnf in Ew.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection Ew as <-.
  destruct (ILLazySound.force_val_sound _ _ _ _ _ v Hw (ILLazySound.is_bot_false _ Eb)) as (Hw1 & Hnt1 & _).
  destruct (vloop_wf P HG _ _ _ Hw1 (LazyEngineProofs.not_thunk _ Hnt1) E) as [Hw' Hnt].
  assert (Ef : vwhnf' n P v' = Some v').
  { unfold vwhnf', vwhnf. destruct v'; cbn in Hnt |- *; try discriminate; try reflexivity.
    exfalso. exact (ILLazyInv.twf_not_bot _ _ _ _ _ Hw'). }
  rewrite Ef. cbn [vloop]. rewrite (vloop_exit _ _ _ _ E). reflexivity.
Qed.
