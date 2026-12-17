(* Distributed under the terms of the MIT license. *)
(** * ValueHeadFixed.v — the view's head is a fixed point of [vwhnfc] *)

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

From MetaRocq.Lazy Require Import ValueWhnf ValueSteps.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import IL ILLazyMachine.

(** ** 1. [credex] on a prefix of a spine *)

Section Prefix.
Variables (Tc : LazyFront.tables) (ng : GIdx.gidx).
Local Abbreviation credex := (ValueCofix.credex Tc ng).

Lemma igo_short : forall l k, #|l| <= k -> igo Tc ng l k = None.
Proof.
  induction l as [|a l IH]; intros k Hk; [reflexivity|].
  destruct k as [|k]; cbn [length] in Hk; [lia|]. cbn [igo]. rewrite IH; [reflexivity|lia].
Qed.

Lemma spine_acc_nonapp : forall x acc, LazyReflect.nonapp (fst (spine_acc x acc)).
Proof.
  induction x; intros acc; cbn [spine_acc fst]; try (intros ? ? Hc; discriminate Hc). apply IHx1.
Qed.

Lemma spine_eq x : let '(h, l) := spine x in LazyReflect.nonapp h /\ x = mkIApps h l.
Proof.
  unfold spine. pose proof (spine_acc_mkIApps x []) as E. pose proof (spine_acc_nonapp x []) as Hn.
  destruct (spine_acc x []) as [h l]. split; [exact Hn|]. cbn in E. rewrite E. reflexivity.
Qed.

Lemma credex_app_none x a : credex (Iapp x a) = None -> credex x = None.
Proof.
  pose proof (spine_eq x) as Hs. destruct (spine x) as [h l]. destruct Hs as [Hn ->].
  rewrite <- mkIApps_snoc.
  assert (Hd : {m & {i | h = Ifix m i}} + (forall m i, h <> Ifix m i)).
  { destruct h; try (right; intros ? ? Hc; discriminate Hc). left. eauto. }
 
  destruct Hd as [(m & i & ->)|Hf].
  - rewrite (credex_mkIApps_fix Tc ng m i (l ++ [a])), (credex_mkIApps_fix Tc ng m i l).
    destruct (ILRed.fix_rel_ok m i); [|reflexivity].
    destruct (nth_error m i) as [d|]; [|reflexivity]. rewrite igo_snoc.
    destruct (Nat.eqb_spec #|l| (fd_rarg d)) as [Eq|Eq].
    + rewrite igo_short by lia. reflexivity.
    + destruct (Nat.ltb_spec (fd_rarg d) #|l|) as [Lt|Lt].
      * destruct (igo Tc ng l (fd_rarg d)); [discriminate|reflexivity].
      * rewrite igo_short by lia. reflexivity.
  - rewrite (credex_mkIApps_other Tc ng h Hn Hf (l ++ [a])), (credex_mkIApps_other Tc ng h Hn Hf l).
    destruct (credex h); [discriminate|reflexivity].
Qed.
Lemma credex_mkIApps_none : forall l x, credex (mkIApps x l) = None -> credex x = None.
Proof.
  induction l as [|a l IH]; intros x E; [exact E|]. cbn [mkIApps] in E. exact (credex_app_none _ _ (IH _ E)).
Qed.

Lemma credex_atom_apps g l : credex (mkIApps (Iatom g) l) = None.
Proof. rewrite (credex_mkIApps_other Tc ng); [reflexivity|intros ? ? ?; discriminate|intros ? ? ?; discriminate]. Qed.

End Prefix.

(** ** 2. The fixpoint of a decoded blocked fixpoint *)

Lemma dsubst_fix_rel es mfix i d : nth_error mfix i = Some d -> ILRed.fd_rel_ok d = true ->
  exists mfix' d', ILDecode.dsubst es 0 (Ifix mfix i) = Ifix mfix' i /\ nth_error mfix' i = Some d' /\
    fd_rarg d' = fd_rarg d /\ ILRed.fix_rel_ok mfix' i = true.
Proof.
  intros E H. destruct d as [[[na ty] ra] b]. unfold ILDecode.dsubst. cbn [strip isubst]. do 2 eexists. split; [reflexivity|].
  rewrite !nth_error_map, E. cbn. split; [reflexivity|]. split; [reflexivity|].
  unfold ILRed.fix_rel_ok. rewrite !nth_error_map, E. cbn. eapply ILRed.fd_rel_ok_dsubst. exact H.
Qed.



(** ** 3. The head's readback has no projected cofixpoint *)

Section Head.
Variable P : vprog.
Local Abbreviation P0 := (vp_P P).
Local Abbreviation T := (LazyFront.lp_tb P0).
Local Abbreviation ng := (LazyFront.lp_ngi P0).
Local Abbreviation twf := (ILLazyInv.twf (LazyFront.lp_F P0) (ILRed.f_delta (LazyFront.lp_F P0)) (LazyFront.lp_F P0) (LazyFront.lp_mr P0) (LazyFront.lp_glob P0)).
Local Abbreviation credex := (ValueCofix.credex T ng).

Lemma trbw_id_none g l y : LazyReadback.trbw (Taccu (TAid g) l) = Some y -> credex y = None.
Proof.
  rewrite LazyReadbackFacts.trbw_accu. cbn [LazyReadback.trbw_atom].
  destruct (LazyReadback.trbws l); [|discriminate]. cbn. intros [= <-]. apply credex_atom_apps.
Qed.

Ltac same Hx Hy Hc := rewrite Hx in Hy; injection Hy as <-; exact Hc.

Lemma vhead_credex : forall v x, twf v -> LazyReadback.trbw v = Some x -> credex x = None ->
  forall y, LazyReadback.trbw (vhead_val P v) = Some y -> credex y = None.
Proof.
  fix IH 1. intros v x Hw Hx Hc y Hy.
  destruct v as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|];
    try (cbn [vhead_val] in Hy; same Hx Hy Hc).
  - destruct f as [| |mfix rho i| | | | |]; try (cbn [vhead_val] in Hy; same Hx Hy Hc).
    destruct skip; [cbn [vhead_val] in Hy; same Hx Hy Hc|]. cbn [vhead_val] in Hy.
    rewrite LazyReadbackFacts.trbw_fix in Hy. destruct (LazyReadback.trbws rho) as [es|]; [|discriminate].
    cbn in Hy. injection Hy as <-. reflexivity.
  - (* accumulator *)
    inversion Hw as [| | | | | |a' args' Ha Hargs]; subst.
    pose proof Hx as Hx0. rewrite LazyReadbackFacts.trbw_accu in Hx.
    destruct (LazyReadback.trbw_atom a) as [xa|] eqn:Ea; [|discriminate].
    destruct (LazyReadback.trbws args) as [ts|] eqn:Ets; [|discriminate]. cbn in Hx. injection Hx as <-.
    pose proof (credex_mkIApps_none T ng ts xa Hc) as Hca.
    destruct a as [g|r|w|na d0 A b rho|r fp|p w|ci pars pr w brs rho|w].
    + (* atom *) cbn [vhead_val] in Hy. destruct (GIdx.gidx_leb ng g); [exact (trbw_id_none _ _ _ Hy)|].
      destruct (LazyFront.tb_atom_of T g); try exact (trbw_id_none _ _ _ Hy).
      destruct (ValueView.cofix_split meta args). exact (trbw_id_none _ _ _ Hy).
    + (* constructor *) cbn [vhead_val] in Hy. rewrite LazyReadbackFacts.trbw_accu in Hy. cbn in Hy.
      injection Hy as <-. reflexivity.
    + (* closure *) assert (Hw' : twf w) by (inversion Ha; subst; assumption).
      cbn [vhead_val] in Hy. cbn [LazyReadback.trbw_atom] in Ea. exact (IH w xa Hw' Ea Hca y Hy).
    + (* let *) cbn [vhead_val] in Hy. same Hx0 Hy Hc.
    + (* fix *)
      assert (Hf : exists mfix rho i args' d, fp = Tpap (Tfix mfix rho i) args' true /\ twf r /\
                nth_error mfix i = Some d /\ #|args'| = fd_rarg d).
      { inversion Ha; subst. do 5 eexists. split; [reflexivity|]. eauto. }
      destruct Hf as (mfix & rho & i & args' & d & -> & Hr & Hd & Hl).
      cbn [vhead_val] in Hy. destruct (ILRed.fix_rel_ok mfix i) eqn:Erel.
      * unfold ILRed.fix_rel_ok in Erel. rewrite Hd in Erel.
        rewrite LazyReadbackFacts.trbw_afix in Ea. destruct (LazyReadback.trbw r) as [tr|] eqn:Etr; [|discriminate].
        rewrite LazyReadbackFacts.trbw_fix in Ea. destruct (LazyReadback.trbws rho) as [es|]; [|discriminate].
        destruct (LazyReadback.trbws args') as [targs|] eqn:Eta; [|discriminate].
        destruct (dsubst_fix_rel es mfix i d Hd Erel) as (m' & d' & Ed & Hd' & Hra & Hr').
        rewrite Ed in Ea. cbn in Ea. injection Ea as <-.
        rewrite <- mkIApps_snoc, credex_mkIApps_fix, Hr', Hd', igo_snoc in Hca.
        rewrite (LazyReadbackFacts.trbws_length _ _ Eta), Hl, Hra, Nat.eqb_refl in Hca.
        destruct (credex tr) eqn:Ect; [discriminate|]. exact (IH r tr Hr Etr Ect y Hy).
      * rewrite LazyReadbackFacts.trbw_fix in Hy. destruct (LazyReadback.trbws rho) as [es|]; [|discriminate].
        cbn in Hy. injection Hy as <-. reflexivity.
    + (* proj *) assert (Hw' : twf w) by (inversion Ha; subst; assumption).
      cbn [vhead_val] in Hy. cbn [LazyReadback.trbw_atom] in Ea.
      destruct (LazyReadback.trbw w) as [tw|] eqn:Etw; [|discriminate]. cbn in Ea. injection Ea as <-.
      cbn [ValueCofix.credex] in Hca. destruct (cofix_unfold T ng tw); [discriminate|].
      destruct (credex tw) eqn:Ect; [discriminate|]. exact (IH w tw Hw' Etw Ect y Hy).
    + (* switch *) assert (Hw' : twf w) by (inversion Ha; subst; assumption).
      cbn [vhead_val] in Hy. destruct (ValueView.frozen P ci) eqn:Ef.
      * rewrite LazyReadbackFacts.trbw_accu, LazyReadbackFacts.trbw_aswitch in Hy.
        destruct (LazyReadback.trbw w); [|discriminate]. destruct (LazyReadback.trbws rho); [|discriminate].
        cbn in Hy. injection Hy as <-. unfold ILDecode.switch_term. cbn [ValueCofix.credex]. unfold ValueCofix.frozen_ci.
        unfold ValueView.frozen in Ef. rewrite Ef. reflexivity.
      * rewrite LazyReadbackFacts.trbw_aswitch in Ea.
        destruct (LazyReadback.trbw w) as [tw|] eqn:Etw; [|discriminate].
        destruct (LazyReadback.trbws rho) as [es|]; [|discriminate]. cbn in Ea. injection Ea as <-.
        unfold ILDecode.switch_term in Hca. cbn [ValueCofix.credex] in Hca. unfold ValueCofix.frozen_ci in Hca.
        unfold ValueView.frozen in Ef. rewrite Ef in Hca.
        destruct (credex tw) eqn:Ect; [discriminate|]. exact (IH w tw Hw' Etw Ect y Hy).
    + (* product applied *) assert (Hw' : twf w) by (inversion Ha; subst; assumption).
      cbn [vhead_val] in Hy. cbn [LazyReadback.trbw_atom] in Ea. exact (IH w xa Hw' Ea Hca y Hy).
Qed.

(** No projected cofixpoint at the bottom of [v]'s readback: none at its head's. *)
Lemma vstep_head v : twf v -> vstep P v = Some None -> vstep P (vhead_val P v) = Some None.
Proof.
  intros Hw. rewrite !vstep_eq. unfold vstep_rb. destruct (LazyEngineProofs.trbw_total _ _ _ _ _ v Hw) as [x Ex]. rewrite Ex.
  destruct (credex x) eqn:Ec.
  - destruct (is_bot _); discriminate.
  - intros _. destruct (LazyReadback.trbw (vhead_val P v)) as [y|] eqn:Ey; [|reflexivity].
    rewrite (vhead_credex v x Hw Ex Ec y Ey). reflexivity.
Qed.

(** The head of a forced, well-formed fixed point of [vwhnfc] is one. *)
Lemma vhead_fixed_c_wf (EF : ILRed.f_fix (LazyFront.lp_F P0) = true) n v :
  twf v -> ILLazyInv.is_thunk v = false -> vwhnfc n P v = Some v -> vwhnfc n P (vhead_val P v) = Some (vhead_val P v).
Proof.
  intros Hw Hnt E. unfold vwhnfc in E |- *. destruct (vwhnf' n P v) as [w|]; [|discriminate].
  pose proof (vloop_exit _ _ _ _ E) as Ex.
  rewrite (vhead_whnf P EF n v Hw Hnt). cbn [vloop]. rewrite (vstep_head v Hw Ex). reflexivity.
Qed.

End Head.

(** ** 4. The spec's [view_holds], second half, on held values *)

Section Held.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).

Theorem vhead_fixed_c n P Γ t v :
  vholds Σ declarations P Γ v t -> vwhnfc n P v = Some v -> vwhnfc n P (vhead_val P v) = Some (vhead_val P v).
Proof.
  intros Hh E.
  pose proof (ValueView.whnf_fixed_not_thunk (vwhnfc_fixed HS n P Γ t v Hh E)) as Hnt.
  pose proof (held_twf P Γ v t Hh) as Hw.
  destruct Hh as [[_ [Er _]] _].
  pose proof (F_fix P (LazyFrontFacts.fo_F _ _ _ _ (LazyEngineProofs.reduce_front_facts _ _ _ _ _ Er))) as EF.
  exact (vhead_fixed_c_wf P EF n v Hw Hnt E).
Qed.

End Held.
