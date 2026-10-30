(** * ILLazyTermInst.v — [ILLazyTerm]'s halting theorems with their hypotheses discharged (R7c)

    [ILLazyTerm] is proved over an abstract order; here it is
    [ILLazyMono.tle], whose list lift [ILLazyMono.tles] is the bot-strict
    [Forall2] of [ILLazyTerm.tles] ([tles_iff]); the one-level inversion
    and introduction ([tle_inv], [tle_intro]) are [tle]'s clauses; the
    rest is [ILLazySound] (soundness, the table) and [ILLazyMono]
    (monotonicity, decodings along the order). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv ILLazySound
  ILLazyMono ILLazyTermBase ILLazyOk ILLazyTerm.
Import ListNotations.

Set Default Goal Selector "!".

(** ** 1. The order *)

Lemma tles_iff : forall l l', ILLazyMono.tles l l' <-> ILLazyTerm.tles ILLazyMono.tle l l'.
Proof.
  intros l l'. split.
  - induction 1; constructor; auto.
  - induction 1 as [|v v' l l' [H1 H2] _ IH]; constructor; auto.
Qed.

Lemma tle_inv_c : forall v v', ILLazyMono.tle v v' -> v <> Tbot -> tle1 ILLazyMono.tle v v'.
Proof.
  intros v v' H Hv. destruct H as [v|t rho rho' Hr|f f' args args' s Hf Ha|mfix rho rho' i Hr|og p e e' th th' He Hf
    |r np bt prho prho' fs fs' Hp Hf|na a a' b b' Ha Hb|a a' args args' Ha Hs]; cbn [tle1].
  - contradiction.
  - exists rho'. split; [reflexivity|apply tles_iff; exact Hr].
  - exists f', args'. split; [reflexivity|]. split; [exact Hf|apply tles_iff; exact Ha].
  - exists rho'. split; [reflexivity|apply tles_iff; exact Hr].
  - exists e', th'. split; [reflexivity|]. split; [apply tles_iff; exact He|right; exact Hf].
  - exists prho', fs'. split; [reflexivity|]. split; apply tles_iff; assumption.
  - exists a', b'. auto.
  - exists a', args'. split; [reflexivity|]. split; [|apply tles_iff; exact Hs].
    destruct Ha; cbn [tlea1]; eauto; try (eexists; split; [reflexivity|apply tles_iff; assumption]).
    eexists _, _. split; [reflexivity|]. split; [assumption|apply tles_iff; assumption].
Qed.

Lemma tle_intro_c : forall v v', v <> Tbot -> tle1 ILLazyMono.tle v v' -> ILLazyMono.tle v v'.
Proof.
  intros v v' Hv H. destruct v as [t rho|f args s|mfix rho i|[[og p] e] th|r np bt prho fs|na a b|a args|];
    cbn [tle1] in H.
  - destruct H as (rho' & -> & Hr). constructor. apply tles_iff. exact Hr.
  - destruct H as (f' & args' & -> & Hf & Ha). constructor; [exact Hf|apply tles_iff; exact Ha].
  - destruct H as (rho' & -> & Hr). constructor. apply tles_iff. exact Hr.
  - destruct H as (e' & th' & -> & He & Hf). apply tle_thunk_intro; [apply tles_iff; exact He|exact Hf].
  - destruct H as (prho' & fs' & -> & Hp & Hf). constructor; apply tles_iff; assumption.
  - destruct H as (a' & b' & -> & Ha & Hb). constructor; assumption.
  - destruct H as (a' & args' & -> & Ha & Hs). constructor; [|apply tles_iff; exact Hs].
    destruct a; cbn [tlea1] in Ha; repeat match goal with H : exists _, _ |- _ => destruct H end;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; subst; constructor; auto; apply tles_iff; auto.
  - contradiction.
Qed.

(** ** 2. The theorem with kernel steps (ARCH-A; formerly [ILKTermInst])

    [ILLazyTerm.eval_halts] at the single-table instance ([Ft := F], the
    thunk table empty, the order [ILLazyMono.tle]): its soundness hypothesis
    is [ILLazySound.keval_sound] at [R := kired] (the kernel steps'
    [R]-forms from the oracle's [KO_*], [kc_oracle]), the table's
    well-formedness [ILLazySound.ktlink_ok], the monotonicity
    [ILLazyMono.keval_mono]/[ktlink_mono].  What remains are the hooks' and
    the oracle's hypotheses — the abstract oracle's interface for ARCH-B:
    the kernel steps are [O]-steps ([KO_sing0], [KO_guard], [KO_quot]);
    [hk_whnf] answers a well-formed reduct, never [Tbot] ([KS_whnf],
    [HK_whnf_nonbot]); the hooks are monotone in the fuel and the inputs
    ([HK_guard_mono], [HK_whnf_mono]); the hooks answer on good monotone
    families whose decoding is strongly normalising ([HT_guard],
    [HT_whnf]). *)

Section KInst.
Variables (F : flags) (dA : gidx -> bool) (mr : mreadings) (gcode glob : gidx -> il) (ng : nat).
Variables (gr : grules) (hk : hooks) (hok : hooks_ok) (O : il -> il -> Prop).
Hypothesis gcode_ok : forall g, f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true.
Hypothesis gbelow : glob_below F glob.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

Local Abbreviation R := (kired (mr_rd mr) glob F O).
Local Abbreviation CR := (kcred (mr_rd mr) glob F O).
Local Abbreviation twf := (ktwf F dA F mr R).
Local Abbreviation gtab_ok := (kgtab_ok F dA F mr R).

(** The oracle and the hooks. *)
Hypothesis KO_sing0 : forall es ci pars pr tv brs b,
  sing_fires F gr ci brs = Some (0, b) -> forallb (iclosed 0) es = true ->
  switch_closed (length es) ci pars pr brs = true -> iclosed 0 tv = true ->
  O (switch_term es ci pars pr tv brs) (dsubst es 0 b).
Hypothesis KO_guard : forall n G ci pars pr sc brs env k b,
  hk_guard hk n G ci pars pr sc brs env = Some true -> sing_fires F gr ci brs = Some (S k, b) ->
  gtab_ok G -> twf sc -> is_thunk sc = false -> Forall twf env -> switch_closed (length env) ci pars pr brs = true ->
  forall es tv, tdecs env es -> tdec sc tv -> O (switch_term es ci pars pr tv brs) (dsubst es 0 b).
Hypothesis KO_quot : forall q p mk ts M1 M2 M3 T3,
  quot_pos gr (TAid q) = Some p -> gr_quot gr mk = Some QRmk -> length ts = p -> nth_error ts 3 = Some T3 ->
  forallb (iclosed 0) ts = true -> iclosed 0 M1 = true -> iclosed 0 M2 = true -> iclosed 0 M3 = true ->
  O (mkIApps (Iatom q) (ts ++ [mkIApps (Iatom mk) [M1; M2; M3]])) (Iapp T3 M3).
Hypothesis KS_whnf : forall n G v w, hk_whnf hk n G v = Some w -> gtab_ok G -> twf v ->
  twf w /\ forall T, tdec v T -> exists u, tdec w u /\ R T u.
Hypothesis HK_guard_mono : forall n n' G G' ci pars pr sc sc' brs env env' b,
  n <= n' -> ILLazyMono.gtle G G' -> ILLazyMono.tle sc sc' -> sc <> Tbot -> ILLazyMono.tles env env' ->
  hk_guard hk n G ci pars pr sc brs env = Some b -> hk_guard hk n' G' ci pars pr sc' brs env' = Some b.
Hypothesis HK_whnf_mono : forall n n' G G' v v' w,
  n <= n' -> ILLazyMono.gtle G G' -> ILLazyMono.tle v v' -> (v = Tbot -> v' = Tbot) ->
  hk_whnf hk n G v = Some w -> exists w', hk_whnf hk n' G' v' = Some w' /\ ILLazyMono.tle w w'.
Hypothesis HK_whnf_nonbot : forall n G v w, hk_whnf hk n G v = Some w -> w <> Tbot.

Lemma KR_sing0 : forall es ci pars pr tv brs b,
  sing_fires F gr ci brs = Some (0, b) -> forallb (iclosed 0) es = true ->
  switch_closed (length es) ci pars pr brs = true -> iclosed 0 tv = true ->
  R (switch_term es ci pars pr tv brs) (dsubst es 0 b).
Proof. intros. apply kired_step, kc_oracle. eapply KO_sing0; eassumption. Qed.

Lemma KR_guard : forall n G ci pars pr sc brs env k b,
  hk_guard hk n G ci pars pr sc brs env = Some true -> sing_fires F gr ci brs = Some (S k, b) ->
  gtab_ok G -> twf sc -> is_thunk sc = false -> Forall twf env -> switch_closed (length env) ci pars pr brs = true ->
  forall es tv, tdecs env es -> tdec sc tv -> R (switch_term es ci pars pr tv brs) (dsubst es 0 b).
Proof. intros. apply kired_step, kc_oracle. eapply KO_guard; eassumption. Qed.

Lemma KR_quot : forall q p mk ts M1 M2 M3 T3,
  quot_pos gr (TAid q) = Some p -> gr_quot gr mk = Some QRmk -> length ts = p -> nth_error ts 3 = Some T3 ->
  forallb (iclosed 0) ts = true -> iclosed 0 M1 = true -> iclosed 0 M2 = true -> iclosed 0 M3 = true ->
  R (mkIApps (Iatom q) (ts ++ [mkIApps (Iatom mk) [M1; M2; M3]])) (Iapp T3 M3).
Proof. intros. apply kired_step, kc_oracle. eapply KO_quot; eassumption. Qed.

(** Soundness at [R := kired]. *)
Lemma keval_sound_c : forall n G t env args, gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true -> eval F mr gr hk n G t env args <> Tbot ->
  twf (eval F mr gr hk n G t env args) /\ forall es as_, tdecs env es -> tdecs args as_ ->
    exists u, tdec (eval F mr gr hk n G t env args) u /\ R (mkIApps (dsubst es 0 t) as_) u.
Proof.
  exact (ILLazySound.keval_sound F dA F mr glob gr hk R (kired_refl _ _ _ _) (kired_trans _ _ _ _) (kired_cred_nb _ _ _ _)
           (kired_mkIApps_head _ _ _ _) (kired_app_r _ _ _ _) (kired_case_scr _ _ _ _) (kired_let_d _ _ _ _)
           (kired_prod_l _ _ _ _) (kired_proj _ _ _ _) KR_sing0 KR_guard KS_whnf KR_quot).
Qed.

Lemma ktlink_ok_c : forall k M,
  (forall g, gidx_to_nat g < k -> f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat k) 0 (gcode g) = true) ->
  gtab_ok (tlink F mr gr hk gcode k M).
Proof.
  intros k M H.
  exact (ILLazySound.ktlink_ok F dA F mr glob gr hk (fun g Hg => Hg) R (kired_refl _ _ _ _) (kired_trans _ _ _ _)
           (kired_cred_nb _ _ _ _) (kired_mkIApps_head _ _ _ _) (kired_app_r _ _ _ _) (kired_case_scr _ _ _ _)
           (kired_let_d _ _ _ _) (kired_prod_l _ _ _ _) (kired_proj _ _ _ _) KR_sing0 KR_guard KS_whnf KR_quot HdA
           gcode k M H).
Qed.

Lemma keval_mono_c : forall n n' G G' t env env' args args', n <= n' -> ILLazyTerm.gtle ILLazyMono.tle G G' ->
  ILLazyTerm.tles ILLazyMono.tle env env' -> ILLazyTerm.tles ILLazyMono.tle args args' ->
  ILLazyMono.tle (eval F mr gr hk n G t env args) (eval F mr gr hk n' G' t env' args').
Proof.
  intros. apply (ILLazyMono.keval_mono F mr gr hk HK_guard_mono HK_whnf_mono HK_whnf_nonbot); auto; apply tles_iff; assumption.
Qed.

Lemma ktlink_mono_c : forall k M M', M <= M' ->
  ILLazyTerm.gtle ILLazyMono.tle (tlink F mr gr hk gcode k M) (tlink F mr gr hk gcode k M').
Proof. intros. apply (ILLazyMono.ktlink_mono F mr gr hk HK_guard_mono HK_whnf_mono HK_whnf_nonbot). assumption. Qed.

Lemma HK_whnf_mono_c : forall n n' G G' v v' w,
  n <= n' -> ILLazyTerm.gtle ILLazyMono.tle G G' -> ILLazyMono.tle v v' -> (v = Tbot -> v' = Tbot) ->
  hk_whnf hk n G v = Some w -> exists w', hk_whnf hk n' G' v' = Some w' /\ ILLazyMono.tle w w'.
Proof. exact HK_whnf_mono. Qed.

Lemma kleaf_slots : exists h0, forall M, h0 <= M -> forall g og p e th,
  gget ((fun _ : nat => PLeaf) M) g = Some (Tthunk (og, p, e) th) ->
  Thunk.force th <> Tbot /\ forall k, gidx_to_nat g < k -> hh2 (tlink F mr gr hk gcode k M) ((fun _ : nat => PLeaf) M) k (Thunk.force th).
Proof. exists 0. intros M _ g og p e th H. rewrite gget_leaf in H. discriminate. Qed.

(** The hooks answer on good families (single table). *)
Hypothesis HT_guard : forall k ci pars pr brs nidx b (SC : vfam) (E : lfam) M0 tv es,
  sing_fires F gr ci brs = Some (S nidx, b) ->
  vmono ILLazyMono.tle SC M0 -> vok F dA F mr gcode glob gr hk O (fun _ => PLeaf) k SC M0 ->
  (forall n M, M0 <= n -> M0 <= M -> is_thunk (SC n M) = false) ->
  lmono ILLazyMono.tle E M0 -> eok F dA F mr gcode glob gr hk O (fun _ => PLeaf) k (fvs 0 (Icase ci pars pr (Ictor gidx_first) brs)) E M0 ->
  tdec (SC M0 M0) tv -> tdecs (E M0 M0) es -> switch_closed (length es) ci pars pr brs = true ->
  SNk F mr glob O (switch_term es ci pars pr tv brs) ->
  exists h bg, forall n M, h <= n -> h <= M ->
    hk_guard hk n (Gk F mr gcode gr hk k M) ci pars pr (SC n M) brs (E n M) = Some bg /\
    hok_guard hok n (Gk F mr gcode gr hk k M) ci pars pr (SC n M) brs (E n M).
Hypothesis HT_whnf : forall k (NODE : vfam) M0 u,
  vmono ILLazyMono.tle NODE M0 -> vok F dA F mr gcode glob gr hk O (fun _ => PLeaf) k NODE M0 ->
  tdec (NODE M0 M0) u -> SNk F mr glob O u ->
  exists h, forall n M, h <= n -> h <= M ->
    (exists w, hk_whnf hk n (Gk F mr gcode gr hk k M) (NODE n M) = Some w /\ HH F mr gcode gr hk (fun _ => PLeaf) k M w) /\
    hok_whnf hok n (Gk F mr gcode gr hk k M) (NODE n M).

(** The machine halts on every closed code whose decoding is accessible
    for the order [kolt], on a good value. *)
Theorem keval_halts_c : forall T, Acc (kolt (mr_rd mr) glob F O) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr gr hk n (tlink F mr gr hk gcode k M) t [] <> Tbot /\
    hh2 (tlink F mr gr hk gcode k M) PLeaf k (whnf F mr gr hk n (tlink F mr gr hk gcode k M) t []).
Proof.
  intros T HT k t Ed Hcl Hfx Hac.
  exact (ILLazyTerm.eval_halts F dA F mr gcode glob ng gr hk hok O gcode_ok gbelow (fun g Hg => Hg) (kc_cred _ _ _ _)
           keval_sound_c ktlink_ok_c ILLazyMono.tle tle_inv_c tle_intro_c tle_tdec keval_mono_c ktlink_mono_c
           KO_sing0 KO_guard KS_whnf HK_whnf_mono_c KO_quot (fun _ => PLeaf) kleaf_slots HT_guard HT_whnf
           T HT k t Ed Hcl Hfx Hac).
Qed.

End KInst.

(** ** 3. Without kernel steps (packet M)

    The theorems before ARCH-A, on the one machine at [gr_none]: §2's
    generic halting theorems ([ILLazyTerm]) at the empty oracle [O0], the
    readings [gr_none] (no kernel step fires: [KO_*], [HT_guard] vacuous)
    and the hooks [hk_id] (never called at [gr_none]; [hk_whnf] answers its
    input, so that [KS_whnf], [HK_whnf_mono], [HK_whnf_nonbot], [HT_whnf]
    hold), the adequacy [hok_none].  The statements are at [hk_none] and
    [hok_none] ([eval_none_hk], [ok_eval_none_hk]), over [cred] and the
    invariant at [ired] ([kcred] at [O0] is [cred]; [ktwf] is monotone in
    the relation, [ktwf_rel]). *)

Definition O0 : il -> il -> Prop := fun _ _ => False.

Definition hk_id : hooks :=
  {| hk_guard := fun _ _ _ _ _ _ _ _ => None; hk_whnf := fun _ _ v => if is_bot v then None else Some v |}.

Lemma kcred_O0 : forall rd glob F t u, kcred rd glob F O0 t u -> cred rd glob F t u.
Proof.
  intros rd glob F t u H. induction H; try (constructor; assumption).
  - apply cred_nb_cred. exact H.
  - contradiction.
Qed.

Lemma acc_O0 : forall rd glob F T, Acc (fun u v => cred rd glob F v u) T -> Acc (fun u v => kcred rd glob F O0 v u) T.
Proof.
  intros rd glob F T H. induction H as [T _ IH]. constructor. intros u Hu. apply IH. apply kcred_O0. exact Hu.
Qed.

(** W3-HALT H1: the halting hypotheses.  The [_h] theorems take [Acc
    olt_nb] at the empty oracle [O0]; the old ones root [Acc] for [cred]
    at the oracle [cred] itself ([kired] then contains [ired], the old
    invariant's relation). *)
Lemma acc_kolt_O0 : forall rd glob F T, Acc (ILLazyOrd.olt_nb rd glob F) T -> Acc (kolt rd glob F O0) T.
Proof. intros rd glob F. apply acc_kolt_nb. intros t u []. Qed.

Lemma acc_kolt_Ocred : forall rd glob F T, Acc (fun u v => cred rd glob F v u) T -> Acc (kolt rd glob F (cred rd glob F)) T.
Proof. intros rd glob F. apply acc_kolt_cred. intros t u H. exact H. Qed.

Section None.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (gcode glob : gidx -> il) (ng : nat).
Variable Gt : nat -> gtab.
Hypothesis gcode_ok : forall g, f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true.
Hypothesis gbelow : glob_below F glob.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.
Hypothesis HFt_c : forall t u, cred (mr_rd mr) glob F t u -> cred (mr_rd mr) glob Ft t u.
(** W3-HALT H1: the [_h] theorems' form of [HFt_c]. *)
Hypothesis HFt_n : forall t u, cred_nb (mr_rd mr) glob F t u -> cred_nb (mr_rd mr) glob Ft t u.

Hypothesis Gt_slots : exists h0, forall M, h0 <= M -> forall g og p e th, gget (Gt M) g = Some (Tthunk (og, p, e) th) ->
  Thunk.force th <> Tbot /\ forall k, gidx_to_nat g < k -> hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (Thunk.force th).

Local Ltac none_tac :=
  intros;
  first
  [ match goal with H : sing_fires _ gr_none _ _ = _ |- _ => rewrite sing_fires_none in H; discriminate H end
  | match goal with H : quot_pos gr_none _ = _ |- _ => rewrite quot_pos_none in H; discriminate H end
  | match goal with H : hk_guard hk_id _ _ _ _ _ _ _ _ = _ |- _ => cbn in H; discriminate H end
  | match goal with H : hk_whnf hk_id _ _ ?v = Some _ |- _ <> Tbot =>
      cbn in H; destruct (is_bot v) eqn:Eb; [discriminate H|]; injection H as <-; apply ILLazySound.is_bot_false, Eb end ].

Local Lemma HK0_whnf_mono : forall n n' G G' v v' w,
  n <= n' -> ILLazyTerm.gtle ILLazyMono.tle G G' -> ILLazyMono.tle v v' -> (v = Tbot -> v' = Tbot) ->
  hk_whnf hk_id n G v = Some w -> exists w', hk_whnf hk_id n' G' v' = Some w' /\ ILLazyMono.tle w w'.
Proof.
  intros n n' G G' v v' w _ _ Hle _ Hw. cbn in Hw |- *. destruct (is_bot v) eqn:Eb; [discriminate|].
  injection Hw as <-. rewrite (ILLazyMono.tle_is_bot _ _ Hle Eb). exists v'. split; [reflexivity|exact Hle].
Qed.

Local Lemma HK0_whnf_mono' : forall n n' G G' v v' w,
  n <= n' -> ILLazyMono.gtle G G' -> ILLazyMono.tle v v' -> (v = Tbot -> v' = Tbot) ->
  hk_whnf hk_id n G v = Some w -> exists w', hk_whnf hk_id n' G' v' = Some w' /\ ILLazyMono.tle w w'.
Proof.
  intros n n' G G' v v' w _ _ Hle _ Hw. cbn in Hw |- *. destruct (is_bot v) eqn:Eb; [discriminate|].
  injection Hw as <-. rewrite (ILLazyMono.tle_is_bot _ _ Hle Eb). exists v'. split; [reflexivity|exact Hle].
Qed.

Local Lemma mono0 : forall n n' G G' t env env' args args', n <= n' -> ILLazyTerm.gtle ILLazyMono.tle G G' ->
  ILLazyTerm.tles ILLazyMono.tle env env' -> ILLazyTerm.tles ILLazyMono.tle args args' ->
  ILLazyMono.tle (eval F mr gr_none hk_id n G t env args) (eval F mr gr_none hk_id n' G' t env' args').
Proof.
  intros. apply (ILLazyMono.keval_mono F mr gr_none hk_id ltac:(none_tac) HK0_whnf_mono' ltac:(none_tac)); auto;
    apply tles_iff; assumption.
Qed.

Local Lemma tmono0 : forall k M M', M <= M' ->
  ILLazyTerm.gtle ILLazyMono.tle (tlink F mr gr_none hk_id gcode k M) (tlink F mr gr_none hk_id gcode k M').
Proof. intros. apply (ILLazyMono.ktlink_mono F mr gr_none hk_id ltac:(none_tac) HK0_whnf_mono' ltac:(none_tac)). assumption. Qed.

(** [hk_none]-forms of the tables and runs. *)
Local Lemma Gt_slots0 :
  (exists h0, forall M, h0 <= M -> forall g og p e th, gget (Gt M) g = Some (Tthunk (og, p, e) th) ->
    Thunk.force th <> Tbot /\ forall k, gidx_to_nat g < k -> hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (Thunk.force th)) ->
  exists h0, forall M, h0 <= M -> forall g og p e th, gget (Gt M) g = Some (Tthunk (og, p, e) th) ->
    Thunk.force th <> Tbot /\ forall k, gidx_to_nat g < k -> hh2 (tlink F mr gr_none hk_id gcode k M) (Gt M) k (Thunk.force th).
Proof.
  intros [h0 H]. exists h0. intros M HM g og p e th E. destruct (H M HM g og p e th E) as [H1 H2].
  split; [exact H1|]. intros k Hk. rewrite (tlink_none_hk F mr hk_id hk_none). exact (H2 k Hk).
Qed.

Local Ltac to_hk :=
  rewrite ?(tlink_none_hk F mr hk_id hk_none), ?(eval_none_hk F mr hk_id hk_none), ?(apply_none_hk F mr hk_id hk_none),
          ?(whnf_none_hk F mr hk_id hk_none), ?(ok_eval_none_hk F mr hk_id hk_none hok_none hok_none),
          ?(ok_apply_none_hk F mr hk_id hk_none hok_none hok_none).

(** The theorems at an oracle [O] containing the machine's steps ([HO_k];
    no kernel step fires at [gr_none]), the invariant hypotheses at a
    predicate [TW] below [ktwf] at [kired Ft O] ([HTW]). *)
Section Oracle.
Variable O : il -> il -> Prop.
Hypothesis HO_k : forall t u, cred_nb (mr_rd mr) glob F t u -> kcred (mr_rd mr) glob Ft O t u.
Variable TW : tvalue -> Prop.

Local Abbreviation R0 := (kired (mr_rd mr) glob Ft O).

Hypothesis HTW : forall v, TW v -> ktwf F dA Ft mr R0 v.

Local Lemma HFt_r0_nb : forall t u, ired_nb (mr_rd mr) glob F t u -> R0 t u.
Proof.
  intros t u H. induction H as [t u H|t|t u v _ IH1 _ IH2].
  - apply Relation_Operators.rt_step. apply HO_k. exact H.
  - apply Relation_Operators.rt_refl.
  - eapply Relation_Operators.rt_trans; eassumption.
Qed.

Local Lemma twfs0 : forall l, Forall TW l -> Forall (ktwf F dA Ft mr R0) l.
Proof. intros l H. eapply Forall_impl; [exact HTW|exact H]. Qed.

Local Lemma twf0 : forall v, TW v -> ktwf F dA Ft mr R0 v.
Proof. exact HTW. Qed.

Local Lemma KS0_whnf : forall n G v w, hk_whnf hk_id n G v = Some w -> kgtab_ok F dA Ft mr R0 G -> ktwf F dA Ft mr R0 v ->
  ktwf F dA Ft mr R0 w /\ forall T, tdec v T -> exists u, tdec w u /\ R0 T u.
Proof.
  intros n G v w Hw _ Htw. cbn in Hw. destruct (is_bot v); [discriminate|]. injection Hw as <-.
  split; [exact Htw|]. intros T HT. exists T. split; [exact HT|apply kired_refl].
Qed.

Local Lemma sound0 : forall n G t env args, kgtab_ok F dA Ft mr R0 G -> Forall (ktwf F dA Ft mr R0) env ->
  Forall (ktwf F dA Ft mr R0) args -> iclosed (length env) t = true -> ifix_ok t = true ->
  eval F mr gr_none hk_id n G t env args <> Tbot ->
  ktwf F dA Ft mr R0 (eval F mr gr_none hk_id n G t env args) /\ forall es as_, tdecs env es -> tdecs args as_ ->
    exists u, tdec (eval F mr gr_none hk_id n G t env args) u /\ R0 (mkIApps (dsubst es 0 t) as_) u.
Proof.
  exact (ILLazySound.keval_sound F dA Ft mr glob gr_none hk_id R0 (kired_refl _ _ _ _) (kired_trans _ _ _ _) HFt_r0_nb
           (kired_mkIApps_head _ _ _ _) (kired_app_r _ _ _ _) (kired_case_scr _ _ _ _) (kired_let_d _ _ _ _)
           (kired_prod_l _ _ _ _) (kired_proj _ _ _ _) ltac:(none_tac) ltac:(none_tac) KS0_whnf ltac:(none_tac)).
Qed.

Local Lemma tlink0 : forall k M,
  (forall g, gidx_to_nat g < k -> f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat k) 0 (gcode g) = true) ->
  kgtab_ok F dA Ft mr R0 (tlink F mr gr_none hk_id gcode k M).
Proof.
  intros k M H.
  exact (ILLazySound.ktlink_ok F dA Ft mr glob gr_none hk_id HFt_d R0 (kired_refl _ _ _ _) (kired_trans _ _ _ _)
           HFt_r0_nb (kired_mkIApps_head _ _ _ _) (kired_app_r _ _ _ _) (kired_case_scr _ _ _ _)
           (kired_let_d _ _ _ _) (kired_prod_l _ _ _ _) (kired_proj _ _ _ _) ltac:(none_tac) ltac:(none_tac) KS0_whnf
           ltac:(none_tac) HdA gcode k M H).
Qed.

Local Lemma HT0_whnf : forall k (NODE : vfam) M0 u,
  vmono ILLazyMono.tle NODE M0 -> vok F dA Ft mr gcode glob gr_none hk_id O Gt k NODE M0 ->
  tdec (NODE M0 M0) u -> SNk Ft mr glob O u ->
  exists h, forall n M, h <= n -> h <= M ->
    (exists w, hk_whnf hk_id n (Gk F mr gcode gr_none hk_id k M) (NODE n M) = Some w /\
       HH F mr gcode gr_none hk_id Gt k M w) /\
    hok_whnf hok_none n (Gk F mr gcode gr_none hk_id k M) (NODE n M).
Proof.
  intros k NODE M0 u _ Hok _ _. exists M0. intros n M Hn HM. destruct (Hok n M Hn HM) as [Hw Hh].
  split; [|exact I]. exists (NODE n M). split; [|exact Hh]. cbn.
  destruct (is_bot (NODE n M)) eqn:Eb; [|reflexivity].
  exfalso. apply (ktwf_neq_bot _ _ _ _ _ _ Hw). apply ILLazySound.is_bot_true. exact Eb.
Qed.

Local Ltac inst0 th Gts :=
  pose proof (th F dA Ft mr gcode glob ng gr_none hk_id hok_none O gcode_ok gbelow HFt_d HO_k sound0 tlink0
           ILLazyMono.tle tle_inv_c tle_intro_c tle_tdec mono0 tmono0 ltac:(none_tac) ltac:(none_tac) KS0_whnf
           HK0_whnf_mono ltac:(none_tac) Gt Gts ltac:(none_tac) HT0_whnf) as Hgen.

Theorem eval_halts_ok_mix_o : forall T, Acc (kolt (mr_rd mr) glob Ft O) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t [] <> Tbot /\
    hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t []) /\
    ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t [] [].
Proof.
  intros T HT k t Ed Hcl Hfx Hac.
  inst0 eval_halts_ok (Gt_slots0 Gt_slots).
  destruct (Hgen T HT k t Ed Hcl Hfx Hac) as [h Hh].
  exists h. intros M n H1 H2. destruct (Hh M n H1 H2) as (Ha & Hb & Hc). revert Ha Hb Hc. to_hk. auto.
Qed.

Theorem halts_env_ok_mix_o : forall T, Acc (kolt (mr_rd mr) glob Ft O) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (TW) (E M) /\ envh (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [] <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) /\
      force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [])) /\
      ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [].
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  inst0 halts_env_ok (Gt_slots0 Gt_slots).
  destruct (Hgen T HT k t E M0 es) as [h Hh]; try assumption.
  - intros. apply tles_iff. apply Hm; assumption.
  - intros M HM. destruct (Ho M HM) as [Hw He]. split; [exact (twfs0 _ Hw)|].
    rewrite (tlink_none_hk F mr hk_id hk_none). exact He.
  - exists h. intros M n H1 H2. pose proof (Hh M n H1 H2) as Hx. revert Hx. to_hk. auto.
Qed.

Theorem halts_apply_ok_mix_o : forall T, Acc (kolt (mr_rd mr) glob Ft O) T ->
  forall k (V : nat -> tvalue) (A : nat -> list tvalue) M0 u as_,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tle (V M) (V M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> TW (V M) /\ hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (V M) /\
                          Forall (TW) (A M) /\ Forall (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdec (V M0) u -> tdecs (A M0) as_ -> mkIApps u as_ = T ->
    exists h, forall M n, h <= M -> h <= n ->
      apply F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) (V M) (A M) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (apply F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) (V M) (A M)) /\
      ok_apply F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) (V M) (A M).
Proof.
  intros T HT k V A M0 u as_ Hm Ho Hd HdA' ET.
  inst0 halts_apply_ok (Gt_slots0 Gt_slots).
  destruct (Hgen T HT k V A M0 u as_) as [h Hh]; try assumption.
  - intros M M' H1 H2. destruct (Hm M M' H1 H2) as [Ha Hb]. split; [exact Ha|apply tles_iff; exact Hb].
  - intros M HM. destruct (Ho M HM) as (H1 & H2 & H3 & H4). rewrite (tlink_none_hk F mr hk_id hk_none).
    split; [exact (twf0 _ H1)|]. split; [exact H2|]. split; [exact (twfs0 _ H3)|exact H4].
  - exists h. intros M n H1 H2. pose proof (Hh M n H1 H2) as Hx. revert Hx. to_hk. auto.
Qed.

(** U7x: [halts_env_ok_mix] with an argument family ([ILLazyTerm]'s
    internal [Heval1]): the δ-on re-runs of [unfold1] ([VGTree.unf_t])
    evaluate a frame's code on the accumulator's arguments. *)
Theorem halts_eval_args_ok_mix_o : forall T, Acc (kolt (mr_rd mr) glob Ft O) T ->
  forall k t (E A : nat -> list tvalue) M0 es as_,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> Forall (TW) (E M) /\ envh (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M) /\
                          Forall (TW) (A M) /\ Forall (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdecs (E M0) es -> tdecs (A M0) as_ -> mkIApps (dsubst es 0 t) as_ = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M)) /\
      force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M)) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M))) /\
      ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M).
Proof.
  intros T HT k t E A M0 es as_ Hm Ho HdE HdA' ET Hcl Hfx Hac.
  inst0 halts_family (Gt_slots0 Gt_slots).
  destruct (Hgen T HT k t (fun _ M => E M) (fun _ M => A M) M0 es as_) as [h Hh].
  - intros n M n' M' _ H2 _ H4. apply tles_iff. apply Hm; auto.
  - intros n M n' M' _ H2 _ H4. apply tles_iff. apply Hm; auto.
  - intros n M _ H2. destruct (Ho M H2) as (H1 & H3 & _). split; [exact (twfs0 _ H1)|].
    unfold HH, Gk. rewrite (tlink_none_hk F mr hk_id hk_none). exact H3.
  - intros n M _ H2. destruct (Ho M H2) as (_ & _ & H3 & H4). split; [exact (twfs0 _ H3)|].
    unfold HH, Gk. rewrite (tlink_none_hk F mr hk_id hk_none). exact H4.
  - exact HdE.
  - exact HdA'.
  - symmetry. exact ET.
  - exact Hcl.
  - exact Hfx.
  - exact Hac.
  - exists h. intros M n H1 H2. pose proof (Hh n M H2 H1) as Hx. revert Hx. unfold HH, Gk. to_hk. auto.
Qed.

End Oracle.

(** The old statements: root [Acc] for [cred Ft], the invariant at
    [ired Ft]; at the oracle [cred Ft]. *)
Local Lemma HOc_k : forall t u, cred_nb (mr_rd mr) glob F t u -> kcred (mr_rd mr) glob Ft (cred (mr_rd mr) glob Ft) t u.
Proof. intros t u H. apply kc_oracle. apply HFt_c, cred_nb_cred, H. Qed.

Local Lemma HTWc : forall v, twf F dA Ft mr glob v -> ktwf F dA Ft mr (kired (mr_rd mr) glob Ft (cred (mr_rd mr) glob Ft)) v.
Proof. apply ktwf_rel. apply kired_cred. intros t u H. exact H. Qed.

(** W3-HALT H1, the [_h] statements: [Acc olt_nb] for [Ft], the invariant
    at [ired_nb Ft]; at the empty oracle. *)
Local Lemma HOn_k : forall t u, cred_nb (mr_rd mr) glob F t u -> kcred (mr_rd mr) glob Ft O0 t u.
Proof. intros t u H. apply kc_cred. apply HFt_n, H. Qed.

Local Lemma HTWn : forall v, twf_nb F dA Ft mr glob v -> ktwf F dA Ft mr (kired (mr_rd mr) glob Ft O0) v.
Proof. apply ktwf_rel. apply kired_cred_nb. Qed.

Theorem eval_halts_ok_mix : forall T, Acc (fun u v => cred (mr_rd mr) glob Ft v u) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t [] <> Tbot /\
    hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t []) /\
    ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t [] [].
Proof. intros T HT. exact (eval_halts_ok_mix_o (cred (mr_rd mr) glob Ft) HOc_k T (acc_kolt_Ocred _ _ _ T HT)). Qed.

Theorem eval_halts_ok_mix_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t [] <> Tbot /\
    hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t []) /\
    ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t [] [].
Proof. intros T HT. exact (eval_halts_ok_mix_o O0 HOn_k T (acc_kolt_O0 _ _ _ T HT)). Qed.

Theorem halts_env_ok_mix : forall T, Acc (fun u v => cred (mr_rd mr) glob Ft v u) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf F dA Ft mr glob) (E M) /\ envh (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [] <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) /\
      force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [])) /\
      ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [].
Proof. intros T HT. exact (halts_env_ok_mix_o (cred (mr_rd mr) glob Ft) HOc_k (twf F dA Ft mr glob) HTWc T (acc_kolt_Ocred _ _ _ T HT)). Qed.

Theorem halts_env_ok_mix_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf_nb F dA Ft mr glob) (E M) /\ envh (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [] <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) /\
      force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [])) /\
      ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [].
Proof. intros T HT. exact (halts_env_ok_mix_o O0 HOn_k (twf_nb F dA Ft mr glob) HTWn T (acc_kolt_O0 _ _ _ T HT)). Qed.

Theorem halts_apply_ok_mix : forall T, Acc (fun u v => cred (mr_rd mr) glob Ft v u) T ->
  forall k (V : nat -> tvalue) (A : nat -> list tvalue) M0 u as_,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tle (V M) (V M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> twf F dA Ft mr glob (V M) /\ hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (V M) /\
                          Forall (twf F dA Ft mr glob) (A M) /\ Forall (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdec (V M0) u -> tdecs (A M0) as_ -> mkIApps u as_ = T ->
    exists h, forall M n, h <= M -> h <= n ->
      apply F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) (V M) (A M) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (apply F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) (V M) (A M)) /\
      ok_apply F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) (V M) (A M).
Proof. intros T HT. exact (halts_apply_ok_mix_o (cred (mr_rd mr) glob Ft) HOc_k (twf F dA Ft mr glob) HTWc T (acc_kolt_Ocred _ _ _ T HT)). Qed.

Theorem halts_apply_ok_mix_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) T ->
  forall k (V : nat -> tvalue) (A : nat -> list tvalue) M0 u as_,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tle (V M) (V M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> twf_nb F dA Ft mr glob (V M) /\ hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (V M) /\
                          Forall (twf_nb F dA Ft mr glob) (A M) /\ Forall (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdec (V M0) u -> tdecs (A M0) as_ -> mkIApps u as_ = T ->
    exists h, forall M n, h <= M -> h <= n ->
      apply F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) (V M) (A M) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (apply F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) (V M) (A M)) /\
      ok_apply F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) (V M) (A M).
Proof. intros T HT. exact (halts_apply_ok_mix_o O0 HOn_k (twf_nb F dA Ft mr glob) HTWn T (acc_kolt_O0 _ _ _ T HT)). Qed.

Theorem halts_eval_args_ok_mix : forall T, Acc (fun u v => cred (mr_rd mr) glob Ft v u) T ->
  forall k t (E A : nat -> list tvalue) M0 es as_,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> Forall (twf F dA Ft mr glob) (E M) /\ envh (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M) /\
                          Forall (twf F dA Ft mr glob) (A M) /\ Forall (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdecs (E M0) es -> tdecs (A M0) as_ -> mkIApps (dsubst es 0 t) as_ = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M)) /\
      force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M)) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M))) /\
      ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M).
Proof. intros T HT. exact (halts_eval_args_ok_mix_o (cred (mr_rd mr) glob Ft) HOc_k (twf F dA Ft mr glob) HTWc T (acc_kolt_Ocred _ _ _ T HT)). Qed.

Theorem halts_eval_args_ok_mix_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) T ->
  forall k t (E A : nat -> list tvalue) M0 es as_,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> Forall (twf_nb F dA Ft mr glob) (E M) /\ envh (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M) /\
                          Forall (twf_nb F dA Ft mr glob) (A M) /\ Forall (hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdecs (E M0) es -> tdecs (A M0) as_ -> mkIApps (dsubst es 0 t) as_ = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M)) /\
      force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M)) <> Tbot /\
      hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M))) /\
      ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t (E M) (A M).
Proof. intros T HT. exact (halts_eval_args_ok_mix_o O0 HOn_k (twf_nb F dA Ft mr glob) HTWn T (acc_kolt_O0 _ _ _ T HT)). Qed.

End None.

(** The single-table instance: [Ft := F], the thunk table empty. *)
Section Inst.
Variables (F : flags) (dA : gidx -> bool) (mr : mreadings) (gcode glob : gidx -> il) (ng : nat).
Hypothesis gcode_ok : forall g, f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true.
Hypothesis gbelow : glob_below F glob.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

Lemma leaf_slots : exists h0, forall M, h0 <= M -> forall g og p e th,
  gget ((fun _ : nat => PLeaf) M) g = Some (Tthunk (og, p, e) th) ->
  Thunk.force th <> Tbot /\ forall k, gidx_to_nat g < k -> hh2 (tlink F mr gr_none hk_none gcode k M) ((fun _ : nat => PLeaf) M) k (Thunk.force th).
Proof. exists 0. intros M _ g og p e th H. rewrite gget_leaf in H. discriminate. Qed.

Local Lemma envh_leaf : forall G k l rho, envh (hh G k) l rho -> envh (hh2 G PLeaf k) l rho.
Proof. intros G k l rho H i v Hi Hv. apply hh_hh2. exact (H i v Hi Hv). Qed.

Theorem eval_halts_ok_c : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t [] <> Tbot /\
    hh (tlink F mr gr_none hk_none gcode k M) k (whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t []) /\
    ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t [] [].
Proof.
  intros T HT k t Ed Hcl Hfx Hac.
  destruct (eval_halts_ok_mix F dA F mr gcode glob ng (fun _ => PLeaf) gcode_ok gbelow HdA (fun g Hg => Hg)
              (fun t u Hr => Hr) leaf_slots T HT k t Ed Hcl Hfx Hac) as [h Hh].
  exists h. intros M n H1 H2. destruct (Hh M n H1 H2) as (Ha & Hb & Hc).
  split; [exact Ha|]. split; [apply hh2_leaf; exact Hb|exact Hc].
Qed.

Theorem eval_halts_ok_c_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob F) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t [] <> Tbot /\
    hh (tlink F mr gr_none hk_none gcode k M) k (whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t []) /\
    ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t [] [].
Proof.
  intros T HT k t Ed Hcl Hfx Hac.
  destruct (eval_halts_ok_mix_h F dA F mr gcode glob ng (fun _ => PLeaf) gcode_ok gbelow HdA (fun g Hg => Hg)
              (fun t u Hr => Hr) leaf_slots T HT k t Ed Hcl Hfx Hac) as [h Hh].
  exists h. intros M n H1 H2. destruct (Hh M n H1 H2) as (Ha & Hb & Hc).
  split; [exact Ha|]. split; [apply hh2_leaf; exact Hb|exact Hc].
Qed.

Theorem eval_halts_c : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t [] <> Tbot /\
    hh (tlink F mr gr_none hk_none gcode k M) k (whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t []).
Proof.
  intros T HT k t Ed Hcl Hfx Hac.
  destruct (eval_halts_ok_c T HT k t Ed Hcl Hfx Hac) as [h Hh].
  exists h. intros M n H1 H2. destruct (Hh M n H1 H2) as (Ha & Hb & _). split; assumption.
Qed.

Theorem eval_halts_c_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob F) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t [] <> Tbot /\
    hh (tlink F mr gr_none hk_none gcode k M) k (whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t []).
Proof.
  intros T HT k t Ed Hcl Hfx Hac.
  destruct (eval_halts_ok_c_h T HT k t Ed Hcl Hfx Hac) as [h Hh].
  exists h. intros M n H1 H2. destruct (Hh M n H1 H2) as (Ha & Hb & _). split; assumption.
Qed.

Theorem halts_env_ok_c : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf F dA F mr glob) (E M) /\ envh (hh (tlink F mr gr_none hk_none gcode k M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [] <> Tbot /\
      hh (tlink F mr gr_none hk_none gcode k M) k (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) /\
      force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) <> Tbot /\
      hh (tlink F mr gr_none hk_none gcode k M) k (force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [])) /\
      ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [].
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  destruct (halts_env_ok_mix F dA F mr gcode glob ng (fun _ => PLeaf) gcode_ok gbelow HdA (fun g Hg => Hg)
              (fun t u Hr => Hr) leaf_slots T HT k t E M0 es Hm) as [h Hh]; try assumption.
  - intros M HM. destruct (Ho M HM) as [Hw He]. split; [exact Hw|apply envh_leaf; exact He].
  - exists h. intros M n H1 H2. destruct (Hh M n H1 H2) as (Ha & Hb & Hc & Hd' & He).
    split; [exact Ha|]. split; [apply hh2_leaf; exact Hb|]. split; [exact Hc|]. split; [apply hh2_leaf; exact Hd'|exact He].
Qed.

Theorem halts_env_ok_c_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob F) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf_nb F dA F mr glob) (E M) /\ envh (hh (tlink F mr gr_none hk_none gcode k M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [] <> Tbot /\
      hh (tlink F mr gr_none hk_none gcode k M) k (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) /\
      force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) <> Tbot /\
      hh (tlink F mr gr_none hk_none gcode k M) k (force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [])) /\
      ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [].
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  destruct (halts_env_ok_mix_h F dA F mr gcode glob ng (fun _ => PLeaf) gcode_ok gbelow HdA (fun g Hg => Hg)
              (fun t u Hr => Hr) leaf_slots T HT k t E M0 es Hm) as [h Hh]; try assumption.
  - intros M HM. destruct (Ho M HM) as [Hw He]. split; [exact Hw|apply envh_leaf; exact He].
  - exists h. intros M n H1 H2. destruct (Hh M n H1 H2) as (Ha & Hb & Hc & Hd' & He).
    split; [exact Ha|]. split; [apply hh2_leaf; exact Hb|]. split; [exact Hc|]. split; [apply hh2_leaf; exact Hd'|exact He].
Qed.

Theorem halts_env_c : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf F dA F mr glob) (E M) /\ envh (hh (tlink F mr gr_none hk_none gcode k M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [] <> Tbot /\
      hh (tlink F mr gr_none hk_none gcode k M) k (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) /\
      force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) <> Tbot /\
      hh (tlink F mr gr_none hk_none gcode k M) k (force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [])).
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  destruct (halts_env_ok_c T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac) as [h Hh].
  exists h. intros M n H1 H2. destruct (Hh M n H1 H2) as (Ha & Hb & Hc & Hd' & _). auto.
Qed.

Theorem halts_env_c_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob F) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf_nb F dA F mr glob) (E M) /\ envh (hh (tlink F mr gr_none hk_none gcode k M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [] <> Tbot /\
      hh (tlink F mr gr_none hk_none gcode k M) k (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) /\
      force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) []) <> Tbot /\
      hh (tlink F mr gr_none hk_none gcode k M) k (force_val (eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t (E M) [])).
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  destruct (halts_env_ok_c_h T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac) as [h Hh].
  exists h. intros M n H1 H2. destruct (Hh M n H1 H2) as (Ha & Hb & Hc & Hd' & _). auto.
Qed.

End Inst.
