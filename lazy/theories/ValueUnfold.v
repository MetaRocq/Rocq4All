(* Distributed under the terms of the MIT license. *)
(** * ValueUnfold.v — the machine-level δ step of the lazy (δ-off) value
    engine, and its soundness, generic over the flags

    The lazy engine builds values at the machine flags [F'] (in the
    instance [ValueOrigin.nodelta F], [F] the program's δ-on flags) with
    the link table of [F'] (at δ off no slot is a thunk, [link_off_ok]).
    A value whose readback is flexible at [F] ([ValueOrigin.iflex]: a
    δ-atom of [F] at the blocking position) is not a weak head at [F];
    [unf] is the kernel's [unfold_ref_with_args] followed by [whd_stack]
    (Rocq's [Conversion]; il2's prototype [unfold], bench
    [ValueProbe.unfold1]): the blocking bodied atom at the bottom of the
    accumulator spine is replaced by the [F']-value of its body, and the
    frames above it are re-run from the accumulators' OWN stored code and
    environments:
    - [Taccu (TAid g) args], [f_delta F g]: [apply (whnf (gcode g) []) args];
    - [Taccu (TAswitch ci pars pr sc brs env) args]: [sc] stepped to
      [sc'], the case code with its scrutinee [Irel #|env|] run in
      [env ++ [sc']] (the stored environment is shared, not re-suspended);
    - [Taccu (TAproj p sc) args]: [Iproj p (Irel 0)] in [[sc']];
    - [Taccu (TAfix r (Tpap fn pre true)) args]: [r] stepped to [r'],
      [apply fn (pre ++ r' :: args)] (the fixpoint re-entered: [GRABREC]
      tests the new recursive argument).
    Every result is forced ([force_val]).  Structural on the value; [None]:
    decline (no bodied atom at the bottom); [Some w]: stepped, [w = Tbot]
    when the fuel ran out (a recursive [Tbot] is propagated, so that the
    re-runs never see a [Tbot] on a stack: [ILLazyMono]'s bot-strict lists).

    DEPARTURE from the prototype: a thunk is stepped to its forced value
    ([Some (Thunk.force th)]).  At the top the engine's values are forced
    anyway; under [TAfix] the recursive argument is left unforced when fix
    is off or the argument irrelevant ([twa_fix]), and its readback (the
    payload's) may be flexible, so declining there would make [unf_decline]
    false.  Forcing is a reduction (the thunk invariant).

    - [unf_sound] (U1): a stepped non-[Tbot] value is well formed and
      decodes to a reduct at [F] of the input's decoding;
    - [unf_decline]/[unf_progress] (U2/U3): [unf] declines exactly never
      on a value whose readback is flexible at [F];
    - [unf_mono]/[unf_none_iff] (U4): monotone in the fuel and the table,
      and declining does not depend on them;
    - [link_off_ok] (U5): the δ-off link table is well formed. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv.
From IL2 Require ILLazySound ILLazyMono ILStepCalc.
From MetaRocq.Lazy Require LazyReadback LazyReadbackFacts ValueOrigin.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Local Arguments Thunk.force : simpl never.

(** ** 1. The step *)

Section Unf.
Variables (F F' : flags) (mr : mreadings) (gcode : nat -> il).

Fixpoint unf (n : nat) (G : gtab) (v : tvalue) {struct v} : option tvalue :=
  match v with
  | Tthunk _ th => Some (Thunk.force th)
  | Taccu (TAid g) args =>
      if f_delta F g then Some (force_val (apply F' mr n G (whnf F' mr n G (gcode g) []) args)) else None
  | Taccu (TAswitch ci pars pr sc brs env) args =>
      match unf n G sc with
      | Some sc' =>
          if is_bot sc' then Some Tbot
          else Some (force_val (eval F' mr n G (Icase ci pars pr (Irel (length env)) brs) (env ++ [sc']) args))
      | None => None
      end
  | Taccu (TAproj p sc) args =>
      match unf n G sc with
      | Some sc' => if is_bot sc' then Some Tbot else Some (force_val (eval F' mr n G (Iproj p (Irel 0)) [sc'] args))
      | None => None
      end
  | Taccu (TAfix r (Tpap fn pre true)) args =>
      match unf n G r with
      | Some r' => if is_bot r' then Some Tbot else Some (force_val (apply F' mr n G fn (pre ++ r' :: args)))
      | None => None
      end
  | _ => None
  end.

End Unf.

(** ** 2. Syntactic facts *)

Lemma app_head_mkIApps : forall l h, app_head (mkIApps h l) = app_head h.
Proof. induction l as [|a l IH]; intros h; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma mkIApps_inj : forall h1 h2 l1 l2, (forall f a, h1 <> Iapp f a) -> (forall f a, h2 <> Iapp f a) ->
  mkIApps h1 l1 = mkIApps h2 l2 -> h1 = h2 /\ l1 = l2.
Proof.
  intros h1 h2 l1 l2 H1 H2 E. pose proof (spine_mkIApps_head h1 l1 H1) as S1.
  rewrite E, (spine_mkIApps_head h2 l2 H2) in S1. injection S1 as -> ->. auto.
Qed.

Lemma dsubst_app_closed : forall es es' k t, forallb (iclosed 0) es' = true -> iclosed (length es + k) t = true ->
  dsubst (es ++ es') k t = dsubst es k t.
Proof.
  intros es es' k t Hc Ht. unfold dsubst. rewrite isubst_app by exact Hc.
  rewrite (isubst_closed (strip t) (length es + k) es'); [reflexivity|]. rewrite iclosed_strip. exact Ht.
Qed.

(** The re-run case code: the stored switch with the new scrutinee. *)
Lemma dsubst_switch_snoc : forall es u ci pars pr brs, forallb (iclosed 0) es = true -> iclosed 0 u = true ->
  switch_closed (length es) ci pars pr brs = true ->
  dsubst (es ++ [u]) 0 (Icase ci pars pr (Irel (length es)) brs) = switch_term es ci pars pr u brs.
Proof.
  intros es u ci pars pr brs Hes Hu Hc. rewrite dsubst_case.
  replace (dsubst (es ++ [u]) 0 (Irel (length es))) with u.
  2:{ unfold dsubst. cbn [strip isubst Nat.leb]. rewrite Nat.sub_0_r, nth_error_app2 by lia.
      rewrite Nat.sub_diag. reflexivity. }
  rewrite !switch_term_dsubst. rewrite dsubst_app_closed; [reflexivity| |].
  - cbn. rewrite Hu. reflexivity.
  - rewrite Nat.add_0_r. exact Hc.
Qed.

Lemma iclosed_switch_snoc : forall k ci pars pr brs, switch_closed k ci pars pr brs = true ->
  iclosed (S k) (Icase ci pars pr (Irel k) brs) = true.
Proof.
  intros k ci pars pr brs Hc. rewrite iclosed_case_scr. unfold switch_closed in Hc.
  rewrite (iclosed_up _ k (S k)) by (auto; lia). cbn. apply Nat.ltb_lt. lia.
Qed.

Lemma drop_lams_lam : forall k t, k < tnest_arity t -> is_lam (LazyReadback.drop_lams k t) = true.
Proof.
  induction k as [|k IH]; intros t Hk; destruct t; cbn in *; try lia; auto.
  apply IH. lia.
Qed.

Lemma dsubst_lam_head : forall es k t, is_lam t = true -> app_head (dsubst es k t) = dsubst es k t /\ is_lam (dsubst es k t) = true.
Proof. intros es k t H. destruct t; try discriminate. unfold dsubst. cbn. auto. Qed.

Lemma fd_rarg_fix_dec : forall es mfix i d, nth_error mfix i = Some d ->
  exists d', nth_error (ILStepCalc.fix_dec es mfix) i = Some d' /\ fd_rarg d' = fd_rarg d.
Proof.
  intros es mfix i d E. unfold ILStepCalc.fix_dec. rewrite nth_error_map, E. cbn.
  destruct d as [[[na ty] ra] b]. eexists. split; reflexivity.
Qed.

Lemma fix_dec_nth : forall es mfix i d', nth_error (ILStepCalc.fix_dec es mfix) i = Some d' ->
  exists d, nth_error mfix i = Some d /\ fd_rarg d' = fd_rarg d.
Proof.
  intros es mfix i d' E. unfold ILStepCalc.fix_dec in E. rewrite nth_error_map in E.
  destruct (nth_error mfix i) as [d|]; [|discriminate]. cbn in E. injection E as <-.
  exists d. split; [reflexivity|]. destruct d as [[[na ty] ra] b]. reflexivity.
Qed.

(** The machine's order is reflexive ([ValueOps.tle_refl], repeated here
    to keep this file below the value engine). *)
Fixpoint tle_refl (v : tvalue) {struct v} : ILLazyMono.tle v v :=
  let go := fix go (l : list tvalue) : ILLazyMono.tles l l :=
    match l with
    | [] => ILLazyMono.tles_nil
    | x :: l => ILLazyMono.tles_cons x x l l (tle_refl x) (fun h => h) (go l)
    end in
  match v with
  | Tclos t rho => ILLazyMono.tle_clos t rho rho (go rho)
  | Tpap f args skip => ILLazyMono.tle_pap f f args args skip (tle_refl f) (go args)
  | Tfix mfix rho i => ILLazyMono.tle_fix mfix rho rho i (go rho)
  | Tthunk ope th =>
      match ope with
      | (og, p, e) => ILLazyMono.tle_thunk og p e e th th (go e) (tle_refl (Thunk.force th))
      end
  | Tblock r np bt prho fs => ILLazyMono.tle_block r np bt prho prho fs fs (go prho) (go fs)
  | Tprod na vA vB => ILLazyMono.tle_prod na vA vA vB vB (tle_refl vA) (tle_refl vB)
  | Taccu a args => ILLazyMono.tle_accu a a args args (tle_atom_refl a) (go args)
  | Tbot => ILLazyMono.tle_bot Tbot
  end
with tle_atom_refl (a : tatom) {struct a} : ILLazyMono.tle_atom a a :=
  let go := fix go (l : list tvalue) : ILLazyMono.tles l l :=
    match l with
    | [] => ILLazyMono.tles_nil
    | x :: l => ILLazyMono.tles_cons x x l l (tle_refl x) (fun h => h) (go l)
    end in
  match a with
  | TAid g => ILLazyMono.tla_id g
  | TActor r => ILLazyMono.tla_ctor r
  | TAclos v => ILLazyMono.tla_clos v v (tle_refl v)
  | TAlet na d A b rho => ILLazyMono.tla_let na d A b rho rho (go rho)
  | TAfix r fp => ILLazyMono.tla_fix r r fp fp (tle_refl r) (tle_refl fp)
  | TAproj p v => ILLazyMono.tla_proj p v v (tle_refl v)
  | TAswitch ci pars pr v brs rho => ILLazyMono.tla_switch ci pars pr v v brs rho rho (tle_refl v) (go rho)
  | TAapp v => ILLazyMono.tla_app v v (tle_refl v)
  end.

Fixpoint tles_refl (l : list tvalue) : ILLazyMono.tles l l :=
  match l with
  | [] => ILLazyMono.tles_nil
  | x :: l => ILLazyMono.tles_cons x x l l (tle_refl x) (fun h => h) (tles_refl l)
  end.

(** ** 3. Flexible terms *)

Section FlexFacts.
Variable F : flags.
Local Abbreviation iflex := (ValueOrigin.iflex F).

Definition flexh (h : il) : bool :=
  match h with Iatom _ | Iproj _ _ | Icase _ _ _ _ _ | Ifix _ _ => true | _ => false end.

Lemma iflex_head : forall x, iflex x -> flexh (app_head x) = true.
Proof. induction 1; rewrite app_head_mkIApps; reflexivity. Qed.

Lemma not_iflex_head : forall x, flexh (app_head x) = false -> ~ iflex x.
Proof. intros x H Hx. apply iflex_head in Hx. congruence. Qed.

Lemma iflex_inv : forall x, iflex x -> forall h l, x = mkIApps h l -> (forall f a, h <> Iapp f a) ->
  match h with
  | Iatom g => f_delta F g = true
  | Iproj _ c => iflex c
  | Icase _ _ _ c _ => iflex c
  | Ifix mfix i => exists d a, nth_error mfix i = Some d /\ nth_error l (fd_rarg d) = Some a /\ iflex a
  | _ => False
  end.
Proof.
  intros x Hx h l E Hh. destruct Hx as [g args Hg|p c args Hc|ci pars pr c brs args Hc|mfix i d args a Ed Ea Ha];
    apply mkIApps_inj in E as [<- <-]; try exact Hh; try (intros ? ? ?; discriminate); auto.
  eauto.
Qed.

End FlexFacts.

(** ** 4. Soundness (U1) *)

Section Sound.
Variables (rd : readings) (glob : nat -> il) (F F' : flags) (mr : mreadings) (gcode : nat -> il) (ng : nat).
Hypothesis Emr : mr_rd mr = rd.
Hypothesis Hle : ValueOrigin.flags_le F' F.
Hypothesis Hgcode : forall g, f_delta F g = true -> strip (gcode g) = glob g /\ iscoped ng 0 (gcode g) = true.

Local Abbreviation twf := (ILLazyInv.twf F' mr glob).
Local Abbreviation unf := (unf F F' mr gcode).

Local Abbreviation R := (ired (mr_rd mr) glob F).

Lemma up : forall t u, ired (mr_rd mr) glob F' t u -> R t u.
Proof. exact (ValueOrigin.ired_mono_flags (mr_rd mr) glob F' F Hle). Qed.

(** A re-run's result, forced: well formed, a reduct of the run's input. *)
Lemma rerun_force : forall w T, twf w -> force_val w <> Tbot ->
  (exists u, tdec w u /\ R T u) ->
  twf (force_val w) /\ exists U, tdec (force_val w) U /\ R T U.
Proof.
  intros w T Hw Hne (u & Hu & HT). destruct (ILLazySound.force_val_sound F' mr glob w Hw Hne) as (Hw' & _ & Hd).
  split; [exact Hw'|]. destruct (Hd u Hu) as (U & HU & HR). exists U. split; [exact HU|].
  eapply ired_trans; [exact HT|exact (up _ _ HR)].
Qed.

Lemma unf_sound_mr : forall n G v X w, gtab_ok F' mr glob G -> twf v -> tdec v X -> unf n G v = Some w -> w <> Tbot ->
  twf w /\ exists U, tdec w U /\ R X U.
Proof.
  intros n G v X w HG. revert v X w. fix IH 1. intros v X w Hw Hd E Hne.
  destruct v as [t rho|f args skip|mfix rho i|[[og p] e] th|r np bt prho fs|na vA vB|a args|];
    cbn [unf] in E; try discriminate.
  - (* a thunk: its forced value *)
    apply ILLazySound.Some_inj in E. subst w. inversion Hw as [| | |og' p' e' th' He Hog Hth| | |]; subst.
    destruct Hth as [Hb|(Hw' & _ & Hd')]; [contradiction|]. split; [exact Hw'|].
    destruct (Hd' X Hd) as (U & HU & HR). exists U. split; [exact HU|exact (up _ _ HR)].
  - inversion Hw as [| | | | | |a' args' Ha Hargs]; subst.
    inversion Hd as [| | | | | | |a' args' ta ts Hda Hts]; subst.
    destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; try discriminate.
    + (* δ *)
      destruct (f_delta F g) eqn:Ed; [|discriminate]. injection E as <-.
      inversion Hda; subst.
      destruct (Hgcode g Ed) as [Hstrip Hsc]. unfold iscoped in Hsc.
      apply andb_prop in Hsc as [Hsc _]. apply andb_prop in Hsc as [Hc Hf].
      assert (Hw0 : whnf F' mr n G (gcode g) [] <> Tbot).
      { intros E0. apply Hne. rewrite E0, (ILLazySound.apply_bot F' mr). reflexivity. }
      destruct (ILLazySound.whnf_sound F' mr glob n G (gcode g) [] HG (Forall_nil _) Hc Hf Hw0) as (Hw0w & _ & Hd0).
      destruct (Hd0 [] tds_nil) as (u0 & Hu0 & Hr0). unfold dsubst in Hr0. rewrite isubst_nil, Hstrip in Hr0.
      pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
      destruct (ILLazySound.apply_sound F' mr glob n G _ args HG Hw0w Hargs Hne1) as [Hw1 Hd1].
      apply rerun_force; [exact Hw1|exact Hne|].
      destruct (Hd1 u0 ts Hu0 Hts) as (u1 & Hu1 & Hr1). exists u1. split; [exact Hu1|].
      eapply ired_trans; [|exact (up _ _ Hr1)].
      eapply ired_trans; [|apply ired_mkIApps_head; exact (up _ _ Hr0)].
      apply ired_mkIApps_head, ired_step, cr_head; [apply ih_delta; exact Ed|reflexivity].
    + (* a fixpoint blocked on its recursive argument *)
      destruct fp as [| f pre [|] | | | | | |]; try discriminate.
      destruct (unf n G r) as [r'|] eqn:Er; [|discriminate].
      destruct (is_bot r') eqn:Eb; [injection E as <-; contradiction|]. injection E as <-.
      inversion Ha as [| | | |r0 mfix rho i pre0 d Hr Hfn Hpre Ed Hlen Hst| | |]; subst.
      inversion Hda as [| | | |r0 fp0 tr tfp Hdr Hdfp| | |]; subst.
      inversion Hdfp as [|f0 pre1 skip0 tf tpre Hdf Hdpre| | | | | |]; subst.
      destruct (IH r tr r' Hr Hdr Er (ILLazySound.is_bot_false _ Eb)) as (Hr' & U' & HU' & HrU').
      pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
      assert (Hall : Forall twf (pre ++ r' :: args)) by (apply Forall_app; split; [exact Hpre|constructor; assumption]).
      destruct (ILLazySound.apply_sound F' mr glob n G _ _ HG Hfn Hall Hne1) as [Hw1 Hd1].
      apply rerun_force; [exact Hw1|exact Hne|].
      destruct (Hd1 tf (tpre ++ U' :: ts) Hdf (tdecs_app _ _ _ _ Hdpre (tds_cons _ _ _ _ HU' Hts))) as (u1 & Hu1 & Hr1).
      exists u1. split; [exact Hu1|]. rewrite mkIApps_app in Hr1. cbn [mkIApps] in Hr1.
      eapply ired_trans; [|exact (up _ _ Hr1)].
      apply ired_mkIApps_head, ired_app_r. exact HrU'.
    + (* a projection *)
      destruct (unf n G sc) as [sc'|] eqn:Esc; [|discriminate].
      destruct (is_bot sc') eqn:Eb; [injection E as <-; contradiction|]. injection E as <-.
      inversion Ha as [| | | | |p0 sc0 Hsc Hnt Hpf| |]; subst.
      inversion Hda as [| | | | |p0 sc0 tsc Hdsc| |]; subst.
      destruct (IH sc tsc sc' Hsc Hdsc Esc (ILLazySound.is_bot_false _ Eb)) as (Hsc' & U' & HU' & HrU').
      pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
      destruct (ILLazySound.eval_sound F' mr glob n G (Iproj p (Irel 0)) [sc'] args HG
        (Forall_cons _ Hsc' (Forall_nil _)) Hargs eq_refl eq_refl Hne1) as [Hw1 Hd1].
      apply rerun_force; [exact Hw1|exact Hne|].
      destruct (Hd1 [U'] ts (tds_cons _ _ _ _ HU' tds_nil) Hts) as (u1 & Hu1 & Hr1).
      exists u1. split; [exact Hu1|]. unfold dsubst in Hr1. cbn [strip isubst Nat.leb Nat.sub nth_error] in Hr1.
      eapply ired_trans; [|exact (up _ _ Hr1)].
      apply ired_mkIApps_head, ired_proj. exact HrU'.
    + (* a match *)
      destruct (unf n G sc) as [sc'|] eqn:Esc; [|discriminate].
      destruct (is_bot sc') eqn:Eb; [injection E as <-; contradiction|]. injection E as <-.
      inversion Ha as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 Hsc Hnt Hio Henv Hcl Hfx|]; subst.
      inversion Hda as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 tsc es Hdsc Hes Hcl'|]; subst.
      destruct (IH sc tsc sc' Hsc Hdsc Esc (ILLazySound.is_bot_false _ Eb)) as (Hsc' & U' & HU' & HrU').
      pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
      assert (Henv' : Forall twf (env ++ [sc'])) by (apply Forall_app; split; [exact Henv|constructor; [exact Hsc'|constructor]]).
      assert (Hc1 : iclosed (length (env ++ [sc'])) (Icase ci pars pr (Irel (length env)) brs) = true).
      { rewrite length_app, Nat.add_comm. apply iclosed_switch_snoc. exact Hcl. }
      assert (Hf1 : ifix_ok (Icase ci pars pr (Irel (length env)) brs) = true).
      { rewrite ILLazySound.ifix_ok_case_scr, Hfx. reflexivity. }
      destruct (ILLazySound.eval_sound F' mr glob n G _ _ args HG Henv' Hargs Hc1 Hf1 Hne1) as [Hw1 Hd1].
      apply rerun_force; [exact Hw1|exact Hne|].
      destruct (Hd1 (es ++ [U']) ts (tdecs_app _ _ _ _ Hes (tds_cons _ _ _ _ HU' tds_nil)) Hts) as (u1 & Hu1 & Hr1).
      exists u1. split; [exact Hu1|].
      rewrite (tdecs_length _ _ Hes), dsubst_switch_snoc in Hr1.
      2:{ exact (tdecs_closed _ _ Hes). }
      2:{ exact (tdec_closed _ _ HU'). }
      2:{ rewrite <- (tdecs_length _ _ Hes). exact Hcl. }
      eapply ired_trans; [|exact (up _ _ Hr1)].
      apply ired_mkIApps_head. unfold switch_term. apply ired_case_scr. exact HrU'.
Qed.

Theorem unf_sound : forall n G v X w, gtab_ok F' mr glob G -> twf v -> tdec v X -> unf n G v = Some w -> w <> Tbot ->
  twf w /\ exists U, tdec w U /\ ired rd glob F X U.
Proof. rewrite <- Emr. exact unf_sound_mr. Qed.

End Sound.

(** ** 5. Declining (U2, U3) *)

Section ReadbackFacts.
Import LazyReadback.

Lemma trbw_aid g : trbw_atom (TAid g) = Some (Iatom g).
Proof. reflexivity. Qed.
Lemma trbw_actor r : trbw_atom (TActor r) = Some (Ictor r).
Proof. reflexivity. Qed.
Lemma trbw_aclos v : trbw_atom (TAclos v) = trbw v.
Proof. reflexivity. Qed.
Lemma trbw_aapp v : trbw_atom (TAapp v) = trbw v.
Proof. reflexivity. Qed.
Lemma trbw_aproj p v : trbw_atom (TAproj p v) = match trbw v with Some t => Some (Iproj p t) | None => None end.
Proof. reflexivity. Qed.

End ReadbackFacts.

Lemma dsubst_is_lam : forall es k t, is_lam t = true -> is_lam (dsubst es k t) = true.
Proof. intros es k t H. destruct t; try discriminate. reflexivity. Qed.

Section Decline.
Variables (glob : nat -> il) (F F' : flags) (mr : mreadings) (gcode : nat -> il).
Local Abbreviation twf := (ILLazyInv.twf F' mr glob).
Local Abbreviation unf := (unf F F' mr gcode).
Local Abbreviation iflex := (ValueOrigin.iflex F).

Lemma lam_spine_not_iflex : forall t ts, is_lam t = true -> ~ iflex (mkIApps t ts).
Proof.
  intros t ts H. apply not_iflex_head. rewrite app_head_mkIApps. destruct t; try discriminate. reflexivity.
Qed.

Lemma lam_not_iflex : forall t, is_lam t = true -> ~ iflex t.
Proof. intros t H. exact (lam_spine_not_iflex t [] H). Qed.

Ltac flex_inv H :=
  let Hi := fresh "Hi" in
  pose proof (iflex_inv F _ H _ _ eq_refl ltac:(intros ? ? ?; unfold switch_term; discriminate)) as Hi;
  unfold switch_term in Hi; cbn iota beta in Hi.

Theorem unf_decline : forall n G v, twf v -> unf n G v = None ->
  forall x, LazyReadback.trbw v = Some x -> ~ iflex x.
Proof.
  intros n G. fix IH 1. intros v Hw E x Hx Hfl.
  destruct v as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|].
  - rewrite LazyReadbackFacts.trbw_clos in Hx. destruct (LazyReadback.trbws rho) as [es|]; [|discriminate].
    injection Hx as <-. inversion Hw as [? ? _ _ _ Hl| | | | | |]; subst.
    exact (lam_not_iflex _ (dsubst_is_lam _ _ _ Hl) Hfl).
  - inversion Hw as [|? ? ? Hf Hargs Hp| | | | |]; subst.
    rewrite LazyReadbackFacts.trbw_pap in Hx. destruct (LazyReadback.trbws args) as [ts|] eqn:Ets; [|discriminate].
    destruct f as [t rho|f0 a0 s0|mfix rho i|ope th|r np bt prho fs|na vA vB|a0 l0|]; cbn [pap_ok] in Hp; try contradiction.
    + destruct Hp as (-> & _ & Hlt). destruct (LazyReadback.trbws rho) as [es|]; [|discriminate].
      rewrite (proj2 (Nat.ltb_lt _ _) Hlt) in Hx. injection Hx as <-.
      exact (lam_not_iflex _ (dsubst_is_lam _ _ _ (drop_lams_lam _ _ Hlt)) Hfl).
    + destruct Hp as (d & Ed & Hs). destruct skip.
      * destruct Hs as (_ & _ & _ & (a & Ea & _) & Hlt).
        destruct (LazyReadback.trbws rho) as [es|]; [|discriminate]. rewrite Ed in Hx.
        assert (Hr : fd_rarg d < length args) by (apply nth_error_Some; congruence).
        rewrite (proj2 (Nat.ltb_lt _ _) Hr), (proj2 (Nat.ltb_lt _ _) Hlt) in Hx. cbn [andb] in Hx.
        injection Hx as <-. exact (lam_not_iflex _ (dsubst_is_lam _ _ _ (drop_lams_lam _ _ Hlt)) Hfl).
      * cbv beta iota in Hx. rewrite LazyReadbackFacts.trbw_fix in Hx.
        destruct (LazyReadback.trbws rho) as [es|]; [|discriminate]. injection Hx as <-.
        rewrite ILStepCalc.dsubst_fix in Hfl. flex_inv Hfl.
        destruct Hi as (d' & a & Ed' & Ea & _). destruct (fix_dec_nth _ _ _ _ Ed') as (d0 & Ed0 & Hra).
        rewrite Ed in Ed0. injection Ed0 as <-. rewrite Hra in Ea.
        assert (Hlt : fd_rarg d < length ts) by (apply nth_error_Some; congruence). rewrite (LazyReadbackFacts.trbws_length _ _ Ets) in Hlt. lia.
  - rewrite LazyReadbackFacts.trbw_fix in Hx. destruct (LazyReadback.trbws rho) as [es|]; [|discriminate].
    injection Hx as <-. rewrite ILStepCalc.dsubst_fix in Hfl. change (Ifix ?m i) with (mkIApps (Ifix m i) []) in Hfl.
    flex_inv Hfl. destruct Hi as (d & a & _ & Ea & _). destruct (fd_rarg d); discriminate.
  - discriminate.
  - rewrite LazyReadbackFacts.trbw_blk in Hx. destruct (LazyReadback.trbws prho); [|discriminate].
    destruct (LazyReadback.trbws fs); [|discriminate]. injection Hx as <-.
    revert Hfl. apply not_iflex_head. rewrite app_head_mkIApps. reflexivity.
  - rewrite LazyReadbackFacts.trbw_prod in Hx. destruct (LazyReadback.trbw vA); [|discriminate].
    destruct (LazyReadback.trbw vB) as [[]|]; try discriminate. injection Hx as <-.
    revert Hfl. apply not_iflex_head. reflexivity.
  - rewrite LazyReadbackFacts.trbw_accu in Hx. destruct (LazyReadback.trbw_atom a) as [ta|] eqn:Eta; [|discriminate].
    destruct (LazyReadback.trbws args) as [ts|] eqn:Ets; [|discriminate]. injection Hx as <-.
    inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
    destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0].
    + cbn [unf] in E. destruct (f_delta F g) eqn:Ed; [discriminate|].
      rewrite trbw_aid in Eta. injection Eta as <-. flex_inv Hfl. congruence.
    + rewrite trbw_actor in Eta. injection Eta as <-.
      revert Hfl. apply not_iflex_head. rewrite app_head_mkIApps. reflexivity.
    + inversion Ha as [| |t rho _ Hc| | | | |]; subst. inversion Hc as [? ? _ _ _ Hl| | | | | |]; subst.
      rewrite trbw_aclos, LazyReadbackFacts.trbw_clos in Eta.
      destruct (LazyReadback.trbws rho) as [es|]; [|discriminate]. injection Eta as <-.
      exact (lam_spine_not_iflex _ _ (dsubst_is_lam _ _ _ Hl) Hfl).
    + rewrite LazyReadbackFacts.trbw_alet in Eta. destruct (LazyReadback.trbws env) as [es|]; [|discriminate].
      injection Eta as <-. revert Hfl. apply not_iflex_head. rewrite app_head_mkIApps. reflexivity.
    + inversion Ha as [| | | |r0 mfix rho i pre d Hr Hfn Hpre Ed Hlen Hst| | |]; subst.
      cbn [unf] in E. destruct (unf n G r) as [r'|] eqn:Er; [destruct (is_bot r'); discriminate|].
      rewrite LazyReadbackFacts.trbw_afix in Eta. destruct (LazyReadback.trbw r) as [tr|] eqn:Etr; [|discriminate].
      cbv beta iota in Eta. rewrite LazyReadbackFacts.trbw_fix in Eta.
      destruct (LazyReadback.trbws rho) as [es|]; [|discriminate].
      destruct (LazyReadback.trbws pre) as [tpre|] eqn:Etpre; [|discriminate]. injection Eta as <-.
      rewrite ILStepCalc.dsubst_fix in Hfl.
      replace (mkIApps (Iapp (mkIApps (Ifix (ILStepCalc.fix_dec es mfix) i) tpre) tr) ts)
        with (mkIApps (Ifix (ILStepCalc.fix_dec es mfix) i) (tpre ++ tr :: ts)) in Hfl
        by (rewrite mkIApps_app; reflexivity).
      flex_inv Hfl. destruct Hi as (d' & a & Ed' & Ea & Hfa).
      destruct (fix_dec_nth _ _ _ _ Ed') as (d0 & Ed0 & Hra). rewrite Ed in Ed0. injection Ed0 as <-.
      rewrite Hra, <- Hlen, <- (LazyReadbackFacts.trbws_length _ _ Etpre), nth_error_app2, Nat.sub_diag in Ea by lia.
      cbn in Ea. injection Ea as <-. exact (IH r Hr Er tr Etr Hfa).
    + inversion Ha as [| | | | |p0 sc0 Hsc Hnt Hpf| |]; subst.
      cbn [unf] in E. destruct (unf n G sc) as [sc'|] eqn:Esc; [destruct (is_bot sc'); discriminate|].
      rewrite trbw_aproj in Eta. destruct (LazyReadback.trbw sc) as [tsc|] eqn:Etsc; [|discriminate].
      injection Eta as <-. flex_inv Hfl. exact (IH sc Hsc Esc tsc Etsc Hi).
    + inversion Ha as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 Hsc Hnt Hio Henv Hcl Hfx|]; subst.
      cbn [unf] in E. destruct (unf n G sc) as [sc'|] eqn:Esc; [destruct (is_bot sc'); discriminate|].
      rewrite LazyReadbackFacts.trbw_aswitch in Eta. destruct (LazyReadback.trbw sc) as [tsc|] eqn:Etsc; [|discriminate].
      destruct (LazyReadback.trbws env) as [es|]; [|discriminate]. injection Eta as <-.
      flex_inv Hfl. exact (IH sc Hsc Esc tsc Etsc Hi).
    + inversion Ha as [| | | | | | |na vA vB Hp]; subst.
      rewrite trbw_aapp, LazyReadbackFacts.trbw_prod in Eta. destruct (LazyReadback.trbw vA); [|discriminate].
      destruct (LazyReadback.trbw vB) as [[]|]; try discriminate. injection Eta as <-.
      revert Hfl. apply not_iflex_head. rewrite app_head_mkIApps. reflexivity.
  - discriminate.
Qed.

Corollary unf_progress : forall v x, twf v -> LazyReadback.trbw v = Some x -> iflex x ->
  forall n G, unf n G v <> None.
Proof. intros v x Hw Hx Hfl n G E. exact (unf_decline n G v Hw E x Hx Hfl). Qed.

End Decline.

(** ** 6. Monotonicity in the fuel and the table (U4) *)

Section Mono.
Variables (F F' : flags) (mr : mreadings) (gcode : nat -> il).
Local Abbreviation unf := (unf F F' mr gcode).

Lemma tles_snoc_one : forall l h h', ILLazyMono.tle h h' -> (h = Tbot -> h' = Tbot) ->
  ILLazyMono.tles (l ++ [h]) (l ++ [h']).
Proof.
  intros l h h' H Hb. apply ILLazyMono.tles_app; [apply tles_refl|]. constructor; [exact H|exact Hb|constructor].
Qed.

Theorem unf_mono : forall n n' G G' v w, n <= n' -> ILLazyMono.gtle G G' ->
  unf n G v = Some w -> exists w', unf n' G' v = Some w' /\ ILLazyMono.tle w w'.
Proof.
  intros n n' G G' v w Hn HG. revert v w. fix IH 1. intros v w E.
  destruct v as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|];
    cbn [unf] in E |- *; try discriminate.
  - apply ILLazySound.Some_inj in E. subst w. eexists. split; [reflexivity|apply tle_refl].
  - destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; try discriminate.
    + destruct (f_delta F g); [|discriminate]. apply ILLazySound.Some_inj in E. subst w.
      eexists. split; [reflexivity|]. apply ILLazyMono.tle_force_val, ILLazyMono.apply_mono;
        [exact Hn|exact HG|apply ILLazyMono.whnf_mono; [exact Hn|exact HG|constructor]|apply tles_refl].
    + destruct fp as [| f pre [|] | | | | | |]; try discriminate.
      destruct (unf n G r) as [r'|] eqn:Er; [|discriminate].
      destruct (IH r r' Er) as (r'' & Er' & Hle). rewrite Er'. destruct (is_bot r') eqn:Eb.
      * apply ILLazySound.Some_inj in E. subst w. destruct (is_bot r''); (eexists; split; [reflexivity|constructor]).
      * rewrite (ILLazyMono.tle_is_bot _ _ Hle Eb). apply ILLazySound.Some_inj in E. subst w.
        eexists. split; [reflexivity|]. apply ILLazyMono.tle_force_val, ILLazyMono.apply_mono;
          [exact Hn|exact HG|apply tle_refl|].
        apply ILLazyMono.tles_app; [apply tles_refl|]. constructor; [exact Hle| |apply tles_refl].
        intros E0. rewrite E0 in Eb. discriminate.
    + destruct (unf n G sc) as [sc'|] eqn:Esc; [|discriminate].
      destruct (IH sc sc' Esc) as (sc'' & Esc' & Hle). rewrite Esc'. destruct (is_bot sc') eqn:Eb.
      * apply ILLazySound.Some_inj in E. subst w. destruct (is_bot sc''); (eexists; split; [reflexivity|constructor]).
      * rewrite (ILLazyMono.tle_is_bot _ _ Hle Eb). apply ILLazySound.Some_inj in E. subst w.
        eexists. split; [reflexivity|]. apply ILLazyMono.tle_force_val, ILLazyMono.eval_mono;
          [exact Hn|exact HG| |apply tles_refl].
        apply (tles_snoc_one []); [exact Hle|]. intros E0. rewrite E0 in Eb. discriminate.
    + destruct (unf n G sc) as [sc'|] eqn:Esc; [|discriminate].
      destruct (IH sc sc' Esc) as (sc'' & Esc' & Hle). rewrite Esc'. destruct (is_bot sc') eqn:Eb.
      * apply ILLazySound.Some_inj in E. subst w. destruct (is_bot sc''); (eexists; split; [reflexivity|constructor]).
      * rewrite (ILLazyMono.tle_is_bot _ _ Hle Eb). apply ILLazySound.Some_inj in E. subst w.
        eexists. split; [reflexivity|]. apply ILLazyMono.tle_force_val, ILLazyMono.eval_mono;
          [exact Hn|exact HG| |apply tles_refl].
        apply tles_snoc_one; [exact Hle|]. intros E0. rewrite E0 in Eb. discriminate.
Qed.

(** Declining is a property of the value alone. *)
Theorem unf_none_indep : forall n n' G G' v, unf n G v = None -> unf n' G' v = None.
Proof.
  intros n n' G G'. fix IH 1. intros v E.
  destruct v as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|];
    cbn [unf] in E |- *; try reflexivity; try discriminate.
  destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; try reflexivity.
  - destruct (f_delta F g); [discriminate|reflexivity].
  - destruct fp as [| f pre [|] | | | | | |]; try reflexivity.
    destruct (unf n G r) as [r'|] eqn:Er; [destruct (is_bot r'); discriminate|]. rewrite (IH r Er). reflexivity.
  - destruct (unf n G sc) as [sc'|] eqn:Esc; [destruct (is_bot sc'); discriminate|]. rewrite (IH sc Esc). reflexivity.
  - destruct (unf n G sc) as [sc'|] eqn:Esc; [destruct (is_bot sc'); discriminate|]. rewrite (IH sc Esc). reflexivity.
Qed.

Corollary unf_none_iff : forall n n' G G' v, unf n G v = None <-> unf n' G' v = None.
Proof. intros. split; apply unf_none_indep. Qed.

End Mono.

(** ** 7. The δ-off link table (U5) *)

Theorem link_off_ok : forall F mr glob gcode ng n,
  gtab_ok (ValueOrigin.nodelta F) mr glob (tlink (ValueOrigin.nodelta F) mr gcode ng n).
Proof.
  intros F mr glob gcode ng n. apply ILLazySound.tlink_ok. intros g _ Hd.
  unfold ValueOrigin.nodelta in Hd. cbn in Hd. discriminate.
Qed.
