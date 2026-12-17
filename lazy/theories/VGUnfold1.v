(* Distributed under the terms of the MIT license. *)
(** * VGUnfold1.v — the lazy-δ engine's [unfold1] and its clauses
    (WP-V2 §14, D4; WP-V6a: the full weak head)

    WP-V6a (variant β, plan [lazy/gates/WP-V6a-plan.md] §3.1): [unfold1]
    is the kernel's flex-vs-rigid step, [unfold_ref_with_args] followed by
    [whd_stack] at ALL flags ([conversion.ml:584-591]; il2's
    [unfold_full], [il2proto.ml:1647-1663]): [vunf] =
    [ValueUnfold.unf] at the program's δ-ON flags with the δ-on link table
    [vp_Gon] (built once at [load], [Thunk]-memoised: each constant's
    δ-on weak head is computed once per program) as the body table and as
    the run's table, so the frames above the blocking atom are re-run by
    the machine at δ on and what that run builds forces at δ on; [vul]
    iterates [vunf] (a δ-off suspension met by the δ-on run is stepped by
    the next round), on a decline runs the instance's [whnf] ([vwhnfc]:
    cofixpoint steps) and continues if that exposes a δ redex.  [None]
    from the first [vunf]: decline ([Some None], today's); [Tbot]: fuel
    ([None]).  The loop's counter is the driver's fuel, only peeled.

    DEPARTURE (kept from v6, narrowed by WP-V7 fix 2c): the answer is
    tested at the exit ([vexit_ok]), a value failing it answers [None]
    (fuel).  Reason: [unfold1_mono] has no hypothesis on [v]; see
    [vul_decline_exit]/[vul_mono]: a declined intermediate value carries
    over to a [tle]-bigger one only if the positions [vunf] and [vstep]
    read are defined.  The test reads only the spine ([vspine_ok]: no
    [Tbot] at a stuck projection's, match's or fixpoint's scrutinee) and,
    only where [vstep] reads the value back ([vcofix_possible]), whether
    that readback is defined ([vdef]).  Every held value passes it
    ([trbw_exit] with [trbw_total]).  Cost: the spine's length, as the
    kernel's head-and-stack decision (WP-V7: it was one readback, then one
    whole-value walk, both exponential on shared values).

    Clauses (under [spec_env], [holds] := [vholds]):
    - [unfold1c_holds]: the answer holds a term convertible to the held
      one, [(whnf_s + vflex_head) × ¬vcofix_head] ([vul_holds]: each
      round's [vunf_holds], the exit's [whnfc_holds]);
    - [unfold1c_rigid]: a decline on a held fixed point of [vwhnfc] is on a
      [whnf_s] term that is not [vflex7] (U2: the readback is not [iflex];
      δ off: [ihnf_nodelta_split]; M-e);
    - [unfold1c_progress] (v6.13): its contrapositive;
    - [unfold1c_mono]: U4 from a [tle]-smaller start ([unf_mono_tle],
      [unf_none_tle], [vwhnfc_tle]), the same table at both fuels. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontFacts LazyFrontOk LazyReadback LazyReadbackFacts
  LazyEngineProofs ValueUnfold.
From MetaRocq.Lazy Require Import ValueOrigin ValueRep Red1aMeta VGInstance VGOps VGWhnf.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The operation *)

(** WP-V6a (variant β, the kernel's [unfold_ref_with_args] + [whd_stack]
    at ALL flags, [conversion.ml:584-591]; il2's [unfold_full]): one step
    is [ValueUnfold.unf] at the program's δ-on flags, with the δ-on link
    table [vp_Gon] as the body table (the blocking atom's memoised δ-on
    weak head) and as the run's table (the frames re-run by the machine at
    δ on: the suspensions it builds force at δ on). *)
Definition vunf (n : nat) (P : vprog) (v : ILLazyMachine.tvalue) : option ILLazyMachine.tvalue :=
  ValueUnfold.unf (LazyFront.lp_F (vp_P P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (vp_Gon P)
    n (vp_Gon P) v.

(** WP-V7 fix 2b: whether a value reads back, without reading it back
    (since fix 2c only part of [vul]'s exit test, [vexit_ok], and only
    where [vstep] reads the value back anyway).  [trbw] builds the term (each
    environment's decodings substituted at every occurrence of their
    variable: the term can be exponentially bigger than the value, D_pfilter
    and church_exp never finished one readback); [vdef] walks the value and
    answers exactly whether [trbw] is defined ([vdef_iff]).  A product's
    codomain is a λ-closure on every value the machine builds (il2's
    [tw_prod]); for any other codomain [vdef] asks [trbw] itself. *)
Section Vdef.
Import ILLazyMachine.

Definition odef {A} (o : option A) : bool := match o with Some _ => true | None => false end.

Definition tlam (v : tvalue) : bool :=
  match LazyReadback.trbw v with Some (IL.Ilam _ _ _) => true | _ => false end.

Fixpoint vdef (v : tvalue) : bool :=
  match v with
  | Tclos _ rho => forallb vdef rho
  | Tpap f args _ => forallb vdef args && vdef f
  | Tfix _ rho _ => forallb vdef rho
  | Tthunk (None, _, e) _ => forallb vdef e
  | Tthunk (Some _, _, _) _ => true
  | Tblock _ _ _ prho fs => forallb vdef prho && forallb vdef fs
  | Tprod _ vA vB =>
      vdef vA && match vB with
                 | Tclos t rho => if ILMachine.is_lam t then forallb vdef rho else tlam vB
                 | _ => tlam vB
                 end
  | Taccu a args => vdef_atom a && forallb vdef args
  | Tbot => false
  end
with vdef_atom (a : tatom) : bool :=
  match a with
  | TAid _ | TActor _ => true
  | TAclos v | TAproj _ v | TAapp v => vdef v
  | TAlet _ _ _ _ rho => forallb vdef rho
  | TAfix r fp => vdef r && vdef fp
  | TAswitch _ _ _ v _ rho => vdef v && forallb vdef rho
  end.

Lemma forallb_trbws l : Forall (fun x => vdef x = odef (LazyReadback.trbw x)) l ->
  forallb vdef l = odef (LazyReadback.trbws l).
Proof.
  induction 1 as [|x l Hx _ IH]; [reflexivity|]. cbn [forallb]. rewrite Hx, IH, LazyReadbackFacts.trbws_cons.
  destruct (LazyReadback.trbw x), (LazyReadback.trbws l); reflexivity.
Qed.

Lemma trbw_pap_def f args skip :
  odef (LazyReadback.trbw (Tpap f args skip)) = odef (LazyReadback.trbws args) && odef (LazyReadback.trbw f).
Proof.
  rewrite LazyReadbackFacts.trbw_pap. destruct (LazyReadback.trbws args) as [ts|]; cbv beta iota; [|reflexivity].
  destruct f as [t rho| |mfix rho i| | | | |]; destruct skip; cbv beta iota; try (destruct (LazyReadback.trbw _); reflexivity).
  - rewrite !LazyReadbackFacts.trbw_clos. destruct (LazyReadback.trbws rho); cbv beta iota; [destruct (Nat.ltb _ _)|]; reflexivity.
  - rewrite !LazyReadbackFacts.trbw_fix. destruct (LazyReadback.trbws rho); cbv beta iota; [|reflexivity].
    destruct (nth_error mfix i) as [d|]; [destruct (_ && _)|]; reflexivity.
Qed.

Local Ltac fl IH l :=
  exact ((fix go (l0 : list tvalue) : Forall (fun x => vdef x = odef (LazyReadback.trbw x)) l0 :=
            match l0 with [] => Forall_nil _ | x :: l' => Forall_cons _ (IH x) (go l') end) l).

Fixpoint vdef_iff (v : tvalue) {struct v} : vdef v = odef (LazyReadback.trbw v)
with vdef_atom_iff (a : tatom) {struct a} : vdef_atom a = odef (LazyReadback.trbw_atom a).
Proof.
  - destruct v as [t rho|f args skip|mfix rho i|[[o p] e] th|r np bt prho fs|na vA vB|a args|]; cbn [vdef].
    + rewrite (forallb_trbws rho ltac:(fl vdef_iff rho)), LazyReadbackFacts.trbw_clos.
      destruct (LazyReadback.trbws rho); reflexivity.
    + rewrite (forallb_trbws args ltac:(fl vdef_iff args)), (vdef_iff f), trbw_pap_def. reflexivity.
    + rewrite (forallb_trbws rho ltac:(fl vdef_iff rho)), LazyReadbackFacts.trbw_fix.
      destruct (LazyReadback.trbws rho); reflexivity.
    + destruct o as [g|]; [reflexivity|].
      rewrite (forallb_trbws e ltac:(fl vdef_iff e)), LazyReadbackFacts.trbw_thunk.
      destruct (LazyReadback.trbws e); reflexivity.
    + rewrite (forallb_trbws prho ltac:(fl vdef_iff prho)), (forallb_trbws fs ltac:(fl vdef_iff fs)), LazyReadbackFacts.trbw_blk.
      destruct (LazyReadback.trbws prho), (LazyReadback.trbws fs); reflexivity.
    + rewrite (vdef_iff vA), LazyReadbackFacts.trbw_prod.
      destruct (LazyReadback.trbw vA); cbv beta iota; [|reflexivity].
      match goal with |- _ = ?r => assert (Ht : tlam vB = r)
        by (unfold tlam; destruct (LazyReadback.trbw vB) as [[]|]; reflexivity) end.
      destruct vB as [t rho| | | | | | |]; try exact Ht.
      destruct (ILMachine.is_lam t) eqn:El; [|exact Ht]. destruct t; try discriminate.
      rewrite (forallb_trbws rho ltac:(fl vdef_iff rho)), LazyReadbackFacts.trbw_clos.
      destruct (LazyReadback.trbws rho); reflexivity.
    + rewrite (vdef_atom_iff a), (forallb_trbws args ltac:(fl vdef_iff args)), LazyReadbackFacts.trbw_accu.
      destruct (LazyReadback.trbw_atom a), (LazyReadback.trbws args); reflexivity.
    + reflexivity.
  - destruct a as [g|r|c|na d A b rho|r fp|q c|ci pars pr c brs rho|c]; cbn [vdef_atom].
    + reflexivity.
    + reflexivity.
    + cbn [LazyReadback.trbw_atom]. exact (vdef_iff c).
    + rewrite (forallb_trbws rho ltac:(fl vdef_iff rho)), LazyReadbackFacts.trbw_alet.
      destruct (LazyReadback.trbws rho); reflexivity.
    + rewrite (vdef_iff r), (vdef_iff fp), LazyReadbackFacts.trbw_afix.
      destruct (LazyReadback.trbw r); cbv beta iota; [|reflexivity].
      destruct fp as [|f args sk| | | | | |]; try (destruct (LazyReadback.trbw _); reflexivity).
      rewrite trbw_pap_def. destruct (LazyReadback.trbws args), (LazyReadback.trbw f); reflexivity.
    + cbn [LazyReadback.trbw_atom]. rewrite (vdef_iff c). destruct (LazyReadback.trbw c); reflexivity.
    + rewrite (vdef_iff c), (forallb_trbws rho ltac:(fl vdef_iff rho)), LazyReadbackFacts.trbw_aswitch.
      destruct (LazyReadback.trbw c), (LazyReadback.trbws rho); reflexivity.
    + cbn [LazyReadback.trbw_atom]. exact (vdef_iff c).
Qed.

(** The exit test, as the proofs read it. *)
Lemma vdef_trbw v : vdef v = true <-> exists y, LazyReadback.trbw v = Some y.
Proof.
  rewrite vdef_iff. destruct (LazyReadback.trbw v); split; intros H; try discriminate; eauto.
  destruct H as [y Hy]; discriminate.
Qed.

End Vdef.

(** WP-V7 fix 2c: the exit test reads only the spine.  [vdef] (above)
    walks the whole value; on heavily shared values (D_pfilter,
    church_exp, fact8) the value's TREE (thunks' ghost environments, a DAG
    in memory) is exponential and no whole-value walk finishes.  What the
    loop's monotonicity needs of a declined value is much less: that the
    positions [vunf] descends (a stuck projection's or match's scrutinee,
    a stuck fixpoint's recursive argument and the fixpoint itself) are not
    [Tbot] ([vspine_ok]: a [tle]-bigger value then has the same spine and
    declines too, [unf_none_spine]; and [vcofix_possible] answers the same,
    [vcp_tle]), and that the readback is defined where [vstep] reads it
    back, i.e. when [vcofix_possible] answers [true] (there [vstep] has
    just read the value back, so [vdef] costs no more than that step).
    As the kernel, which decides a reduction from the head and the stack,
    the test never visits an environment or an argument. *)
Section Spine.
Import ILLazyMachine.

Fixpoint vspine_ok (v : tvalue) : bool :=
  match v with
  | Tbot => false
  | Taccu (TAproj _ c) _ => vspine_ok c
  | Taccu (TAswitch _ _ _ c _ _) _ => vspine_ok c
  | Taccu (TAfix r fp) _ => match fp with Tbot => false | _ => vspine_ok r end
  | _ => true
  end.

Definition vexit_ok (P : vprog) (w : tvalue) : bool :=
  vspine_ok w &&
  (if ValueWhnf.vcofix_possible (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ngi (vp_P P)) w then vdef w else true).

(** The property the test establishes (and every value with a readback
    has, [trbw_exit]). *)
Definition vexit (P : vprog) (w : tvalue) : Prop :=
  vspine_ok w = true /\
  (ValueWhnf.vcofix_possible (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ngi (vp_P P)) w = true ->
   exists x, LazyReadback.trbw w = Some x).

Lemma vexit_ok_spec P w : vexit_ok P w = true -> vexit P w.
Proof.
  unfold vexit_ok, vexit. intros H. apply andb_prop in H as [H1 H2]. split; [exact H1|].
  intros Hc. rewrite Hc in H2. exact (proj1 (vdef_trbw w) H2).
Qed.

Fixpoint trbw_spine (v : tvalue) x {struct v} : LazyReadback.trbw v = Some x -> vspine_ok v = true.
Proof.
  intros Hx. destruct v as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|];
    cbn [vspine_ok]; try reflexivity; [|discriminate].
  rewrite LazyReadbackFacts.trbw_accu in Hx.
  destruct (LazyReadback.trbw_atom a) as [ta|] eqn:Eta; [|discriminate].
  destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; try reflexivity.
  - rewrite LazyReadbackFacts.trbw_afix in Eta.
    destruct (LazyReadback.trbw r) as [tr|] eqn:Etr; [|discriminate].
    destruct fp; try exact (trbw_spine r tr Etr). discriminate.
  - rewrite ValueUnfold.trbw_aproj in Eta. destruct (LazyReadback.trbw sc) as [tsc|] eqn:Etsc; [|discriminate].
    exact (trbw_spine sc tsc Etsc).
  - rewrite LazyReadbackFacts.trbw_aswitch in Eta. destruct (LazyReadback.trbw sc) as [tsc|] eqn:Etsc; [|discriminate].
    exact (trbw_spine sc tsc Etsc).
Qed.

Fixpoint vspine_tle (v v2 : tvalue) {struct v} : vspine_ok v = true -> ILLazyMono.tle v v2 -> vspine_ok v2 = true.
Proof.
  intros Hs Hle. destruct v as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|];
    cbn [vspine_ok] in Hs; [..|discriminate]; inversion Hle; subst; cbn [vspine_ok]; try reflexivity.
  match goal with H : ILLazyMono.tle_atom a ?a2 |- _ => rename H into Ha end.
  destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; inversion Ha; subst; try reflexivity.
  - match goal with H : ILLazyMono.tle fp ?fp2 |- _ => rename H into Hfp end.
    match goal with H : ILLazyMono.tle r ?r2 |- _ => rename H into Hr end.
    destruct fp; try discriminate; inversion Hfp; subst; exact (vspine_tle r _ Hs Hr).
  - match goal with H : ILLazyMono.tle sc ?sc2 |- _ => exact (vspine_tle sc _ Hs H) end.
  - match goal with H : ILLazyMono.tle sc ?sc2 |- _ => exact (vspine_tle sc _ Hs H) end.
Qed.

Variables (Tc : LazyFront.tables) (ng : GIdx.gidx).

Lemma vhead_cofix_tle v v2 : v <> Tbot -> ILLazyMono.tle v v2 ->
  ValueWhnf.vhead_cofix Tc ng v2 = ValueWhnf.vhead_cofix Tc ng v.
Proof.
  intros Hb Hle. destruct Hle; try reflexivity; [contradiction|].
  match goal with H : ILLazyMono.tle_atom _ _ |- _ => destruct H end; reflexivity.
Qed.

Fixpoint vcp_tle (v v2 : tvalue) {struct v} : vspine_ok v = true -> ILLazyMono.tle v v2 ->
  ValueWhnf.vcofix_possible Tc ng v = false -> ValueWhnf.vcofix_possible Tc ng v2 = false.
Proof.
  intros Hs Hle Hv. destruct v as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|];
    cbn [vspine_ok] in Hs; [..|discriminate]; inversion Hle; subst; try exact Hv.
  - (* pap *) cbn [ValueWhnf.vcofix_possible] in Hv |- *.
    match goal with H : ILLazyMono.tle f ?f2 |- _ => rename H into Hf end.
    destruct f as [t0 rho0| | | | | | |]; try discriminate.
    inversion Hf; subst. exact Hv.
  - match goal with H : ILLazyMono.tle_atom a ?a2 |- _ => rename H into Ha end.
    cbn [ValueWhnf.vcofix_possible] in Hv |- *.
    destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; inversion Ha; subst;
      try exact Hv; try discriminate.
    + match goal with H : ILLazyMono.tle fp ?fp2 |- _ => rename H into Hfp end.
      match goal with H : ILLazyMono.tle r ?r2 |- _ => rename H into Hr end.
      destruct fp as [|f fargs sk|mfix rho0 i0| | | | |]; try discriminate.
      * inversion Hfp; subst.
        match goal with H : ILLazyMono.tle f ?f2 |- _ => rename H into Hf end.
        destruct f as [| |mfix rho0 i0| | | | |]; try discriminate.
        inversion Hf; subst.
        match goal with H : ILLazyMono.tles fargs ?fargs2 |- _ => rewrite <- (ILLazyMono.tles_length _ _ H) end.
        destruct (ValueWhnf.vrarg_at mfix i0 #|fargs|); [|discriminate].
        exact (vcp_tle r _ Hs Hr Hv).
      * inversion Hfp; subst.
        destruct (ValueWhnf.vrarg_at mfix i0 0); [|discriminate].
        exact (vcp_tle r _ Hs Hr Hv).
    + match goal with H : ILLazyMono.tle sc ?sc2 |- _ => rename H into Hsc end.
      apply orb_false_iff in Hv as [Hh Hv]. apply orb_false_iff. split.
      * assert (Hb : sc <> Tbot) by (intros ->; discriminate).
        rewrite (vhead_cofix_tle sc _ Hb Hsc). exact Hh.
      * exact (vcp_tle sc _ Hs Hsc Hv).
    + match goal with H : ILLazyMono.tle sc ?sc2 |- _ => exact (vcp_tle sc _ Hs H Hv) end.
Qed.

End Spine.

Lemma vexit_tle P w w2 : vexit P w -> ILLazyMono.tle w w2 -> vexit P w2.
Proof.
  intros [Hs Hc] Hle. split; [exact (vspine_tle w w2 Hs Hle)|].
  intros Hc2. destruct (ValueWhnf.vcofix_possible _ _ w) eqn:Ew.
  - destruct (Hc eq_refl) as [x Hx]. exists x. exact (LazyReadbackFacts.trbw_mono w w2 x Hx Hle).
  - rewrite (vcp_tle _ _ w w2 Hs Hle Ew) in Hc2. discriminate.
Qed.

Lemma vexit_ok_iff P w : vexit_ok P w = true <-> vexit P w.
Proof.
  split; [apply vexit_ok_spec|]. intros [Hs Hc]. unfold vexit_ok. rewrite Hs. cbn [andb].
  destruct (ValueWhnf.vcofix_possible _ _ w); [|reflexivity].
  destruct (Hc eq_refl) as [x Hx]. apply vdef_trbw. eauto.
Qed.

Lemma trbw_exit P w x : LazyReadback.trbw w = Some x -> vexit P w.
Proof. intros Hx. split; [exact (trbw_spine w x Hx)|eauto]. Qed.

(** Declining on a value whose spine has no [Tbot] carries over to a
    [tle]-bigger one ([ValueUnfold.unf_none_tle] with the readback
    replaced by the spine: [unf] descends into nothing else). *)
Lemma unf_none_spine F F' mr bt bt' n n' G G' : forall v v2, vspine_ok v = true -> ILLazyMono.tle v v2 ->
  ValueUnfold.unf F F' mr bt n G v = None -> ValueUnfold.unf F F' mr bt' n' G' v2 = None.
Proof.
  fix IH 1. intros v v2 Hs Hv E.
  destruct v as [t rho|f args skip|mfix rho i|ope th|r np bt0 prho fs|na vA vB|a args|];
    cbn [ValueUnfold.unf] in E; cbn [vspine_ok] in Hs; try discriminate; inversion Hv; subst;
    cbn [ValueUnfold.unf]; try reflexivity.
  match goal with H : ILLazyMono.tle_atom a ?a2 |- _ => rename H into Ha end.
  destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; inversion Ha; subst; try reflexivity.
  - match type of E with context [if ?b then _ else _] => destruct b; [discriminate|reflexivity] end.
  - match goal with H : ILLazyMono.tle fp ?fp2 |- _ => rename H into Hfp end.
    match goal with H : ILLazyMono.tle r ?r2 |- _ => rename H into Hr end.
    inversion Hfp; subst; try reflexivity.
    + cbn in Hs. discriminate.
    + match goal with |- (if ?sk then _ else _) = _ => destruct sk; [|reflexivity] end.
      cbn [ValueUnfold.unf] in E. cbn in Hs.
      destruct (ValueUnfold.unf F F' mr bt n G r) as [r1|] eqn:Er; [destruct (ILLazyMachine.is_bot r1); discriminate|].
      rewrite (IH r _ Hs Hr Er). reflexivity.
  - match goal with H : ILLazyMono.tle sc ?sc2 |- _ => rename H into Hsc end.
    cbn [ValueUnfold.unf] in E. destruct (ValueUnfold.unf F F' mr bt n G sc) as [sc1|] eqn:Esc;
      [destruct (ILLazyMachine.is_bot sc1); discriminate|].
    rewrite (IH sc _ Hs Hsc Esc). reflexivity.
  - match goal with H : ILLazyMono.tle sc ?sc2 |- _ => rename H into Hsc end.
    cbn [ValueUnfold.unf] in E. destruct (ValueUnfold.unf F F' mr bt n G sc) as [sc1|] eqn:Esc;
      [destruct (ILLazyMachine.is_bot sc1); discriminate|].
    rewrite (IH sc _ Hs Hsc Esc). reflexivity.
Qed.

(** The loop: [vunf] while it steps; on a decline the instance's [whnf]
    (cofixpoint steps, [vwhnfc]) and, if that exposes a new δ redex, on;
    else the answer, its spine tested ([vexit_ok]).  [k]: the driver's fuel, only peeled (no bound of its
    own). *)
Fixpoint vul (k n : nat) (P : vprog) (v : ILLazyMachine.tvalue) {struct k} : option ILLazyMachine.tvalue :=
  match k with
  | 0 => None
  | S k =>
      match vunf n P v with
      | Some w => if ILLazyMachine.is_bot w then None else vul k n P w
      | None =>
          match vwhnfc n P v with
          | Some w' =>
              match vunf n P w' with
              | Some w2 => if ILLazyMachine.is_bot w2 then None else vul k n P w2
              | None => if vexit_ok P w' then Some w' else None
              end
          | None => None
          end
      end
  end.

Definition vunfold1 (n : nat) (P : vprog) (v : ILLazyMachine.tvalue) : option (option ILLazyMachine.tvalue) :=
  match vunf n P v with
  | None => Some None
  | Some w =>
      if ILLazyMachine.is_bot w then None else
      match vul n n P w with Some w' => Some (Some w') | None => None end
  end.

Lemma vunfold1_some n P v v' : vunfold1 n P v = Some (Some v') ->
  exists w, vunf n P v = Some w /\ ILLazyMachine.is_bot w = false /\ vul n n P w = Some v'.
Proof.
  unfold vunfold1. destruct (vunf n P v) as [w|]; [|discriminate].
  destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|]. destruct (vul n n P w) as [w'|] eqn:E; [|discriminate].
  intros H. injection H as <-. exists w. auto.
Qed.

Lemma vunfold1_none n P v : vunfold1 n P v = Some None -> vunf n P v = None.
Proof.
  unfold vunfold1. destruct (vunf n P v) as [w|]; [|reflexivity].
  destruct (ILLazyMachine.is_bot w); [discriminate|]. destruct (vul n n P w); discriminate.
Qed.

(** The step at the instance's invariant: the value moved to the δ-on
    machine flags ([twf_flags]: no clause reads [f_delta] of the machine
    flags), [unf_sound] there, and back. *)
Lemma vunf_sound P n v X w :
  LazyEngine.reduce_front (vp_fuel P) (vp_decls P) (vp_ctx P) (vp_goal P) = Some (vp_P P) ->
  ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) v ->
  ILLazyDecode.tdec v X -> vunf n P v = Some w -> w <> ILLazyMachine.Tbot ->
  ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) w /\
  exists U, ILLazyDecode.tdec w U /\ ILRed.ired (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) X U.
Proof.
  intros Er Hw Hd E Hne.
  pose proof (f_gon P Er) as HG.
  assert (Hw' : ILLazyInv.twf (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
                  (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) v).
  { refine (twf_flags _ _ _ _ _ _ _ _ (vF_nd P) (fun g h => h) (fun g h => h) (fun t u h => h) v Hw). }
  destruct (ValueUnfold.unf_sound (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P))
    (LazyFront.lp_F (vp_P P)) (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
    (LazyFront.lp_mr (vp_P P)) (vp_Gon P) (f_mr P Er) (flags_le_refl _) (fun t u h => h)
    (ValueUnfold.gtab_bt_ok _ _ _ _ _ _ _ HG) n (vp_Gon P) v X w HG Hw' Hd E Hne) as (Hw1 & HU).
  split; [|exact HU].
  exact (twf_flags _ _ _ _ _ _ _ _ (eq_sym (vF_nd P)) (fun g h => h) (fun g h => h) (fun t u h => h) w Hw1).
Qed.

(** ** The clauses *)

Section Clauses.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).

(** [holds_of_ired] with the run at the SOURCE flags [lp_F] (the δ step
    is a reduction at [lp_F], not at [vF P]); the value well formed at
    [vF P]. *)
Lemma holds_of_ired_F {P Γ w S A U} :
  vctx_ok declarations P Γ -> typing Σ Γ S A ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans S)) ->
  ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) w ->
  ILLazyDecode.tdec w U ->
  ILRed.ired (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))
    (canon (decls := declarations) (vtbd P #|Γ|) (trans S)) U ->
  ∥ ∑ u, holds P Γ w u × reds_a Σ Γ S u × cumulSpec0 typing Σ Γ Conv S u A ∥.
Proof.
  intros Hc hS HL Hw Hd HR. pose proof HS as (wfΣ & hInj & translated).
  pose proof (typing_wf_local hS) as wΓ.
  destruct (inst_at HS P Γ Hc wΓ) as [FO Emr].
  destruct (LazyEngineProofs.trbw_total _ _ _ _ _ _ Hw) as [x Hx].
  destruct (LazyReadbackFacts.trbw_sound _ _ _ _ _ w U x Hw Hd Hx) as [HR2 _]. rewrite Emr in HR2.
  destruct (canon_ired_a wfΣ hInj translated Γ _ _ _ _ _ _ FO hS HL HR) as [[r [-> [rr [hr HLr]]]]].
  destruct (canon_ired_b wfΣ hInj translated Γ _ _ _ _ _ _ FO (vp_delta P) hr HLr HR2) as [[u [-> [ru [hu HLu]]]]].
  pose proof (reds_trans _ rr (reds_renv_incl wfΣ _ ru)) as rSu.
  constructor. exists u. split; [|split; [exact rSu|exact (fst (reds_cumul wfΣ hInj hS rSu))]].
  apply holds_pack; [exact Hc|exact wΓ|exact Hw| |].
  - constructor. exists r, A. split; [split; assumption|]. split; [exact hr|exact ru].
  - unfold vdec, vdecode. rewrite Hx. f_equal. exact (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hu HLu).
Qed.

(** One step holds: the δ-on run's reduction is in the conversion, the
    new witness is the result's decoding (its chain the readback's). *)
Lemma vunf_holds : forall n P Γ t A v w,
  typing Σ Γ t A -> holds P Γ v t -> vunf n P v = Some w -> ILLazyMachine.is_bot w = false ->
  ∥ ∑ u, holds P Γ w u × cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  intros n P Γ t A v w ht Hh Eu Eb. pose proof HS as (wfΣ & hInj & translated).
  destruct (holds_unpack HS Hh) as (Hc & Hw & [(r & B & [Hd HL] & hr & crt)] & _).
  pose proof Hc as (_ & Er & _).
  destruct (vunf_sound P n v _ w Er Hw Hd Eu (ILLazySound.is_bot_false _ Eb)) as (Hw1 & U & HdU & HRU).
  destruct (holds_of_ired_F (P := P) (Γ := Γ) (w := w) (S := r) (A := B) (U := U) Hc hr HL Hw1 HdU HRU)
    as [(u & Hhu & _ & cru)].
  constructor. exists u. split; [exact Hhu|]. exact (conv_at wfΣ Γ ht crt cru).
Qed.

Lemma conv_trans3 {Γ t u u' A} : typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A ->
  cumulSpec0 typing Σ Γ Conv u u' A -> cumulSpec0 typing Σ Γ Conv t u' A.
Proof.
  intros ht c1 c2. pose proof HS as (wfΣ & _ & _).
  exact (cumul_Trans typing Σ Γ Conv _ _ _ A (wf_local_closed_context (typing_wf_local ht)) c1 c2).
Qed.

Lemma vul_holds : forall k n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t -> vul k n P v = Some v' ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A ×
      ((EngineSpec.whnf_s Σ Γ u + vflex_head Σ Γ u) × (vcofix_head Σ Γ u -> False)) ∥.
Proof.
  pose proof HS as (wfΣ & hInj & translated).
  induction k as [|k IH]; intros n P Γ t A v v' ht Hh E; cbn [vul] in E; [discriminate|].
  destruct (vunf n P v) as [w|] eqn:Eu.
  - destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|].
    destruct (vunf_holds n P Γ t A v w ht Hh Eu Eb) as [(u1 & Hh1 & c1)].
    pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c1)) as hu1.
    destruct (IH n P Γ u1 A w v' hu1 Hh1 E) as [(u2 & Hh2 & c2 & Hnf)].
    constructor. exists u2. split; [exact Hh2|]. split; [exact (conv_trans3 ht c1 c2)|exact Hnf].
  - destruct (vwhnfc n P v) as [w'|] eqn:Ew; [|discriminate].
    destruct (whnfc_holds HS n P Γ t A v w' ht Hh Ew) as [_ [(u1 & Hh1 & c1 & Hnf1)]].
    pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c1)) as hu1.
    destruct (vunf n P w') as [w2|] eqn:Eu2.
    + destruct (ILLazyMachine.is_bot w2) eqn:Eb; [discriminate|].
      destruct (vunf_holds n P Γ u1 A w' w2 hu1 Hh1 Eu2 Eb) as [(u2 & Hh2 & c2)].
      pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c2)) as hu2.
      destruct (IH n P Γ u2 A w2 v' hu2 Hh2 E) as [(u3 & Hh3 & c3 & Hnf)].
      constructor. exists u3. split; [exact Hh3|]. split; [|exact Hnf].
      exact (conv_trans3 ht c1 (conv_trans3 hu1 c2 c3)).
    + destruct (vexit_ok P w'); [|discriminate]. injection E as <-.
      constructor. exists u1. split; [exact Hh1|]. split; [exact c1|exact Hnf1].
Qed.

Theorem unfold1c_holds : forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t -> vunfold1 n P v = Some (Some v') ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A ×
      ((EngineSpec.whnf_s Σ Γ u + vflex_head Σ Γ u) × (vcofix_head Σ Γ u -> False)) ∥.
Proof.
  intros n P Γ t A v v' ht Hh E. pose proof HS as (wfΣ & hInj & translated).
  destruct (vunfold1_some n P v v' E) as (w & Eu & Eb & Ew).
  destruct (vunf_holds n P Γ t A v w ht Hh Eu Eb) as [(u1 & Hh1 & c1)].
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c1)) as hu1.
  destruct (vul_holds n n P Γ u1 A w v' hu1 Hh1 Ew) as [(u2 & Hh2 & c2 & Hnf)].
  constructor. exists u2. split; [exact Hh2|]. split; [exact (conv_trans3 ht c1 c2)|exact Hnf].
Qed.

Theorem unfold1c_rigid : forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc m P v = Some v -> vunfold1 n P v = Some None ->
  ∥ EngineSpec.whnf_s Σ Γ t × (vflex7 Σ Γ t -> False) ∥.
Proof.
  intros n m P Γ t A v ht Hh Ev E. pose proof HS as (wfΣ & hInj & translated).
  pose proof (vunfold1_none n P v E) as Eu.
  destruct (whnfc_holds HS m P Γ t A v v ht Hh Ev) as [Hnt _].
  destruct (held_readback HS P Γ v t A ht Hh) as [(u0 & x & Hx & -> & Hh0 & c & hu0 & HL0)].
  pose proof (held_twf P Γ v t Hh) as Hw.
  pose proof (holds_ctx (Σ := Σ) (declarations := declarations) P Γ v t Hh) as Hc.
  pose proof Hc as (Ed & Er & _). rewrite Ed in Er.
  destruct (inst_at HS P Γ Hc (typing_wf_local ht)) as [FO Emr].
  pose proof (twf_flags _ _ _ _ _ _ _ _ (vF_nd P) (fun g h => h) (fun g h => h) (fun t u h => h) v Hw) as Hw'.
  unfold vunf in Eu.
  pose proof (ValueUnfold.unf_decline _ _ _ _ _ _ _ n _ v Hw' Eu _ Hx) as Hnfl.
  pose proof (LazyReadbackFacts.trbw_hnf _ _ _ _ _ _ (f_vbeta P Er) (f_vzeta P Er) (f_vfix P Er)
    (fun g h => h) eq_refl (fun p => eq_refl) v _ Hw Hnt Hx) as Hih.
  rewrite Emr in Hih.
  assert (Hnf : ∥ EngineSpec.whnf_s Σ Γ u0 ∥).
  { unfold vF in Hih. destruct (vp_delta P).
    - exact (canon_whnf_ihnf wfΣ hInj translated Γ _ _ _ _ _ _ FO hu0 HL0 Hih).
    - destruct (ihnf_nodelta_split _ _ _ Hih) as [Hi|Hfl]; [|contradiction].
      exact (canon_whnf_ihnf wfΣ hInj translated Γ _ _ _ _ _ _ FO hu0 HL0 Hi). }
  destruct Hnf as [Hnf].
  assert (Et : trans t = trans u0).
  { pose proof (holds_means (Σ := Σ) (declarations := declarations) P Γ v t Hh) as E1.
    pose proof (holds_means (Σ := Σ) (declarations := declarations) P Γ v u0 Hh0) as E2.
    rewrite E1 in E2. congruence. }
  pose proof (whnf_s_erasure wfΣ hInj translated ht hu0 Et Hnf) as Hnft.
  constructor. split; [exact Hnft|]. intros Hf. exact (flex_whnf wfΣ Γ t Hf Hnft).
Qed.

(** v6.13: [unfold1] does not decline on a flexible held weak head. *)
Theorem unfold1c_progress : forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc m P v = Some v -> vflex7 Σ Γ t ->
  vunfold1 n P v <> Some None.
Proof.
  intros n m P Γ t A v ht Hh Ev Hf E.
  destruct (unfold1c_rigid n m P Γ t A v ht Hh Ev E) as [[_ Hn]]. exact (Hn Hf).
Qed.

End Clauses.

(** ** Fuel *)

(** [vloop] from a [tle]-bigger start that passes the exit test's
    property ([vexit]): with a readback, the same first step (it reads only
    the readback); without one, [vcofix_possible] rules the step out on
    both ([vcp_tle]).  Hence a [tle]-bigger answer (the start itself, or
    the very same value). *)
Lemma vloop_tle' P : forall k k' a a2 w', k <= k' -> vloop k P a = Some w' -> vexit P a ->
  ILLazyMono.tle a a2 -> exists w'', vloop k' P a2 = Some w'' /\ ILLazyMono.tle w' w''.
Proof.
  intros [|k] k' a a2 w' Hk E Hx Hle; [discriminate|]. destruct k' as [|k']; [lia|].
  cbn [vloop] in E |- *.
  destruct (LazyReadback.trbw a) as [x|] eqn:Ex.
  - pose proof (LazyReadbackFacts.trbw_mono a a2 x Ex Hle) as Ex2.
    assert (Es : vstep P a2 = vstep P a) by (rewrite !vstep_eq; unfold vstep_rb; rewrite Ex, Ex2; reflexivity).
    rewrite Es. destruct (vstep P a) as [[a'|]|] eqn:Esa; [|injection E as <-|discriminate].
    + exists w'. split; [exact (vloop_mono k k' P a' w' ltac:(lia) E)|apply ValueUnfold.tle_refl].
    + exists a2. split; [reflexivity|exact Hle].
  - destruct Hx as [Hs Hc].
    assert (Ec : ValueWhnf.vcofix_possible (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ngi (vp_P P)) a = false).
    { destruct (ValueWhnf.vcofix_possible _ _ a); [|reflexivity]. destruct (Hc eq_refl) as [y Hy]. congruence. }
    assert (Es : vstep P a = Some None) by (unfold vstep; rewrite Ec; reflexivity).
    assert (Es2 : vstep P a2 = Some None) by (unfold vstep; rewrite (vcp_tle _ _ a a2 Hs Hle Ec); reflexivity).
    rewrite Es in E. injection E as <-. rewrite Es2. exists a2. split; [reflexivity|exact Hle].
Qed.

Lemma tle_not_thunk a a2 : ILLazyMono.tle a a2 -> a <> ILLazyMachine.Tbot -> ILLazyInv.is_thunk a = false ->
  ILLazyInv.is_thunk a2 = false.
Proof. intros H Hb Ht. destruct H; try reflexivity; [contradiction|discriminate]. Qed.

Lemma unf_not_thunk n P a : vunf n P a = None -> ILLazyInv.is_thunk a = false.
Proof. unfold vunf. destruct a; cbn [ValueUnfold.unf]; try reflexivity. discriminate. Qed.

(** [vwhnfc] on a declined start with the exit test's property, from a
    [tle]-bigger start at a bigger fuel. *)
Lemma vwhnfc_tle n n' P a a2 w' : n <= n' -> ILLazyMachine.is_bot a = false -> ILLazyInv.is_thunk a = false ->
  vexit P a -> ILLazyMono.tle a a2 -> vwhnfc n P a = Some w' ->
  exists w'', vwhnfc n' P a2 = Some w'' /\ ILLazyMono.tle w' w''.
Proof.
  intros Hn Eb Ht Ex Hle E.
  assert (Ef : ILLazyMachine.force_val a = a) by (destruct a; try reflexivity; discriminate).
  pose proof (ILLazySound.is_bot_false _ Eb) as Hnb.
  pose proof (tle_not_thunk a a2 Hle Hnb Ht) as Ht2.
  assert (Ef2 : ILLazyMachine.force_val a2 = a2) by (destruct a2; try reflexivity; discriminate).
  pose proof (ILLazyMono.tle_is_bot _ _ Hle Eb) as Eb2.
  unfold vwhnfc, vwhnf', vwhnf in E |- *. cbv zeta in E |- *. rewrite Ef in E. rewrite Ef2. rewrite Eb in E. rewrite Eb2.
  exact (vloop_tle' P (S n) (S n') a a2 w' ltac:(lia) E Ex Hle).
Qed.

(** A declined start of a successful loop has the exit test's property:
    with a readback, always ([trbw_exit]); without one, its [whnf] is the
    start itself, which the exit test then checks. *)
Lemma vul_decline_exit k n P a v' : ILLazyMachine.is_bot a = false -> vunf n P a = None ->
  vul (S k) n P a = Some v' -> vexit P a.
Proof.
  intros Eb Eu E. destruct (LazyReadback.trbw a) as [x|] eqn:Ex; [exact (trbw_exit P a x Ex)|].
  cbn [vul] in E. rewrite Eu in E.
  assert (Ew : vwhnfc n P a = Some a).
  { pose proof (unf_not_thunk n P a Eu) as Ht.
    assert (Ef : ILLazyMachine.force_val a = a) by (destruct a; try reflexivity; discriminate).
    unfold vwhnfc, vwhnf', vwhnf. cbv zeta. rewrite Ef, Eb. cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Ex. reflexivity. }
  rewrite Ew, Eu in E. destruct (vexit_ok P a) eqn:Ev; [exact (vexit_ok_spec P a Ev)|discriminate].
Qed.

Lemma vul_mono : forall k k' n n' P a a2 v', k <= k' -> n <= n' -> ILLazyMachine.is_bot a = false ->
  ILLazyMono.tle a a2 -> vul k n P a = Some v' ->
  exists v'', vul k' n' P a2 = Some v'' /\ forall y, LazyReadback.trbw v' = Some y -> LazyReadback.trbw v'' = Some y.
Proof.
  induction k as [|k IH]; intros k' n n' P a a2 v' Hk Hn Eb Hle E; [discriminate|].
  destruct k' as [|k']; [lia|].
  pose proof E as E0. cbn [vul] in E |- *.
  destruct (vunf n P a) as [w|] eqn:Eu.
  - destruct (ValueUnfold.unf_mono_tle _ _ _ _ _ n n' _ _ a a2 w Hn (ValueUnfold.gtle_refl _) (ValueUnfold.gtle_refl _) Hle Eu)
      as (w2 & Eu2 & Hlw). unfold vunf. rewrite Eu2.
    destruct (ILLazyMachine.is_bot w) eqn:Ebw; [discriminate|]. rewrite (ILLazyMono.tle_is_bot _ _ Hlw Ebw).
    exact (IH k' n n' P w w2 v' ltac:(lia) Hn Ebw Hlw E).
  - pose proof (vul_decline_exit k n P a v' Eb Eu E0) as Ex.
    assert (Eu2 : vunf n' P a2 = None).
    { unfold vunf in Eu |- *. exact (unf_none_spine _ _ _ _ _ n n' _ _ a a2 (proj1 Ex) Hle Eu). }
    rewrite Eu2.
    destruct (vwhnfc n P a) as [w'|] eqn:Ew; [|discriminate].
    destruct (vwhnfc_tle n n' P a a2 w' Hn Eb (unf_not_thunk n P a Eu) Ex Hle Ew) as (w'2 & Ew2 & Hlw).
    rewrite Ew2.
    destruct (vunf n P w') as [w2|] eqn:Eu3.
    + destruct (ValueUnfold.unf_mono_tle _ _ _ _ _ n n' _ _ w' w'2 w2 Hn (ValueUnfold.gtle_refl _) (ValueUnfold.gtle_refl _) Hlw Eu3)
        as (w3 & Eu4 & Hlw2). unfold vunf. rewrite Eu4.
      destruct (ILLazyMachine.is_bot w2) eqn:Ebw; [discriminate|]. rewrite (ILLazyMono.tle_is_bot _ _ Hlw2 Ebw).
      exact (IH k' n n' P w2 w3 v' ltac:(lia) Hn Ebw Hlw2 E).
    + destruct (vexit_ok P w') eqn:Ev; [|discriminate]. injection E as <-. pose proof (vexit_ok_spec P w' Ev) as Hx'.
      assert (Eu4 : vunf n' P w'2 = None).
      { unfold vunf in Eu3 |- *. exact (unf_none_spine _ _ _ _ _ n n' _ _ w' w'2 (proj1 Hx') Hlw Eu3). }
      rewrite Eu4, (proj2 (vexit_ok_iff P w'2) (vexit_tle P w' w'2 Hx' Hlw)).
      exists w'2. split; [reflexivity|]. intros y Ey. exact (LazyReadbackFacts.trbw_mono w' w'2 y Ey Hlw).
Qed.

Theorem unfold1c_mono : forall n n' P d v r,
  n <= n' -> vunfold1 n P v = Some r ->
  exists r', vunfold1 n' P v = Some r' /\
    match r, r' with
    | None, None => True
    | Some v', Some v'' => forall u, vdec P d v' = Some u -> vdec P d v'' = Some u
    | _, _ => False
    end.
Proof.
  intros n n' P d v [v'|] Hn E.
  - destruct (vunfold1_some n P v v' E) as (w & Eu & Eb & Ew).
    destruct (ValueUnfold.unf_mono _ _ _ _ _ n n' _ _ v w Hn (ValueUnfold.gtle_refl _) (ValueUnfold.gtle_refl _) Eu)
      as (w2 & Eu2 & Hle).
    pose proof (ILLazyMono.tle_is_bot _ _ Hle Eb) as Eb2.
    destruct (vul_mono n n' n n' P w w2 v' Hn Hn Eb Hle Ew) as (v'' & Ew2 & Ey).
    exists (Some v''). split.
    + unfold vunfold1, vunf in *. rewrite Eu2, Eb2. fold (vunf n' P w2). rewrite Ew2. reflexivity.
    + intros u Hd. unfold vdec, vdecode in *. destruct (LazyReadback.trbw v') as [y|] eqn:Ev'; [|discriminate].
      rewrite (Ey y eq_refl). exact Hd.
  - pose proof (vunfold1_none n P v E) as Eu. exists None. split; [|exact I].
    unfold vunfold1, vunf in *. rewrite (proj1 (ValueUnfold.unf_none_iff _ _ _ _ _ n n' _ (vp_Gon P) v) Eu).
    reflexivity.
Qed.
