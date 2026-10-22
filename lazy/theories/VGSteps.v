(* Distributed under the terms of the MIT license. *)
(** * VGSteps.v — the flag-generic copy of [ValueSteps.v] ([plug] and the
    goals' suspensions at [vF P]; [load_total] at either δ).  Section 4
    ([vunfold1], [cofix_step], [unfold1_mono_dec]) is DROPPED: it is the
    δ-on instance's [unfold1] and unused (WP-V2 §14; [LazyValueM]'s
    [unfold1] is [ValueUnfold]'s).  The original header follows.

    ValueSteps.v — WP-V3 run 3: [plug], [head], [unfold1], and the
    relative-fuel totality of [load]

    - [vplug] (VL5's operation): the frames re-run on a new head,
      innermost first (kernel: [zip] then the [knr] rows; il2: the
      prototype's [refresh]).  [FApp]: [apply]; [FProj p]: the
      projection's code on the head; [FFix fp]: [apply] of the pending
      fixpoint to the head; [FCase]: the case's code, which the predicate
      closure carries in its first binder's domain ([VGView.case_pred]),
      on the head.  [plug_mono]: [eval_mono]/[apply_mono] and [trbw_mono].
    - [vhead_val] (the spec's [head]): the bottom of the accumulator nest.
    - [vunfold1]: the cofix-under-projection step (the instance's [whnf]
      runs at δ on, so the only redex a held weak head can have is a
      projection of an inert cofixpoint, [ws_proj_cofix]): the component's
      body applied to the block's components (each the cofix atom of its
      index applied to the block's encoding, il2's [ACofix meta j]), then
      the remaining frames re-run.  The atoms of the other components are
      [tb_atom (ACofix meta j)]; that they are LOADED is G12 (M-d).
      [unfold1_mono].
    - [load_total] (VL3, v6.3's relative form): from the front's fuel and
      every goal's halting height on ([eval_halts_c] on [sn_cred_code] from
      [acc_red1t], as [reduce_total_proof]). *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono ILLazyTerm
  ILLazyTermInst.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReflect
  LazyFrontOk LazyFrontFacts LazyEngineProofs LazyEngineImpl LazyEngineTyped Normalization.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin VGInstance VGOps VGView.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ILLazyMachine.

(** ** 1. [plug] *)

Section Plug.
Variables (n : nat) (P : vprog).
Local Abbreviation P0 := (vp_P P).
Local Abbreviation T := (LazyFront.lp_tb P0).
Local Abbreviation F := (vF P).
Local Abbreviation mr := (LazyFront.lp_mr P0).
Local Abbreviation G := (vp_G P).

(** The case code a predicate closure carries ([VGView.case_pred]). *)
Definition case_code (pred : tvalue)
  : option (IL.cinfo * list IL.il * IL.il * list (list (aname * option IL.il) * IL.il) * list tvalue) :=
  match pred with
  | Tclos (IL.Ilam _ (IL.Icase ci pars pr _ brs) _) rho => Some (ci, pars, pr, brs, rho)
  | _ => None
  end.

(** One frame re-run on a head.  [FCase] (run 7): the case code carried
    by the predicate closure, its environment replaced by its READBACK
    codes (closed), run on the new head alone (DEPARTURE, packet §13: the
    case's environment is re-suspended, not shared; the witness of the
    plugged case is then built from the frame's own terms). *)
Definition plug_frame (Fr : vframe tvalue) (h : tvalue) : tvalue :=
  match Fr with
  | FApp args => apply F mr n G h args
  | FProj p => whnf F mr n G (IL.Iproj (LazyFront.tb_proj T p) (IL.Irel 0)) [h]
  | FFix fp => apply F mr n G fp [h]
  | FCase _ _ _ _ _ pred _ =>
      match case_code pred with
      | Some (ci, pars, pr, brs, rho) =>
          match LazyReadback.trbws rho with
          | Some es => whnf F mr n G (ILDecode.dsubst es 0 (IL.Icase ci pars pr (IL.Irel #|rho|) brs)) [h]
          | None => Tbot
          end
      | None => Tbot
      end
  end.

(** Innermost frame first. *)
Fixpoint vplug (K : list (vframe tvalue)) (h : tvalue) : option tvalue :=
  match K with
  | [] => Some h
  | Fr :: K => let w := plug_frame Fr h in if is_bot w then None else vplug K w
  end.

End Plug.

Lemma tles_one h h' : ILLazyMono.tle h h' -> (h = Tbot -> h' = Tbot) -> ILLazyMono.tles [h] [h'].
Proof. intros H Hb. constructor; [exact H|exact Hb|constructor]. Qed.

Lemma plug_frame_mono n n' P Fr h h' : n <= n' -> ILLazyMono.tle h h' -> (h = Tbot -> h' = Tbot) ->
  ILLazyMono.tle (plug_frame n P Fr h) (plug_frame n' P Fr h').
Proof.
  intros Hn Hh Hb. pose proof (gtle_G P) as HG.
  destruct Fr as [args|ci u pars pinv pn pred brs|p|fp]; cbn [plug_frame].
  - apply ILLazyMono.apply_mono; [exact Hn|exact HG|exact Hh|apply tles_refl].
  - destruct (case_code pred) as [[[[[ci' pars'] pr'] brs'] rho]|]; [|constructor].
    destruct (LazyReadback.trbws rho) as [es|]; [|constructor].
    unfold whnf. apply ILLazyMono.tle_force_val, ILLazyMono.eval_mono; [exact Hn|exact HG|exact (tles_one _ _ Hh Hb)|constructor].
  - unfold whnf. apply ILLazyMono.tle_force_val, ILLazyMono.eval_mono; [exact Hn|exact HG|exact (tles_one _ _ Hh Hb)|constructor].
  - apply ILLazyMono.apply_mono; [exact Hn|exact HG|apply tle_refl|exact (tles_one _ _ Hh Hb)].
Qed.

Lemma vplug_mono_le n n' P : n <= n' -> forall K h h' v, ILLazyMono.tle h h' -> (h = Tbot -> h' = Tbot) ->
  vplug n P K h = Some v -> exists v', vplug n' P K h' = Some v' /\ ILLazyMono.tle v v'.
Proof.
  intros Hn K. induction K as [|Fr K IH]; intros h h' v Hh Hb E; cbn [vplug] in *.
  - injection E as <-. eauto.
  - destruct (is_bot (plug_frame n P Fr h)) eqn:Eb; [discriminate|].
    pose proof (plug_frame_mono n n' P Fr h h' Hn Hh Hb) as Hle.
    rewrite (ILLazyTerm.is_bot_false _ (LazyEngineProofs.tle_not_bot _ _ Hle (ILLazySound.is_bot_false _ Eb))).
    apply (IH _ _ v Hle); [|exact E]. intros E'. rewrite E' in Eb. discriminate.
Qed.

(** VL2 for [plug] (the spec's [plug_mono]). *)
Theorem plug_mono : forall n n' P d K x v' u,
  n <= n' -> vplug n P K x = Some v' -> vdec P d v' = Some u ->
  exists v'', vplug n' P K x = Some v'' /\ vdec P d v'' = Some u.
Proof.
  intros n n' P d K x v' u Hn E Hd.
  destruct (vplug_mono_le n n' P Hn K x x v' (tle_refl x) (fun h => h) E) as (v'' & E' & Hle).
  exists v''. split; [exact E'|]. unfold vdec, vdecode in *.
  destruct (LazyReadback.trbw v') as [y|] eqn:Ey; [|discriminate].
  rewrite (LazyReadbackFacts.trbw_mono v' v'' y Ey Hle). exact Hd.
Qed.

(** ** 2. Totality of [load], relative to the load fuel (VL3) *)

Lemma heights {X} (Q : nat -> X -> Prop) : forall l,
  Forall (fun x => exists h, forall n, h <= n -> Q n x) l ->
  exists h, forall n, h <= n -> Forall (Q n) l.
Proof.
  induction 1 as [|x l [h1 H1] _ [h2 H2]]; [exists 0; constructor|].
  exists (Nat.max h1 h2). intros n Hn. constructor; [apply H1; lia|apply H2; lia].
Qed.

Lemma All2_Forall_in {X Y} (R : X -> Y -> Type) (Q : X -> Prop) : forall l ys, All2 R l ys ->
  (forall x y, In x l -> R x y -> Q x) -> Forall Q l.
Proof.
  induction 1 as [|x y l ys r _ IH]; intros H; constructor.
  - exact (H x y (or_introl eq_refl) r).
  - apply IH. intros x' y' Hi r'. exact (H x' y' (or_intror Hi) r').
Qed.

Section LoadTotal.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Local Abbreviation lvl := (LazyFront.front_level declarations).

Lemma pfrag_goal (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  Γ ts As : All2 (fun t A => typing Σ Γ t A) ts As ->
  LazyFrontOk.pfrag declarations (goal_of (map trans ts)) = true.
Proof.
  intros HT. destruct ts as [|t ts']; [reflexivity|].
  change (goal_of (map trans (t :: ts'))) with (Ast.mkApps (Ast.tSort Sort.type0) (map trans (t :: ts'))).
  apply LazyEngineTyped.pfrag_mkApps_intro; [reflexivity|].
  clear -HT wfΣ translated. remember (t :: ts') as l eqn:El. clear El.
  induction HT as [|t' A' ts As ht' _ IH]; constructor; [|exact IH].
  exact (LazyEngineTyped.pfrag_trans wfΣ Γ t' A' ht' declarations translated).
Qed.

(** The goal's facts for one of the loaded terms. *)
Lemma goal_mem P0 Γ ts t : LazyFrontFacts.front_facts declarations Γ (goal_of (map trans ts)) P0 -> In t ts ->
  Forall (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P0)) (LazyFront.leaves_at lvl declarations 0 (trans t)).
Proof.
  intros FF Ht. apply Forall_forall. intros l Hl. apply (LazyFrontFacts.fo_mem_goal _ _ _ _ FF).
  destruct ts as [|t0 ts0]; [destruct Ht|].
  change (goal_of (map trans (t0 :: ts0))) with (Ast.tApp (Ast.tSort Sort.type0) (map trans (t0 :: ts0))).
  rewrite LazyReflect.lv_app. apply in_or_app. right.
  apply in_concat. exists (LazyFront.leaves_at lvl declarations 0 (trans t)).
  split; [|exact Hl]. rewrite map_map. apply (in_map (fun x => LazyFront.leaves_at lvl declarations 0 (trans x))). exact Ht.
Qed.

Lemma goal_scoped P0 Γ ts t : LazyFrontFacts.front_facts declarations Γ (goal_of (map trans ts)) P0 -> In t ts ->
  IL.iscoped (GIdx.gidx_of_nat (LazyFront.lp_ng P0)) 0 (vcode P0 declarations (trans t)) = true.
Proof.
  intros FF Ht. pose proof (LazyFrontFacts.fo_scoped _ _ _ _ FF) as Hs. rewrite (LazyFrontFacts.fo_code _ _ _ _ FF) in Hs.
  destruct ts as [|t0 ts0]; [destruct Ht|].
  change (goal_of (map trans (t0 :: ts0))) with (Ast.tApp (Ast.tSort Sort.type0) (map trans (t0 :: ts0))) in Hs.
  rewrite LazyReflect.tr_app in Hs.
  apply (iscoped_delay _ LazyFront.lazy_policy (trans t)).
  apply (iscoped_args _ _ _ _ Hs). rewrite map_map.
  apply (in_map (fun x => LazyFront.delay LazyFront.lazy_policy (trans x)
    (LazyFront.trans_at declarations (LazyFront.lp_tb P0) lvl LazyFront.lazy_policy 0 (trans x)))). exact Ht.
Qed.

Theorem load_total : spec_env (Σ := Σ) (declarations := declarations) -> EngineSpec.SN Σ -> forall delta Γ ts As,
  wf_local Σ Γ -> All2 (fun t A => typing Σ Γ t A) ts As ->
  exists n0, forall n, n0 <= n ->
    exists P vs, vload delta n declarations (trans_local Γ) (map trans ts) = Some (P, vs) /\
      Forall (fun v => exists v', vwhnf' n P v = Some v') vs.
Proof.
  intros (wfΣ & hInj & translated) sn delta Γ ts As wfΓ HT.
  pose proof (LazyEngineImpl.front_env wfΣ translated (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) Γ wfΓ) as EF.
  destruct (LazyFrontOk.reduce_front_total declarations (trans_local Γ) _ EF (pfrag_goal wfΣ translated Γ ts As HT))
    as (n1 & P0 & HP).
  destruct (HP n1 (le_n _)) as (_ & FF & FO).
  pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  (* the machine's flags, below the program's *)
  pose (F' := if delta then LazyFront.lp_F P0 else nodelta (LazyFront.lp_F P0)).
  assert (HF' : flags_le F' (LazyFront.lp_F P0)) by (unfold F'; destruct delta; [apply flags_le_refl|apply nodelta_le]).
  assert (Hgc : forall g, ILRed.f_delta F' g = true -> IL.strip (LazyFront.lp_gcode P0 g) = LazyFront.lp_glob P0 g /\
                  IL.iscoped (GIdx.gidx_of_nat (LazyFront.lp_ng P0)) 0 (LazyFront.lp_gcode P0 g) = true).
  { intros g Hg. exact (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF g (proj1 (proj2 (proj2 (proj2 (proj2 HF')))) g Hg)). }
  assert (Hgb : ILRed.glob_below F' (LazyFront.lp_glob P0)).
  { intros g Hg. exact (LazyFrontFacts.fo_glob_below _ _ _ _ FF g (proj1 (proj2 (proj2 (proj2 (proj2 HF')))) g Hg)). }
  (* every goal halts from some height on *)
  assert (Hh : Forall (fun t => exists h, forall n, h <= n ->
     whnf F' (LazyFront.lp_mr P0) n (vlink F' n P0) (vcode P0 declarations (trans t)) [] <> Tbot) ts).
  { apply (All2_Forall_in _ _ ts As HT). intros t A Ht ht.
    pose proof (LazyReflect.sn_cred_code declarations (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.lazy_policy (trans t)
      (Normalization.acc_red1t wfΣ hInj translated sn Γ t A ht)
      (LazyFrontOk.pfrag_rfrag _ _ (LazyEngineTyped.pfrag_trans wfΣ Γ t A ht declarations translated))
      (goal_mem P0 _ ts t FF Ht)) as HA.
    rewrite <- (LazyFrontFacts.fo_mr _ _ _ _ FF) in HA.
    assert (HA' : forall T0, Acc (fun u v => ILRed.cred (ILMachine.mr_rd (LazyFront.lp_mr P0)) (LazyFront.lp_glob P0) (LazyFront.lp_F P0) v u) T0 ->
                   Acc (fun u v => ILRed.cred (ILMachine.mr_rd (LazyFront.lp_mr P0)) (LazyFront.lp_glob P0) F' v u) T0).
    { intros T0 HT0. induction HT0 as [x _ IH]. constructor. intros y Hy. apply IH.
      exact (cred_mono_flags _ _ _ _ HF' _ _ Hy). }
    apply HA' in HA.
    pose proof (goal_scoped P0 _ ts t FF Ht) as Hs. unfold IL.iscoped in Hs.
    apply andb_prop in Hs as [Hs Hat]. apply andb_prop in Hs as [Hcl Hfx].
    destruct (ILLazyTermInst.eval_halts_c F' (ILRed.f_delta F') (LazyFront.lp_mr P0) (LazyFront.lp_gcode P0)
      (LazyFront.lp_glob P0) (LazyFront.lp_ng P0) Hgc Hgb (fun g h => h) _ HA (LazyFront.lp_ng P0) (vcode P0 declarations (trans t)) eq_refl
      Hcl Hfx) as [h Hh].
    { apply Forall_forall. intros g Hg. rewrite forallb_forall in Hat. apply Nat.ltb_lt. rewrite <- GIdx.gidx_ltb_of_nat. apply Hat, Hg. }
    exists h. intros n Hn. exact (proj1 (Hh n n Hn Hn)). }
  destruct (heights _ ts Hh) as [h2 H2].
  exists (Nat.max n1 h2). intros n Hn.
  destruct (HP n ltac:(lia)) as (Er & _ & _).
  exists (mkvprog P0 declarations (trans_local Γ) n (goal_of (map trans ts)) delta),
    (map (fun t => vthunk F' n P0 (vcode P0 declarations t)) (map trans ts)).
  split; [rewrite vload_eq; rewrite Er; reflexivity|].
  rewrite map_map. apply Forall_map. eapply Forall_impl; [exact (H2 n ltac:(lia))|].
  intros t Hnb. cbn beta. unfold vwhnf', vwhnf, vthunk. cbn [force_val]. rewrite Thunk.Thunk.force_delay.
  rewrite (ILLazyTerm.is_bot_false _ Hnb). eauto.
Qed.

End LoadTotal.

(** ** 3. [head]: the bottom of the accumulator nest *)

Section Head.
Variable P : vprog.
Local Abbreviation P0 := (vp_P P).
Local Abbreviation T := (LazyFront.lp_tb P0).
Local Abbreviation ng := (LazyFront.lp_ng P0).
Local Abbreviation ngi := (LazyFront.lp_ngi P0).

(** As [vspine]: the value at the position of the view's head (an atom
    without its arguments; a cofixpoint atom with its encoding; a frozen
    case without its arguments; the fixpoint of a blocked or
    under-applied fixpoint). *)
Fixpoint vhead_val (v : tvalue) : tvalue :=
  match v with
  | Taccu a args =>
      match a with
      | TAid g =>
          if GIdx.gidx_leb ngi g then Taccu (TAid g) []
          else match LazyFront.tb_atom_of T g with
               | LazyFront.ACofix meta i =>
                   let '(_, rest) := cofix_split meta args in Taccu (TAid g) (firstn (#|args| - #|rest|) args)
               | _ => Taccu (TAid g) []
               end
      | TActor r => Taccu (TActor r) []
      | TAclos w => vhead_val w
      | TAapp w => vhead_val w
      | TAlet _ _ _ _ _ => v
      | TAfix r fp =>
          match fp with
          | Tpap (Tfix mfix rho i) _ true => if ILRed.fix_rel_ok mfix i then vhead_val r else Tfix mfix rho i
          | _ => vhead_val r
          end
      | TAproj _ w => vhead_val w
      | TAswitch ci pars pr w brs rho =>
          if frozen P ci then Taccu (TAswitch ci pars pr w brs rho) [] else vhead_val w
      end
  | Tpap (Tfix mfix rho i) _ false => Tfix mfix rho i
  | _ => v
  end.

Local Abbreviation twf := (ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr P0) (LazyFront.lp_glob P0)).

Lemma F_fix : LazyFront.lp_F P0 = LazyFront.lazy_flags (LazyFront.lp_body P0) -> ILRed.f_fix (LazyFront.lp_F P0) = true.
Proof. intros ->. reflexivity. Qed.

(** The head of a forced well-formed value is a forced well-formed value. *)
Lemma vhead_twf (EF : ILRed.f_fix (vF P) = true) :
  forall v, twf v -> ILLazyInv.is_thunk v = false -> twf (vhead_val v) /\ ILLazyInv.is_thunk (vhead_val v) = false.
Proof.
  fix IH 1. intros v Hw Ht. destruct v as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|];
    try (split; [exact Hw|exact Ht]).
  - (* pap *) destruct f as [| |mfix rho i| | | | |]; try (split; [exact Hw|exact Ht]).
    destruct skip; [split; [exact Hw|exact Ht]|]. inversion Hw; subst. split; [assumption|reflexivity].
  - (* accumulator *) inversion Hw as [| | | | | |a' args' Ha Hargs]; subst.
    destruct a as [g|r|w|na d0 A b rho|r fp|p w|ci pars pr w brs rho|w]; cbn [vhead_val].
    + assert (Hid : twf (Taccu (TAid g) [])) by (constructor; [inversion Ha; subst; constructor; assumption|constructor]).
      destruct (GIdx.gidx_leb ngi g); [split; [exact Hid|reflexivity]|].
      destruct (LazyFront.tb_atom_of T g); try (split; [exact Hid|reflexivity]).
      destruct (cofix_split meta args) as [ds rest]. split; [|reflexivity].
      constructor; [exact Ha|apply Forall_firstn, Hargs].
    + split; [|reflexivity]. constructor; [exact Ha|constructor].
    + inversion Ha; subst. split; [assumption|reflexivity].
    + split; [exact Hw|reflexivity].
    + inversion Ha as [| | | |r' mfix rho i pre d Hr Hf Hpre Hd Hl Hrel| | |]; subst.
      unfold ILRed.fix_rel_ok. rewrite Hd. destruct (ILRed.fd_rel_ok d) eqn:Ed.
      * apply IH; [exact Hr|exact (proj2 (Hrel EF eq_refl))].
      * split; [exact Hf|reflexivity].
    + inversion Ha; subst. apply IH; assumption.
    + inversion Ha; subst. destruct (frozen P ci).
      * split; [|reflexivity]. constructor; [exact Ha|constructor].
      * apply IH; assumption.
    + inversion Ha; subst. split; [assumption|reflexivity].
Qed.

(** The spec's second half of [view_holds]: the head is its own weak head. *)
Lemma vhead_whnf (EF : ILRed.f_fix (vF P) = true) n v :
  twf v -> ILLazyInv.is_thunk v = false -> vwhnf' n P (vhead_val v) = Some (vhead_val v).
Proof.
  intros Hw Ht. destruct (vhead_twf EF v Hw Ht) as [Hw' Ht']. unfold vwhnf', vwhnf.
  destruct (vhead_val v) as [| | |ope th| | | |] eqn:E; try discriminate; cbn [force_val is_bot]; try reflexivity.
  exfalso. exact (ILLazyInv.twf_not_bot _ _ _ _ _ Hw').
Qed.

End Head.
