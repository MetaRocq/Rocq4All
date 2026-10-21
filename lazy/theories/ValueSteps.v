(* Distributed under the terms of the MIT license. *)
(** * ValueSteps.v — WP-V3 run 3: [plug], [head], [unfold1], and the
    relative-fuel totality of [load]

    - [vplug] (VL5's operation): the frames re-run on a new head,
      innermost first (kernel: [zip] then the [knr] rows; il2: the
      prototype's [refresh]).  [FApp]: [apply]; [FProj p]: the
      projection's code on the head; [FFix fp]: [apply] of the pending
      fixpoint to the head; [FCase]: the case's code, which the predicate
      closure carries in its first binder's domain ([ValueView.case_pred]),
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
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueInstance ValueOps ValueView.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ILLazyMachine.

(** ** 1. [plug] *)

Section Plug.
Variables (n : nat) (P : vprog).
Local Abbreviation P0 := (vp_P P).
Local Abbreviation T := (LazyFront.lp_tb P0).
Local Abbreviation F := (LazyFront.lp_F P0).
Local Abbreviation mr := (LazyFront.lp_mr P0).
Local Abbreviation G := (vlink n P0).

(** The case code a predicate closure carries ([ValueView.case_pred]). *)
Definition case_code (pred : tvalue)
  : option (IL.cinfo * list IL.il * IL.il * list (list (aname * option IL.il) * IL.il) * list tvalue) :=
  match pred with
  | Tclos (IL.Ilam _ (IL.Icase ci pars pr _ brs) _) rho => Some (ci, pars, pr, brs, rho)
  | _ => None
  end.

(** One frame re-run on a head. *)
Definition plug_frame (Fr : vframe tvalue) (h : tvalue) : tvalue :=
  match Fr with
  | FApp args => apply F mr n G h args
  | FProj p => whnf F mr n G (IL.Iproj (LazyFront.tb_proj T p) (IL.Irel 0)) [h]
  | FFix fp => apply F mr n G fp [h]
  | FCase _ _ _ _ _ pred _ =>
      match case_code pred with
      | Some (ci, pars, pr, brs, rho) => whnf F mr n G (IL.Icase ci pars pr (IL.Irel #|rho|) brs) (rho ++ [h])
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
  intros Hn Hh Hb. pose proof (gtle_link n n' (vp_P P) Hn) as HG.
  destruct Fr as [args|ci u pars pinv pn pred brs|p|fp]; cbn [plug_frame].
  - apply ILLazyMono.apply_mono; [exact Hn|exact HG|exact Hh|apply tles_refl].
  - destruct (case_code pred) as [[[[[ci' pars'] pr'] brs'] rho]|]; [|constructor].
    unfold whnf. apply ILLazyMono.tle_force_val, ILLazyMono.eval_mono; [exact Hn|exact HG| |constructor].
    apply ILLazyMono.tles_app; [apply tles_refl|exact (tles_one _ _ Hh Hb)].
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
  IL.iscoped (LazyFront.lp_ng P0) 0 (vcode P0 declarations (trans t)) = true.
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

Theorem load_total : spec_env (Σ := Σ) (declarations := declarations) -> EngineSpec.SN Σ -> forall Γ ts As,
  wf_local Σ Γ -> All2 (fun t A => typing Σ Γ t A) ts As ->
  exists n0, forall n, n0 <= n ->
    exists P vs, vload n declarations (trans_local Γ) (map trans ts) = Some (P, vs) /\
      Forall (fun v => exists v', vwhnf' n P v = Some v') vs.
Proof.
  intros (wfΣ & hInj & translated) sn Γ ts As wfΓ HT.
  pose proof (LazyEngineImpl.front_env wfΣ translated (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) Γ wfΓ) as EF.
  destruct (LazyFrontOk.reduce_front_total declarations (trans_local Γ) _ EF (pfrag_goal wfΣ translated Γ ts As HT))
    as (n1 & P0 & HP).
  destruct (HP n1 (le_n _)) as (_ & FF & FO).
  pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  (* every goal halts from some height on *)
  assert (Hh : Forall (fun t => exists h, forall n, h <= n ->
     whnf (LazyFront.lp_F P0) (LazyFront.lp_mr P0) n (vlink n P0) (vcode P0 declarations (trans t)) [] <> Tbot) ts).
  { apply (All2_Forall_in _ _ ts As HT). intros t A Ht ht.
    pose proof (LazyReflect.sn_cred_code declarations (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.lazy_policy (trans t)
      (Normalization.acc_red1t wfΣ hInj translated sn Γ t A ht)
      (LazyFrontOk.pfrag_rfrag _ _ (LazyEngineTyped.pfrag_trans wfΣ Γ t A ht declarations translated))
      (goal_mem P0 _ ts t FF Ht)) as HA.
    rewrite <- (LazyFrontFacts.fo_mr _ _ _ _ FF) in HA.
    pose proof (goal_scoped P0 _ ts t FF Ht) as Hs. unfold IL.iscoped in Hs.
    apply andb_prop in Hs as [Hs Hat]. apply andb_prop in Hs as [Hcl Hfx].
    destruct (ILLazyTermInst.eval_halts_c (LazyFront.lp_F P0) (LazyFront.lp_mr P0) (LazyFront.lp_gcode P0)
      (LazyFront.lp_glob P0) (LazyFront.lp_ng P0) (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF)
      (LazyFrontFacts.fo_glob_below _ _ _ _ FF) _ HA (LazyFront.lp_ng P0) (vcode P0 declarations (trans t)) eq_refl
      Hcl Hfx) as [h Hh].
    { apply Forall_forall. intros g Hg. rewrite forallb_forall in Hat. apply Nat.ltb_lt, Hat, Hg. }
    exists h. intros n Hn. exact (proj1 (Hh n n Hn Hn)). }
  destruct (heights _ ts Hh) as [h2 H2].
  exists (Nat.max n1 h2). intros n Hn.
  destruct (HP n ltac:(lia)) as (Er & _ & _).
  exists (mkvprog P0 declarations (trans_local Γ) n (goal_of (map trans ts))),
    (map (fun t => vthunk n P0 (vcode P0 declarations t)) (map trans ts)).
  split; [unfold vload; rewrite Er; reflexivity|].
  rewrite map_map. apply Forall_map. eapply Forall_impl; [exact (H2 n ltac:(lia))|].
  intros t Hnb. cbn beta. unfold vwhnf', vwhnf, vthunk. cbn [force_val]. rewrite Thunk.Thunk.force_delay.
  rewrite (ILLazyTerm.is_bot_false _ Hnb). eauto.
Qed.

End LoadTotal.
