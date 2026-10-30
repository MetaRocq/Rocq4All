(* Distributed under the terms of the MIT license. *)
(** * VGClosHolds.v — the closure lemma [CL] (WP-V2.md §12, item 1 (g))

    The closures the view builds that are not held λ-values themselves:
    fixpoint bodies and case branches ([vclos k b rho]), the case
    predicate ([case_pred]), the Π codomain ([Tclos (Ilam na A B) rho]).
    Each is a closure [Tclos t rho] whose code [t] is a λ-nest of exactly
    [k] binders (domains arbitrary) over a body [tnest_body t] that is not
    a λ; applied to [k] arguments the machine evaluates the body in
    [rev args ++ rho] ([apply_nest]).  Given a witness [b_r] of the body
    (typed, at a context convertible to [Γ ,,, Δ]) whose code is the
    body's decoding, the closure is [vholds_clos] at the reduct [b_t]:
    - enter: the witness [b_r] itself at [Γ ,,, Δ] (the fresh arguments'
      decodings are the binders' atoms, [tr_fresh]);
    - subst: the witness [subst0 (rev ws) b_r], [ws] the arguments'
      witnesses ([held_at_typing], as [inject_holds]);
    - readback: [drop_lams] of the closure's readback is the body's
      readback ([drop_lams_dsubst]).
    The suspension case ([k = 0], [vsusp]) is [CL_susp]. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICAlphaAdmissible PCUICSigmaCalculus PCUICSubstitution PCUICSubslet.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono ILStepCalc.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReadbackTrans LazyReflect
  LazyFrontOk LazyFrontFacts LazyEngineProofs LazyAstLemmas LazyEngineFrag LazyEngineTyped LazyReadbackWhnf ValueDepth
  OriginSyntactic OriginReady.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep VGInstance VGOps VGView VGSteps VGInject
  Red1aSpine Red1aSubst.
From MetaRocq.Lazy Require VGWhnf Red1aCtx.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ILLazyMachine.

(** ** 1. The machine on a λ-nest of exactly [#|args|] binders *)

Section Machine.
Variables (F : ILRed.flags) (mr : ILMachine.mreadings).

Lemma bind_nest_eval : forall n G fn t env rest all skip,
  tnest_arity t = #|rest| -> bind_nest F mr gr_none hk_none n G fn t env rest all skip <> Tbot ->
  exists m, bind_nest F mr gr_none hk_none n G fn t env rest all skip = eval F mr gr_none hk_none m G (tnest_body t) (List.rev rest ++ env) [].
Proof.
  induction n as [|n IH]; intros G fn t env rest all skip Ha Hne; [rewrite bind_nest_0 in Hne; congruence|].
  rewrite bind_nest_S in Hne |- *.
  destruct t as [| | |na A b| | | | | | | |]; cbn in Ha |- *; try (destruct rest; [|discriminate]; exists n; reflexivity).
  destruct rest as [|x rest]; [discriminate|]. injection Ha as Ha.
  cbn in Hne. destruct (IH G fn b (x :: env) rest all skip Ha Hne) as [m Hm].
  exists m. rewrite Hm. cbn [List.rev]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma apply_nest : forall n G t rho args,
  ILRed.f_beta F = true -> tnest_arity t = #|args| -> args <> [] ->
  apply F mr gr_none hk_none n G (Tclos t rho) args <> Tbot ->
  exists m, apply F mr gr_none hk_none n G (Tclos t rho) args = eval F mr gr_none hk_none m G (tnest_body t) (List.rev args ++ rho) [].
Proof.
  intros n G t rho args Hb Ha Hne Hnb.
  destruct args as [|x args]; [congruence|].
  destruct n as [|n]; [rewrite apply_0 in Hnb; congruence|].
  destruct n as [|n]; [rewrite apply_S in Hnb; simpl in Hnb; rewrite grab_0 in Hnb; congruence|].
  destruct t as [| | |na A b| | | | | | | |]; cbn in Ha; try discriminate.
  assert (E : apply F mr gr_none hk_none (S (S n)) G (Tclos (IL.Ilam na A b) rho) (x :: args) =
    if ILRed.f_beta F then bind_nest F mr gr_none hk_none n G (Tclos (IL.Ilam na A b) rho) (IL.Ilam na A b) rho (x :: args) (x :: args) false
    else Taccu (TAclos (Tclos (IL.Ilam na A b) rho)) (x :: args)) by (rewrite apply_S, grab_S; reflexivity).
  rewrite E, Hb in Hnb |- *.
  exact (bind_nest_eval n G _ (IL.Ilam na A b) rho (x :: args) (x :: args) false Ha Hnb).
Qed.

(** Too few arguments for the whole nest: a pap of the closure (the
    case of a λ body under [vclos]'s [k] binders, see the report: its
    decoding is the β-redex [mkIApps (lams k _) _] with the dummy domains). *)
Lemma bind_nest_short : forall n G fn t env rest all skip, #|rest| < tnest_arity t ->
  bind_nest F mr gr_none hk_none n G fn t env rest all skip = Tbot \/ bind_nest F mr gr_none hk_none n G fn t env rest all skip = Tpap fn all skip.
Proof.
  induction n as [|n IH]; intros G fn t env rest all skip Ha; [left; apply bind_nest_0|].
  rewrite bind_nest_S. destruct t as [| | |na A b| | | | | | | |]; cbn in Ha |- *; try lia.
  destruct rest as [|x rest]; [right; reflexivity|]. cbn in Ha. apply IH. lia.
Qed.

Lemma apply_short : forall n G t rho args, ILRed.f_beta F = true -> args <> [] -> #|args| < tnest_arity t ->
  apply F mr gr_none hk_none n G (Tclos t rho) args = Tbot \/ apply F mr gr_none hk_none n G (Tclos t rho) args = Tpap (Tclos t rho) args false.
Proof.
  intros n G t rho args Hb Hne Ha. destruct args as [|x args]; [congruence|].
  destruct n as [|n]; [left; apply apply_0|]. destruct n as [|n]; [left; rewrite apply_S; simpl; apply grab_0|].
  destruct t as [| | |na A b| | | | | | | |]; cbn in Ha; try lia.
  assert (E : apply F mr gr_none hk_none (S (S n)) G (Tclos (IL.Ilam na A b) rho) (x :: args) =
    if ILRed.f_beta F then bind_nest F mr gr_none hk_none n G (Tclos (IL.Ilam na A b) rho) (IL.Ilam na A b) rho (x :: args) (x :: args) false
    else Taccu (TAclos (Tclos (IL.Ilam na A b) rho)) (x :: args)) by (rewrite apply_S, grab_S; reflexivity).
  rewrite E, Hb. apply bind_nest_short. cbn. lia.
Qed.

End Machine.

(** ** 2. λ-nests: the body's scope and the readback under the binders *)

Lemma nest_body_closed : forall t c, IL.iclosed c t = true -> IL.ifix_ok t = true ->
  IL.iclosed (tnest_arity t + c) (tnest_body t) = true /\ IL.ifix_ok (tnest_body t) = true.
Proof.
  intros t. induction t as [| | |na A _ b IH| | | | | | | |]; intros c0 Hc Hf; cbn in *; try (split; assumption).
  apply andb_prop in Hc as [_ Hc]. apply andb_prop in Hf as [_ Hf].
  destruct (IH (S c0) Hc Hf) as [H1 H2]. rewrite <- plus_n_Sm in H1. split; assumption.
Qed.

Lemma drop_lams_dsubst : forall t es j, LazyReadback.drop_lams (tnest_arity t) (ILDecode.dsubst es j t) =
  ILDecode.dsubst es (tnest_arity t + j) (tnest_body t).
Proof.
  intros t. induction t as [| | |na A _ b IH| | | | | | | |]; intros es j; try reflexivity.
  cbn [tnest_arity tnest_body]. rewrite ILStepCalc.dsubst_lam. cbn [LazyReadback.drop_lams].
  rewrite IH. f_equal. lia.
Qed.

(** ** 3. Fresh arguments: their decodings are the binders' atoms *)

Lemma subst_idsn_lift : forall k t, subst (idsn k) 0 (lift k k t) = t.
Proof.
  intros k t. rewrite lift_rename, rename_inst, subst_inst_aux, inst_assoc.
  assert (E : forall i, (ren (lift_renaming k k) ∘s up 0 (subst_fn (idsn k)))%sigma i = ids i).
  { intros i. unfold subst_compose, ren, lift_renaming. cbn [inst]. rewrite up_Upn, Upn_0.
    destruct (Nat.leb_spec k i).
    - unfold subst_fn, ids. rewrite (proj2 (nth_error_None _ _)); [|rewrite idsn_length; lia].
      rewrite idsn_length. f_equal. lia.
    - exact (subst_ids_lt i k H). }
  rewrite (inst_ext _ _ E t). apply subst_ids.
Qed.

Lemma idsn_map k : idsn k = map tRel (seq 0 k).
Proof. induction k as [|k IH]; [reflexivity|]. cbn [idsn]. rewrite seq_S, map_app, IH. reflexivity. Qed.

Lemma rev_map_seq {X} (f : nat -> X) : forall k, List.rev (map f (seq 0 k)) = map (fun j => f (k - 1 - j)) (seq 0 k).
Proof.
  induction k as [|k IH]; [reflexivity|].
  rewrite seq_S at 1. rewrite map_app, rev_app_distr, IH. cbn [map List.rev app seq].
  rewrite <- seq_shift, map_map. f_equal; [f_equal; lia|]. apply map_ext. intros j. f_equal. lia.
Qed.

Section Fresh.
Variables (decls : Ast.Env.global_declarations) (HE : LazyFrontEnv.env_ok decls) (T : LazyFront.tables) (ng : GIdx.gidx) (D lvl : nat).
Local Abbreviation ts tb := (LazyFront.trans_at decls tb lvl LazyFront.strict_policy).

(** The decodings of [k] fresh arguments, last first (the environment
    [rev args ++ rho] of the body). *)
Definition fcodes (k : nat) : list IL.il := List.rev (map (fun i => IL.Iatom (GIdx.gidx_add_nat ng (D + i))) (seq 0 k)).

Lemma fcodes_closed k : forallb (IL.iclosed 0) (fcodes k) = true.
Proof. unfold fcodes. rewrite forallb_rev, forallb_map. apply forallb_forall. reflexivity. Qed.

Lemma tr_fresh k b : IL.isubst (fcodes k) 0 (ts (ValueDepth.tb_at T ng D) k (trans b)) =
  ts (ValueDepth.tb_at T ng (k + D)) 0 (trans b).
Proof.
  rewrite <- (subst_idsn_lift k b) at 2. rewrite OriginSyntactic.tred_trans_subst, OriginSyntactic.tred_trans_lift.
  rewrite (LazyReflect.tr_subst decls (ValueDepth.tb_at T ng (k + D)) lvl _ _ 0 0).
  - cbn [Nat.add]. rewrite length_map, idsn_length, Nat.add_0_r.
    pose proof (ValueDepth.lift_all_plus _ _ k _ _ _ _ (ValueDepth.tb_at_shift T ng D k)) as Hl.
    rewrite !Nat.add_0_r in Hl.
    rewrite (ValueDepth.tr_lift2 decls HE _ _ (ValueDepth.tb_at_agree2 _ _ _ _) lvl _ k k k k Hl).
    f_equal. rewrite idsn_map, !map_map. unfold fcodes. rewrite rev_map_seq.
    apply map_ext_in. intros j Hj. apply in_seq in Hj. cbn [trans]. rewrite LazyReflect.tr_rel.
    destruct (Nat.ltb_spec j 0); [lia|]. rewrite Nat.sub_0_r, ValueDepth.tb_at_binder by lia. do 2 f_equal. lia.
  - rewrite forallb_map, idsn_map, forallb_map. apply forallb_forall. intros j _.
    cbn [trans]. rewrite LazyReflect.tr_rel. reflexivity.
Qed.

Lemma lv_fresh (L0 : LazyFront.leaf -> Prop) k b :
  Forall (ValueDepth.L_at L0 D) (LazyFront.leaves_at lvl decls k (trans b)) ->
  Forall (ValueDepth.L_at L0 (k + D)) (LazyFront.leaves_at lvl decls 0 (trans b)).
Proof.
  intros H. rewrite <- (subst_idsn_lift k b). rewrite OriginSyntactic.tred_trans_subst, OriginSyntactic.tred_trans_lift.
  apply (LazyReflect.lv_subst lvl decls _ _ _ 0 0).
  - rewrite idsn_map, map_map. apply Forall_map, Forall_forall. intros j Hj. apply in_seq in Hj.
    cbn [trans]. rewrite LazyReflect.lv_rel. cbn. constructor; [|constructor]. left. lia.
  - cbn [Nat.add]. rewrite length_map, idsn_length, Nat.add_0_r, (ValueDepth.lv_lift_sh decls HE lvl _ k k).
    apply Forall_map. eapply Forall_impl; [exact H|]. intros l Hl. exact (ValueDepth.L_at_shift L0 D k l Hl).
Qed.

End Fresh.

(** ** 4. The closure lemma *)

Section CL.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation ts P d k t := (LazyFront.trans_at declarations (vtbd P d) lvl LazyFront.strict_policy k t).
Local Abbreviation cnn P Γ x := (canon (decls := declarations) (vtbd P #|Γ|) (trans x)).
Local Abbreviation twf P := (ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
Local Abbreviation holds := (vholds Σ declarations).

Lemma HE : LazyFrontEnv.env_ok declarations.
Proof. destruct HS as (wfΣ & _ & translated). exact (f_HE wfΣ translated [] localenv_nil). Qed.

Lemma vctx_ok_app P Γ Δ : vctx_ok declarations P Γ -> assumptions Δ -> vctx_ok declarations P (Γ ,,, Δ).
Proof.
  intros (Ed & Er & Γ0 & Δ0 & -> & Ec & HΔ0) HΔ. split; [exact Ed|]. split; [exact Er|].
  exists Γ0, (Δ0 ,,, Δ). split; [unfold app_context; apply app_assoc|]. split; [exact Ec|].
  unfold app_context; apply List.Forall_app; split; assumption.
Qed.

Local Abbreviation fc P Γ k := (fcodes (LazyFront.lp_ngi (vp_P P)) (#|Γ| - #|vp_ctx P|) k).

Lemma fresh_tdecs P Γ Δ : vctx_ok declarations P Γ ->
  ILLazyDecode.tdecs (List.rev (vfresh_args P #|Γ| Δ)) (fc P Γ #|Δ|).
Proof.
  intros Hc. pose proof (vctx_len Hc) as Hle. unfold fcodes, vfresh_args. apply ILLazyDecode.tdecs_rev.
  generalize (seq 0 #|Δ|). intros l. induction l as [|i l IH]; constructor; [|exact IH].
  unfold vfresh. replace (#|Γ| + i - #|vp_ctx P|)%nat with (#|Γ| - #|vp_ctx P| + i)%nat by lia.
  exact (ILLazyDecode.td_accu _ [] _ [] (ILLazyDecode.tda_id _) ILLazyDecode.tds_nil).
Qed.

Lemma fresh_twf P Γ Δ : vctx_ok declarations P Γ -> Forall (twf P) (vfresh_args P #|Γ| Δ).
Proof.
  intros Hc. pose proof (vctx_len Hc) as Hle. pose proof Hc as (_ & Er & _).
  unfold vfresh_args. apply Forall_map, Forall_forall. intros i _.
  constructor; [|constructor]. constructor. unfold vF. destruct (vp_delta P); [|reflexivity].
  rewrite (f_F P Er). cbn. rewrite (f_body_add P Er). reflexivity.
Qed.

Lemma vfresh_args_length P d Δ : #|vfresh_args P d Δ| = #|Δ|.
Proof. unfold vfresh_args. rewrite length_map, length_seq. reflexivity. Qed.

(** The body's code in the environment of the fresh arguments is the
    witness's canonical code one context deeper. *)
Lemma fresh_code P Γ Δ es body b_r : vctx_ok declarations P Γ -> forallb (IL.iclosed 0) es = true ->
  ILDecode.dsubst es #|Δ| body = ts P #|Γ| #|Δ| (trans b_r) ->
  ILDecode.dsubst (fc P Γ #|Δ| ++ es) 0 body = cnn P (Γ ,,, Δ) b_r.
Proof.
  intros Hc Hes E. pose proof (vctx_len Hc) as Hle.
  unfold ILDecode.dsubst in *. rewrite <- IL.isubst_compose by exact Hes.
  assert (El : #|fc P Γ #|Δ| | = #|Δ|) by (unfold fcodes; rewrite List.length_rev, length_map, length_seq; reflexivity).
  rewrite El, Nat.add_0_r, E. unfold vtbd. rewrite tr_fresh by exact HE. unfold canon, vtbd.
  rewrite app_context_length. do 2 f_equal. lia.
Qed.

Lemma fresh_leaves P Γ Δ b_r : vctx_ok declarations P Γ ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b_r)) ->
  Forall (vL P #|Γ ,,, Δ|) (LazyFront.leaves_at lvl declarations 0 (trans b_r)).
Proof.
  intros Hc H. pose proof (vctx_len Hc) as Hle. unfold vL in *.
  replace (#|Γ ,,, Δ| - #|vp_ctx P|)%nat with (#|Δ| + (#|Γ| - #|vp_ctx P|))%nat by (rewrite app_context_length; lia).
  exact (lv_fresh declarations HE _ _ _ _ _ H).
Qed.

(** The machine side, shared by the two apply clauses: a well-formed
    closure over a λ-nest of exactly [#|args|] binders, applied, is the
    body's evaluation in [rev args ++ rho]; its decoding is a reduct of the
    body's code under the arguments' and the environment's decodings. *)
(** VG: the program's table is [gtab_ok] only in the non-block fragment
    ([f_vG]), so the closure and its arguments are [twf_nb] and the run is
    sound at [ired_nb] ([eval_sound_nb]); the conclusion is weakened to
    [ired] ([ired_nb_ired]) as in [ValueClosHolds]. *)
Lemma apply_clos_sound_nb n P t rho args v' as_ es :
  LazyEngine.reduce_front (vp_fuel P) (vp_decls P) (vp_ctx P) (vp_goal P) = Some (vp_P P) ->
  (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) (Tclos t rho) -> Forall (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) args -> tnest_arity t = #|args| -> args <> [] ->
  ILLazyDecode.tdecs (List.rev args) as_ -> ILLazyDecode.tdecs rho es ->
  vapply n P (Tclos t rho) args = Some v' ->
  (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) v' /\ exists u, ILLazyDecode.tdec v' u /\
    ILRed.ired_nb (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))
      (ILDecode.dsubst (as_ ++ es) 0 (tnest_body t)) u.
Proof.
  intros Er Hw Hargs Ha Hne Has Hes Hv. unfold vapply in Hv.
  destruct (is_bot (apply _ _ gr_none hk_none n _ (Tclos t rho) args)) eqn:Eb; [discriminate|]. injection Hv as <-.
  pose proof (ILLazySound.is_bot_false _ Eb) as Hnb.
  assert (Hbeta : ILRed.f_beta (vF P) = true) by exact (f_vbeta P Er).
  destruct (apply_nest _ _ n _ t rho args Hbeta Ha Hne Hnb) as [m Em]. rewrite Em in Hnb |- *.
  assert (Hrho : Forall (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) rho /\ IL.iclosed #|rho| t = true /\ IL.ifix_ok t = true)
    by (inversion Hw; subst; auto).
  destruct Hrho as (Hrho & Hcl & Hfx).
  destruct (nest_body_closed t _ Hcl Hfx) as [Hcl' Hfx'].
  assert (Hcl'' : IL.iclosed #|List.rev args ++ rho| (tnest_body t) = true)
    by (rewrite length_app, List.length_rev, <- Ha; exact Hcl').
  destruct (ILLazySound.eval_sound_nb _ _ _ _ _ (vF_ired_nb P _ _) m _ (tnest_body t) (List.rev args ++ rho) []
    (f_vG P Er)
    (proj2 (List.Forall_app _ _ _) (conj (Forall_rev Hargs) Hrho)) (Forall_nil _) Hcl'' Hfx' Hnb) as [Hw' Hd].
  split; [exact Hw'|].
  destruct (Hd (as_ ++ es) [] (ILLazyDecode.tdecs_app _ _ _ _ Has Hes) ILLazyDecode.tds_nil) as (u & Hu & HR).
  exists u. split; [exact Hu|]. rewrite (f_mr P Er) in HR. exact HR.
Qed.

(** The full-[ired] form ([apply_clos_sound_nb] weakened), for the consumers still on [ired]. *)
Corollary apply_clos_sound n P t rho args v' as_ es :
  LazyEngine.reduce_front (vp_fuel P) (vp_decls P) (vp_ctx P) (vp_goal P) = Some (vp_P P) ->
  (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) (Tclos t rho) -> Forall (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) args -> tnest_arity t = #|args| -> args <> [] ->
  ILLazyDecode.tdecs (List.rev args) as_ -> ILLazyDecode.tdecs rho es ->
  vapply n P (Tclos t rho) args = Some v' ->
  (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) v' /\ exists u, ILLazyDecode.tdec v' u /\
    ILRed.ired (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))
      (ILDecode.dsubst (as_ ++ es) 0 (tnest_body t)) u.
Proof.
  intros Er Hw Hargs Ha Hne Has Hes Hv.
  destruct (apply_clos_sound_nb n P t rho args v' as_ es Er Hw Hargs Ha Hne Has Hes Hv) as [Hw' (u & Hu & HR)].
  split; [exact Hw'|]. exists u. split; [exact Hu|exact (ILRed.ired_nb_ired _ _ _ _ _ HR)].
Qed.

(** **CL_body** (W3-HOLDS-PLAN §1.1): the typed body lemma.  A well-formed closure over a
    λ-nest of exactly [#|args|] binders, applied, is the evaluation of its body in
    [rev args ++ rho] ([apply_nest]; the kernel's [cClosure] enters a closure the same way: the
    body in the extended environment, the λ wrapper is bookkeeping).  With the extended
    environment typed ([vtys … σ Θ]) and the body's code typed at [t0] under [Θ], the configuration
    is typed at [subst0 σ t0] ([ceval_sub0]), the machine types its result ([vty_eval_at]), and the
    result holds of a term convertible to it ([holds_of_vty]).  No [vty] of the closure itself is
    used: the view's closures (dummy λ-domains, [ValueView.lams]) have none. *)
Local Abbreviation twfnb P := (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P))
  (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).

Theorem CL_body n P Γ' Θ t rho args σ t0 A v' :
  vctx_ok declarations P Γ' -> wf_local Σ Γ' ->
  twfnb P (Tclos t rho) -> Forall (twfnb P) args -> tnest_arity t = #|args| -> args <> [] ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ' (List.rev args ++ rho) σ Θ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ' #|Θ| (tnest_body t) t0 -> typing Σ (Γ' ,,, Θ) t0 A ->
  vapply n P (Tclos t rho) args = Some v' ->
  ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ' (subst0 σ t0) (subst0 σ A) v' ∥.
Proof.
  intros Hc wfΓ Hw Hargs Ha Hne hs hcode ht Hv. pose proof HS as (wfΣ & hInj & translated).
  pose proof Hc as (Ed & Er & _).
  unfold vapply in Hv. set (w := apply _ _ gr_none hk_none n _ (Tclos t rho) args) in Hv.
  destruct (is_bot w) eqn:Eb; [discriminate|]. injection Hv as <-.
  pose proof (ILLazySound.is_bot_false _ Eb) as Hnb.
  destruct (vty_G_at HS P Γ' Hc wfΓ) as [hG _].
  pose proof (proj1 (ILLazySound.apply_sound_nb _ _ _ _ _ (vF_ired_nb P _ _) n (vp_G P) _ args hG Hw Hargs Hnb)) as Hw'.
  assert (Hbeta : ILRed.f_beta (vF P) = true) by exact (f_vbeta P Er).
  destruct (apply_nest _ _ n _ t rho args Hbeta Ha Hne Hnb) as [m Em]. fold w in Em.
  assert (Hrho : Forall (twfnb P) rho /\ IL.iclosed #|rho| t = true /\ IL.ifix_ok t = true)
    by (inversion Hw; subst; auto).
  destruct Hrho as (Hrho & Hcl & Hfx).
  destruct (nest_body_closed t _ Hcl Hfx) as [Hcl' Hfx'].
  assert (Hcl'' : IL.iclosed #|List.rev args ++ rho| (tnest_body t) = true)
    by (rewrite length_app, List.length_rev, <- Ha; exact Hcl').
  pose proof (ValueTypedRowsEval.ceval_sub0 wfΣ hInj _ _ _ hs hcode ht) as hce.
  assert (Hnb' : eval (vF P) (LazyFront.lp_mr (vp_P P)) gr_none hk_none m (vp_G P)
    (tnest_body t) (List.rev args ++ rho) [] <> Tbot) by (rewrite <- Em; exact Hnb).
  destruct (vty_eval_at HS m P Γ' (tnest_body t) (List.rev args ++ rho) [] _ _ Hc wfΓ
    (proj2 (List.Forall_app _ _ _) (conj (Forall_rev Hargs) Hrho)) (Forall_nil _) Hcl'' Hfx' hce Hnb')
    as [(t' & hv' & c1)].
  rewrite <- Em in hv'.
  destruct (holds_of_vty HS P Γ' w t' _ Hc wfΓ Hw' hv') as [(u & Hu & c2)].
  constructor. exists u. split; [exact Hu|]. exact (ValueTypedSubst.conv_trans wfΣ c1 c2).
Qed.

End CL.

(** ** 5. The closures of the view *)

Lemma tnest_arity_lams k b : tnest_arity (lams k b) = (k + tnest_arity b)%nat.
Proof. induction k as [|k IH]; cbn [lams tnest_arity]; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma tnest_body_lams k b : tnest_body (lams k b) = tnest_body b.
Proof. induction k as [|k IH]; cbn [lams tnest_body]; [reflexivity|]. exact IH. Qed.

Lemma tnest_body_0 b : tnest_arity b = 0 -> tnest_body b = b.
Proof. destruct b; cbn; congruence. Qed.

Lemma iclosed_lams k b : forall c, IL.iclosed c (lams k b) = IL.iclosed (k + c) b.
Proof.
  induction k as [|k IH]; intros c; cbn [lams]; [reflexivity|].
  cbn [IL.iclosed andb]. rewrite IH. rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma ifix_ok_lams k b : IL.ifix_ok (lams k b) = IL.ifix_ok b.
Proof. induction k as [|k IH]; cbn [lams]; [reflexivity|]. exact IH. Qed.

Section Shapes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation ts P d k t := (LazyFront.trans_at declarations (vtbd P d) lvl LazyFront.strict_policy k t).
Local Abbreviation twf P := (ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).

Local Abbreviation twfnb P := (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P))
  (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).

(** The parent's witness side, shared by the shapes (W3-HOLDS-PLAN §1.1): the held body [b] is a
    piece of the parent's [vty] witness, so it is typed; the closure's code, its environment's
    typing and [b]'s relation to the instance of the code come from the parent's [vty] inversion
    (ViewHolds), per shape. *)
Definition clos_wit (P : vprog) (Γ Δ : context) (b : term) : Type :=
  vctx_ok declarations P Γ × assumptions Δ × wf_local Σ (Γ ,,, Δ) × ∑ B, typing Σ (Γ ,,, Δ) b B.

(** Suspensions ([#|Δ| = 0]): [vsusp_vty_at] directly, no [apply].  The parent supplies the
    environment's typing [vtys Γ rho s Ξ], the code typed at [t0] under [Ξ], and [b] convertible to
    [subst0 s t0] (under the rb-pin [b] is [subst0 s' t0] for the readback [s'] of the slots,
    [ValueTypedReadback.vtys_rb]'s [csub s s'], so the slack is needed). *)
Theorem CL_susp P Γ Δ b bc rho es' Ξ s t0 A0 :
  clos_wit P Γ Δ b -> #|Δ| = 0 ->
  Forall (twfnb P) rho -> IL.iclosed #|rho| bc = true -> IL.ifix_ok bc = true ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Ξ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ #|Ξ| bc t0 -> typing Σ (Γ ,,, Ξ) t0 A0 ->
  (∑ B0, cumulSpec0 typing Σ Γ Conv (subst0 s t0) b B0) ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' 0 bc = ts P #|Γ| 0 (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans b)) ->
  vholds_clos Σ declarations P Γ (vclos P 0 bc rho) Δ b.
Proof.
  intros (Hc & HΔ & wΔ & _) E0 Hrho Hcl Hfx hs hcode ht0 (B0 & cb) Ees' Erb HLb.
  apply length_zero_iff_nil in E0. subst Δ. cbn [vclos]. pose proof HS as (wfΣ & hInj & _).
  assert (wfΓ : wf_local Σ Γ) by exact wΔ.
  assert (Happ : forall n v', vapply n P (vsusp P bc rho) [] = Some v' -> v' = vsusp P bc rho).
  { intros n v'. unfold vapply. rewrite ILLazyMachine.M.apply_nil. cbn; intros E; injection E as <-; reflexivity. }
  assert (Hor : forall B, typing Σ Γ b B -> ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ b B (vsusp P bc rho) ∥).
  { intros B hb.
    destruct (vsusp_vty_at HS P Γ bc rho Ξ s t0 A0 Hc wfΓ Hrho
      Hcl Hfx hs hcode ht0) as [hv].
    destruct (holds_of_vty HS P Γ _ _ _ Hc wfΓ (vsusp_twf HS P Γ bc rho Hc Hrho Hcl Hfx) hv) as [(u & Hu & c)].
    constructor. exists u. split; [exact Hu|].
    pose proof (ValueTypedSubst.conv_sym cb) as cb'.
    pose proof (ValueTypedSubst.conv_at wfΣ cb' hb) as cbB.
    pose proof (ValueTypedSubst.conv_at wfΣ c (ValueTypedSubst.conv_r wfΣ cbB)) as cuB.
    exact (ValueTypedSubst.conv_trans wfΣ cbB cuB). }
  split; [|split].
  - intros n B v' _ _ hb Hv. cbn [vfresh_args length seq map] in Hv. rewrite (Happ n v' Hv). exact (Hor B hb).
  - intros n vs ts0 C v' Hvs hs' hC Hv.
    pose proof (subslet_length hs') as El. rewrite List.length_rev in El. cbn in El.
    apply length_zero_iff_nil in El. subst ts0. inversion Hvs; subst.
    rewrite (Happ n v' Hv). cbn [List.rev] in hC |- *. rewrite subst_empty in hC |- *. exact (Hor C hC).
  - exists (ILDecode.dsubst es' 0 bc). split; [|split; [exact Erb|exact HLb]].
    unfold vsusp. rewrite LazyReadbackFacts.trbw_thunk, Ees'. reflexivity.
Qed.

End Shapes.

(** ** 6. The generic closure lemma ([CL_gen], W3c-3)

    The two apply clauses are [CL_body] in an environment extended by the arguments: the actual
    ones (clause 2, at [Γ]) or the fresh variables (clause 1, at [Γ ,,, Δ], everything weakened).
    The held [b] is the instance [subst s' #|Δ0| t0] at the readback [s'] of the slots, the machine
    types the body at the typed [s]; [subslet_csub] moves the arguments' typing from [s'] to [s]
    and extends the pair of substitutions slot-wise. *)

Lemma subst_ids_lift k s t0 :
  subst0 (idsn k ++ map (lift0 k) s) (lift k (k + #|s|) t0) = subst s k t0.
Proof.
  rewrite subst_app_simpl, idsn_length. cbn [Nat.add].
  pose proof (distr_lift_subst_rec t0 s k k 0) as E. rewrite !Nat.add_0_r in E. rewrite <- E.
  apply subst_idsn_lift.
Qed.

Lemma assumptions_assumption_context Δ : assumptions Δ -> assumption_context Δ.
Proof.
  induction Δ as [|[na [b|] A sd] Δ IH]; intros h; [constructor| |].
  - inversion h as [|? ? e]; discriminate e.
  - inversion h; subst. constructor. exact (IH ltac:(assumption)).
Qed.

Lemma assumptions_subst_context_inv s k Δ : assumptions (subst_context s k Δ) -> assumptions Δ.
Proof.
  induction Δ as [|[na [b|] A sd] Δ IH]; intros h; [constructor| |];
    rewrite subst_context_snoc in h; inversion h as [|? ? e h']; [discriminate e|].
  constructor; [reflexivity|exact (IH h')].
Qed.

Lemma assumptions_lift_context n k Δ : assumptions Δ -> assumptions (lift_context n k Δ).
Proof.
  induction Δ as [|[na [b|] A sd] Δ IH]; intros h; [constructor| |]; inversion h as [|? ? e h']; [discriminate e|].
  rewrite lift_context_snoc0. constructor; [reflexivity|exact (IH h')].
Qed.

Lemma assumptions_context_assumptions Δ : assumptions Δ -> context_assumptions Δ = #|Δ|.
Proof.
  induction Δ as [|[na [b|] A sd] Δ IH]; intros h; [reflexivity| |]; inversion h as [|? ? e h']; [discriminate e|].
  cbn. f_equal. exact (IH h').
Qed.

Section Gen0.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).
Local Abbreviation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

(** Arguments typed against the readback instance [subst_context s' 0 Δ0], each convertible to a
    witness [r], make the witnesses typed against the [s]-instance, and the pair of extended
    substitutions a [csub] of [Ξ ,,, Δ0]. *)
Lemma subslet_csub {Γ s s' Ξ Δ0 rs ts} : ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ -> assumptions Δ0 ->
  wf_local Σ (Γ ,,, Ξ ,,, Δ0) ->
  All2 (fun r t => ∑ B, conv Γ r t B) rs ts -> subslet Σ Γ ts (subst_context s' 0 Δ0) ->
  subslet Σ Γ rs (subst_context s 0 Δ0) × ValueTypedSubst.csub (Σ := Σ) Γ (rs ++ s) (ts ++ s') (Ξ ,,, Δ0).
Proof.
  intros hcs. induction Δ0 as [|[na [bd|] A sA] Δ0 IH] in rs, ts |- *; intros hΔ wf hrt hsl.
  - inversion hsl; subst. inversion hrt; subst. split; [constructor|exact hcs].
  - exfalso. inversion hΔ as [|? ? e _]; discriminate e.
  - pose proof (hΔ' := Forall_inv_tail hΔ).
    rewrite subst_context_snoc in hsl. cbn [subst_decl map_decl decl_body decl_type option_map] in hsl.
    inversion hsl as [|? ts' ? ? t ? hsl' ht|]; subst.
    inversion hrt as [|r ? rs' ? (B & c) hrt']; subst.
    pose proof (wf' := fst (All_local_env_tip wf)).
    destruct (IH rs' ts' hΔ' wf' hrt' hsl') as [hsr hcs'].
    pose proof (hA := unlift_TypUniv (ValueTypedSubst.wf_local_vass_inv (Γ := Γ ,,, Ξ ,,, Δ0) wf)).
    rewrite <- app_context_assoc in hA.
    pose proof (cA := ValueTypedSubst.csub_conv wfΣ hInj hcs' A (tSort sA) hA). cbn [subst] in cA.
    pose proof (l1 := subslet_length hsl'). pose proof (l2 := subslet_length hsr).
    rewrite subst_context_length in l1, l2.
    assert (Et : subst0 ts' (subst s' (#|Δ0| + 0) A) = subst0 (ts' ++ s') A)
      by (rewrite subst_app_simpl, l1, Nat.add_0_r; reflexivity).
    assert (Er : subst0 rs' (subst s (#|Δ0| + 0) A) = subst0 (rs' ++ s) A)
      by (rewrite subst_app_simpl, l2, Nat.add_0_r; reflexivity).
    rewrite Et in ht.
    pose proof (c' := ValueTypedSubst.conv_at wfΣ (ValueTypedSubst.conv_sym c) ht).
    pose proof (hr := type_Cumul Σ Γ r _ _ sA (ValueTypedSubst.conv_r wfΣ c') (ValueTypedSubst.conv_l wfΣ cA)
      (ValueTypedSubst.conv_sym cA)).
    pose proof (c'' := ValueTypedSubst.conv_at wfΣ (ValueTypedSubst.conv_sym c') hr).
    split.
    + rewrite subst_context_snoc. cbn [subst_decl map_decl decl_body decl_type option_map].
      unfold subst_decl, map_decl. cbn [decl_name decl_body decl_type decl_sort option_map].
      constructor; [exact hsr|]. rewrite Er. exact hr.
    + exact (ValueTypedSubst.csub_ass _ _ _ _ _ _ _ _ _ hcs' c'').
Qed.

Lemma subslet_all2_refl {Γ ts Δ} : subslet Σ Γ ts Δ -> All2 (fun r t => ∑ B, conv Γ r t B) ts ts.
Proof.
  induction 1 as [|Δ s na sT t T h IH ht|Δ s na sT t T h IH ht]; constructor; try exact IH;
    eexists; exact (ValueTypedSubst.conv_refl ht).
Qed.

(** A [csub] weakened by a context. *)
Lemma csub_lift {Γ Δ s s' Ξ} : wf_local Σ (Γ ,,, Δ) -> ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ ->
  ValueTypedSubst.csub (Σ := Σ) (Γ ,,, Δ) (map (lift0 #|Δ|) s) (map (lift0 #|Δ|) s') (lift_context #|Δ| 0 Ξ).
Proof.
  intros hwf. pose proof (hwfΓ := fst (All_local_env_app_inv hwf)).
  assert (wk : forall t u T, conv Γ t u T -> conv (Γ ,,, Δ) (lift0 #|Δ| t) (lift0 #|Δ| u) (lift0 #|Δ| T))
    by (intros t u T h; exact (PCUICWeakeningTyp.weakening_cumulSpec0_0 (wfΣ := wfΣ) hwf (wf_local_closed_context hwfΓ) h)).
  induction 1 as [|s s' Ξ na sA A a a' h IH ca|s s' Ξ na sA d A a a' h IH cd ca].
  - constructor.
  - rewrite lift_context_snoc. cbn [map lift_decl map_decl decl_body decl_type option_map].
    constructor; [exact IH|]. pose proof (wk _ _ _ ca) as c.
    rewrite ValueTypedWeaken.lift_subst0, (fst (ValueTypedSubst.csub_length h)) in c. rewrite Nat.add_0_r. exact c.
  - rewrite lift_context_snoc. cbn [map lift_decl map_decl decl_body decl_type option_map].
    pose proof (wk _ _ _ ca) as c. pose proof (wk _ _ _ cd) as c0.
    rewrite ValueTypedWeaken.lift_subst0 in c. do 2 rewrite ValueTypedWeaken.lift_subst0 in c0.
    rewrite (fst (ValueTypedSubst.csub_length h)) in c, c0. rewrite Nat.add_0_r. cbn [decl_type].
    constructor; [exact IH|exact c0|exact c].
Qed.

End Gen0.

Section Gen.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation ts P d k t := (LazyFront.trans_at declarations (vtbd P d) lvl LazyFront.strict_policy k t).
Local Abbreviation twfnb P := (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P))
  (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Abbreviation vty P := (ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P)).

Lemma fresh_twfnb P Γ Δ : vctx_ok declarations P Γ -> Forall (twfnb P) (vfresh_args P #|Γ| Δ).
Proof.
  intros Hc. pose proof Hc as (_ & Er & _).
  unfold vfresh_args. apply Forall_map, Forall_forall. intros i _.
  constructor; [|constructor]. constructor. unfold vF. destruct (vp_delta P); [|reflexivity].
  rewrite (f_F P Er). cbn. rewrite (f_body_add P Er). reflexivity.
Qed.

Lemma All2_map_seq {X Y} (R : X -> Y -> Type) f g k : (forall j, j < k -> R (f j) (g j)) ->
  All2 R (map f (seq 0 k)) (map g (seq 0 k)).
Proof.
  intros h. assert (H : forall l, (forall j, In j l -> j < k) -> All2 R (map f l) (map g l)).
  { induction l as [|j l IH]; intros hl; constructor; [apply h, hl; left; reflexivity|].
    apply IH. intros i hi. apply hl. right. exact hi. }
  apply H. intros j hj. apply in_seq in hj. lia.
Qed.

(** The fresh variables, innermost first, are typed accumulators at [idsn #|Δ|] ([fresh_holds]'s
    slot at every depth). *)
Lemma vfresh_vty_all P Γ Δ : vctx_ok declarations P Γ -> wf_local Σ (Γ ,,, Δ) ->
  All2 (fun v a => ∑ A, vty P (Γ ,,, Δ) v a A) (List.rev (vfresh_args P #|Γ| Δ)) (idsn #|Δ|).
Proof.
  intros Hc wfx. pose proof (vctx_len Hc) as Hle. pose proof Hc as (Ed & Er & _).
  unfold vfresh_args. rewrite rev_map_seq, idsn_map. apply All2_map_seq. intros j hj.
  destruct (nth_error Δ j) as [d|] eqn:Ed0; [|apply nth_error_None in Ed0; lia].
  assert (ht : typing Σ (Γ ,,, Δ) (tRel j) (lift0 (S j) (decl_type d))).
  { apply type_Rel; [exact wfx|]. unfold app_context. rewrite nth_error_app_lt by exact hj. exact Ed0. }
  set (k := (#|Γ ,,, Δ| - #|vp_ctx P|)).
  assert (Eg : LazyFront.tb_atom (vtbd P #|Γ ,,, Δ|) (LazyFront.AHyp j) =
    GIdx.gidx_add_nat (LazyFront.lp_ngi (vp_P P)) (#|Γ| + (#|Δ| - 1 - j) - #|vp_ctx P|)).
  { unfold vtbd. fold k. rewrite ValueDepth.tb_at_binder by (unfold k; rewrite app_context_length; lia).
    f_equal. unfold k. rewrite app_context_length. lia. }
  exists (lift0 (S j) (decl_type d)).
  change (tRel j) with (mkApps (tRel j) []). unfold vfresh.
  apply ValueTyped.vty_accu; [|constructor|exact ht].
  apply (ValueTyped.va_id _ _ _ _ _ _ _ (lift0 (S j) (decl_type d))); [reflexivity| |exact ht].
  split; [|split].
  - unfold ValueTyped.tsd. cbn [mkApps trans]. rewrite LazyReflect.tr_rel. cbn [Nat.ltb Nat.leb].
    rewrite Nat.sub_0_r, Eg. reflexivity.
  - cbn [mkApps trans]. rewrite LazyReflect.lv_rel. cbn. constructor; [|constructor]. unfold vL. fold k. cbn. left.
    unfold k. rewrite app_context_length. lia.
  - reflexivity.
Qed.

(** The same, the witnesses reading back to the variables. *)
Lemma vfresh_vty_rb_all P Γ Δ : vctx_ok declarations P Γ -> wf_local Σ (Γ ,,, Δ) ->
  All2 (fun v a => ∑ A (h : vty P (Γ ,,, Δ) v a A), ValueTypedReadback.rb h = a) (List.rev (vfresh_args P #|Γ| Δ)) (idsn #|Δ|).
Proof.
  intros Hc wfx. pose proof (vctx_len Hc) as Hle. pose proof Hc as (Ed & Er & _).
  unfold vfresh_args. rewrite rev_map_seq, idsn_map. apply All2_map_seq. intros j hj.
  destruct (nth_error Δ j) as [d|] eqn:Ed0; [|apply nth_error_None in Ed0; lia].
  assert (ht : typing Σ (Γ ,,, Δ) (tRel j) (lift0 (S j) (decl_type d))).
  { apply type_Rel; [exact wfx|]. unfold app_context. rewrite nth_error_app_lt by exact hj. exact Ed0. }
  set (k := (#|Γ ,,, Δ| - #|vp_ctx P|)).
  assert (Eg : LazyFront.tb_atom (vtbd P #|Γ ,,, Δ|) (LazyFront.AHyp j) =
    GIdx.gidx_add_nat (LazyFront.lp_ngi (vp_P P)) (#|Γ| + (#|Δ| - 1 - j) - #|vp_ctx P|)).
  { unfold vtbd. fold k. rewrite ValueDepth.tb_at_binder by (unfold k; rewrite app_context_length; lia).
    f_equal. unfold k. rewrite app_context_length. lia. }
  exists (lift0 (S j) (decl_type d)).
  simple refine (existT _ _ _). {
  change (tRel j) with (mkApps (tRel j) []). unfold vfresh.
  apply ValueTyped.vty_accu; [|constructor|exact ht].
  apply (ValueTyped.va_id _ _ _ _ _ _ _ (lift0 (S j) (decl_type d))); [reflexivity| |exact ht].
  split; [|split].
  - unfold ValueTyped.tsd. cbn [mkApps trans]. rewrite LazyReflect.tr_rel. cbn [Nat.ltb Nat.leb].
    rewrite Nat.sub_0_r, Eg. reflexivity.
  - cbn [mkApps trans]. rewrite LazyReflect.lv_rel. cbn. constructor; [|constructor]. unfold vL. fold k. cbn. left.
    unfold k. rewrite app_context_length. lia.
  - reflexivity.
}
  reflexivity.
Qed.

(** The held arguments' witnesses: typed, each convertible to its argument. *)
Lemma holds_wits P Γ vs ts0 : Forall2 (fun v t => holds P Γ v t) vs ts0 ->
  ∥ ∑ rs, All2 (fun v r => ∑ A, vty P Γ v r A) vs rs × All2 (fun r t => ∑ B, conv Γ r t B) rs ts0 ∥.
Proof.
  pose proof HS as (wfΣ & hInj & _).
  induction 1 as [|v t vs ts0 hv _ IH]; [constructor; exists []; split; constructor|].
  destruct hv as (_ & hw & hwit & _).
  destruct (vwit_typed wfΣ hInj hw hwit) as [(r & B & hvr & _ & c)].
  destruct IH as [(rs & h1 & h2)]. constructor. exists (r :: rs).
  split; constructor; try assumption; eexists; eassumption.
Qed.

Lemma holds_twfnbs P Γ vs ts0 : Forall2 (fun v t => holds P Γ v t) vs ts0 -> Forall (twfnb P) vs.
Proof. induction 1 as [|v t vs ts0 hv _ IH]; constructor; [exact (proj1 (proj2 hv))|exact IH]. Qed.

Lemma origin_conv P Γ x y T C v' : vorigin (Σ := Σ) (declarations := declarations) P Γ x T v' ->
  conv Γ x y T -> typing Σ Γ y C -> vorigin (Σ := Σ) (declarations := declarations) P Γ y C v'.
Proof.
  pose proof HS as (wfΣ & _ & _). intros (u & Hu & c) cxy hy. exists u. split; [exact Hu|].
  exact (ValueTypedSubst.conv_at wfΣ (ValueTypedSubst.conv_trans wfΣ (ValueTypedSubst.conv_sym cxy) c) hy).
Qed.

(** **CL_gen** (W3c-3): a closure over a λ-nest of [#|Δ|] binders whose body's code is typed at
    [t0] under [Ξ ,,, Δ0], the environment typed at [s] over [Ξ], and the held [b] (and [Δ]) the
    instance at a convertible [s'] (the readback of the slots under the rb-pin).  Clause 2 is
    [CL_body] at [Ξ ,,, Δ0] with the arguments' witnesses prepended ([vtys_app_ass]), moved from
    [s'] to [s] by [subslet_csub]; clause 1 the same at [Γ ,,, Δ] with the fresh variables at
    [idsn #|Δ|], everything weakened ([vtys_lift], [csub_lift], [code_lift], [weakening_typing]);
    clause 3 the readback of the closure ([trbw_clos], [drop_lams_dsubst]). *)
Theorem CL_gen P Γ Δ Δ0 b t rho Ξ s s' t0 A0 es' :
  vctx_ok declarations P Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  twfnb P (Tclos t rho) -> tnest_arity t = #|Δ| -> #|Δ| <> 0 ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Ξ -> ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ (#|Δ0| + #|Ξ|) (tnest_body t) t0 ->
  typing Σ (Γ ,,, Ξ ,,, Δ0) t0 A0 ->
  Δ = subst_context s' 0 Δ0 -> b = subst s' #|Δ0| t0 ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' #|Δ| (tnest_body t) = ts P #|Γ| #|Δ| (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  vholds_clos Σ declarations P Γ (Tclos t rho) Δ b.
Proof.
  intros Hc HΔ wΔ Hw Ha Hk hs hcs hcode ht0 EΔ Eb Ees' Erb HLb.
  pose proof HS as (wfΣ & hInj & translated).
  pose proof Hc as (Ed & Er & _). pose proof (vctx_len Hc) as Hle.
  pose proof (wfΓ := fst (All_local_env_app_inv wΔ)).
  assert (HΔ0 : assumptions Δ0) by (rewrite EΔ in HΔ; exact (assumptions_subst_context_inv _ _ _ HΔ)).
  assert (eΔ0 : #|Δ| = #|Δ0|) by (rewrite EΔ; apply subst_context_length).
  pose proof (l1 := ValueTypedSubst.csub_length hcs).
  assert (HE' : LazyFrontEnv.env_ok (vp_decls P)) by (rewrite Ed; exact (HE HS)).
  assert (ht0' : typing Σ (Γ ,,, (Ξ ,,, Δ0)) t0 A0) by (rewrite app_context_assoc; exact ht0).
  split; [|split].
  - (* clause 1: the fresh variables, at [Γ ,,, Δ] *)
    intros n B v' _ _ hb Hv.
    destruct (ValueTypedWeaken.vtys_lift wfΣ HE' #|vp_ctx P|
      (fun k m hk => ValueTypedWeaken.tb_at_shift_ok _ _ _ k m hk)
      (fun k m l hk => ValueTypedWeaken.L_at_shift_ok _ _ k m l hk) Γ Δ Hle wΔ hs) as [hs1 _].
    pose proof (hc1 := csub_lift wfΣ wΔ hcs).
    pose proof (ht1 := PCUICWeakeningTyp.weakening_typing (wfΣ := wfΣ) wΔ ht0').
    rewrite lift_context_app, Nat.add_0_r in ht1.
    pose proof (wf1 := typing_wf_local ht1). rewrite app_context_assoc in wf1.
    pose proof (self := PCUICConstructorObserver.observer_subslet_self (wfΣ := wfΣ)
      (assumptions_assumption_context _ HΔ) wΔ).
    assert (Es : lift_context #|Δ| 0 Δ = subst_context (map (lift0 #|Δ|) s') 0 (lift_context #|Δ| #|Ξ| Δ0)).
    { clear - EΔ l1. remember #|Δ| as k eqn:Ek. clear Ek. subst Δ.
      rewrite distr_lift_subst_context, (snd l1), Nat.add_0_r. reflexivity. }
    rewrite Es in self.
    destruct (subslet_csub wfΣ hInj hc1 (assumptions_lift_context _ _ _ HΔ0) wf1 (subslet_all2_refl self) self)
      as [hsl hc2].
    pose proof (hs2 := ValueTypedRowsIota.vtys_app_ass wfΣ hInj _ _ _ hs1
      (assumptions_context_assumptions _ (assumptions_lift_context _ _ _ HΔ0)) (vfresh_vty_all P Γ Δ Hc wΔ) hsl).
    pose proof (hcode1 := ValueTypedWeaken.code_lift (Ξ := Δ) HE' #|vp_ctx P|
      (fun k m hk => ValueTypedWeaken.tb_at_shift_ok _ _ _ k m hk)
      (fun k m l hk => ValueTypedWeaken.L_at_shift_ok _ _ k m l hk) Hle hcode).
    rewrite app_context_length in ht1.
    assert (hcode1' : ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) (Γ ,,, Δ)
      #|lift_context #|Δ| 0 Ξ ,,, lift_context #|Δ| #|Ξ| Δ0| (tnest_body t) (lift #|Δ| (#|Δ0| + #|Ξ|) t0))
      by (rewrite app_context_length, !lift_context_length; exact hcode1).
    assert (Hne : vfresh_args P #|Γ| Δ <> [])
      by (intros E; pose proof (f_equal (@length _) E) as E'; rewrite vfresh_args_length in E'; cbn in E'; lia).
    assert (Ha' : tnest_arity t = #|vfresh_args P #|Γ| Δ|) by (rewrite vfresh_args_length; exact Ha).
    destruct (CL_body HS n P (Γ ,,, Δ) _ t rho (vfresh_args P #|Γ| Δ) _ _ _ v' (vctx_ok_app P Γ Δ Hc HΔ) wΔ Hw
      (fresh_twfnb P Γ Δ Hc) Ha' Hne hs2 hcode1' ht1 Hv) as [o].
    constructor. refine (origin_conv P _ _ _ _ B v' o _ hb).
    pose proof (cc := ValueTypedSubst.csub_conv wfΣ hInj hc2 _ _ ht1).
    assert (E1 : subst0 (idsn #|Δ| ++ map (lift0 #|Δ|) s') (lift #|Δ| (#|Δ0| + #|Ξ|) t0) = b).
    { rewrite Eb, <- eΔ0, <- (snd l1). apply subst_ids_lift. }
    rewrite E1 in cc. exact cc.
  - (* clause 2: the actual arguments, at [Γ] *)
    intros n vs ts0 C v' Hvs hsl hC Hv.
    pose proof (lv := Forall2_length Hvs). pose proof (lt := subslet_length hsl). rewrite List.length_rev in lt.
    destruct (holds_wits P Γ vs ts0 Hvs) as [(rs & hvr & hrt)].
    rewrite EΔ in hsl.
    destruct (subslet_csub wfΣ hInj hcs HΔ0 (typing_wf_local ht0) (All2_rev _ _ _ _ _ hrt) hsl) as [hsr hc2].
    pose proof (hs2 := ValueTypedRowsIota.vtys_app_ass wfΣ hInj _ _ _ hs (assumptions_context_assumptions _ HΔ0)
      (All2_rev _ _ _ _ _ hvr) hsr).
    assert (hcode' : ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ #|Ξ ,,, Δ0| (tnest_body t) t0)
      by (rewrite app_context_length; exact hcode).
    assert (Hne : vs <> []) by (intros ->; cbn in lv; lia).
    assert (Ha' : tnest_arity t = #|vs|) by lia.
    destruct (CL_body HS n P Γ (Ξ ,,, Δ0) t rho vs _ t0 A0 v' Hc wfΓ Hw (holds_twfnbs P Γ vs ts0 Hvs) Ha' Hne hs2
      hcode' ht0' Hv) as [o].
    constructor. refine (origin_conv P Γ _ _ _ C v' o _ hC).
    pose proof (cc := ValueTypedSubst.csub_conv wfΣ hInj hc2 t0 A0 ht0').
    rewrite (subst_app_simpl' (List.rev ts0) s' 0 t0 #|Δ0|) in cc by (rewrite List.length_rev; lia).
    rewrite Eb. exact cc.
  - (* clause 3: the readback *)
    exists (ILDecode.dsubst es' 0 t). split; [rewrite LazyReadbackFacts.trbw_clos, Ees'; reflexivity|].
    split; [|exact HLb]. rewrite <- Ha, drop_lams_dsubst, Nat.add_0_r, Ha. exact Erb.
Qed.

(** The two apply clauses of [CL_gen] on their own (the plan's [CL_enter] and [CL_subst]). *)
Corollary CL_enter P Γ Δ Δ0 b t rho Ξ s s' t0 A0 es' :
  vctx_ok declarations P Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  twfnb P (Tclos t rho) -> tnest_arity t = #|Δ| -> #|Δ| <> 0 ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Ξ -> ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ (#|Δ0| + #|Ξ|) (tnest_body t) t0 ->
  typing Σ (Γ ,,, Ξ ,,, Δ0) t0 A0 ->
  Δ = subst_context s' 0 Δ0 -> b = subst s' #|Δ0| t0 ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' #|Δ| (tnest_body t) = ts P #|Γ| #|Δ| (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  forall n B v', typing Σ (Γ ,,, Δ) b B -> vapply n P (Tclos t rho) (vfresh_args P #|Γ| Δ) = Some v' ->
  ∥ vorigin (Σ := Σ) (declarations := declarations) P (Γ ,,, Δ) b B v' ∥.
Proof.
  intros Hc HΔ wΔ Hw Ha Hk hs hcs hcode ht0 EΔ Eb Ees' Erb HLb n B v' hb Hv.
  exact (proj1 (CL_gen P Γ Δ Δ0 b t rho Ξ s s' t0 A0 es' Hc HΔ wΔ Hw Ha Hk hs hcs hcode ht0 EΔ Eb Ees' Erb HLb) n B v' HΔ wΔ hb Hv).
Qed.

Corollary CL_subst P Γ Δ Δ0 b t rho Ξ s s' t0 A0 es' :
  vctx_ok declarations P Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  twfnb P (Tclos t rho) -> tnest_arity t = #|Δ| -> #|Δ| <> 0 ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Ξ -> ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ (#|Δ0| + #|Ξ|) (tnest_body t) t0 ->
  typing Σ (Γ ,,, Ξ ,,, Δ0) t0 A0 ->
  Δ = subst_context s' 0 Δ0 -> b = subst s' #|Δ0| t0 ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' #|Δ| (tnest_body t) = ts P #|Γ| #|Δ| (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  forall n vs ts0 C v', Forall2 (fun v t => holds P Γ v t) vs ts0 -> subslet Σ Γ (List.rev ts0) Δ ->
  typing Σ Γ (subst0 (List.rev ts0) b) C -> vapply n P (Tclos t rho) vs = Some v' ->
  ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ (subst0 (List.rev ts0) b) C v' ∥.
Proof.
  intros Hc HΔ wΔ Hw Ha Hk hs hcs hcode ht0 EΔ Eb Ees' Erb HLb.
  exact (proj1 (proj2 (CL_gen P Γ Δ Δ0 b t rho Ξ s s' t0 A0 es' Hc HΔ wΔ Hw Ha Hk hs hcs hcode ht0 EΔ Eb Ees' Erb HLb))).
Qed.

(** ** The shape wrappers over [CL_gen] *)

(** Fixpoint bodies ([k = #|mfix|]) and branches ([k = #|bcontext|]) with [k <> 0]: [vclos] puts
    the body under an [Iforce] marker (erased by [strip], the decoding and the readback, so the
    body's code is [bc]'s). *)
Theorem CL_vclos P Γ Δ Δ0 b bc rho Ξ s s' t0 A0 es' :
  vctx_ok declarations P Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) -> #|Δ| <> 0 ->
  Forall (twfnb P) rho -> IL.iclosed (#|Δ| + #|rho|) bc = true -> IL.ifix_ok bc = true ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Ξ -> ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ (#|Δ0| + #|Ξ|) bc t0 ->
  typing Σ (Γ ,,, Ξ ,,, Δ0) t0 A0 ->
  Δ = subst_context s' 0 Δ0 -> b = subst s' #|Δ0| t0 ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' #|Δ| bc = ts P #|Γ| #|Δ| (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  vholds_clos Σ declarations P Γ (vclos P #|Δ| bc rho) Δ b.
Proof.
  intros Hc HΔ wΔ Hk Hrho Hcl Hfx hs hcs hcode ht0 EΔ Eb Ees' Erb HLb.
  assert (Ev : vclos P #|Δ| bc rho = Tclos (lams #|Δ| (IL.Iforce bc)) rho) by (destruct #|Δ|; [congruence|reflexivity]).
  rewrite Ev.
  apply (CL_gen P Γ Δ Δ0 b _ rho Ξ s s' t0 A0 es' Hc HΔ wΔ); auto; rewrite ?tnest_body_lams.
  - constructor; [exact Hrho| |rewrite ifix_ok_lams; exact Hfx|destruct #|Δ|; [congruence|reflexivity]].
    rewrite iclosed_lams. exact Hcl.
  - rewrite tnest_arity_lams. cbn. lia.
  - exact hcode.
  - exact Erb.
Qed.

(** The case predicate ([#|pnames| = #|Δ| <> 0]): the first binder's domain is the case's code,
    scoped by the stuck case's [switch_closed]; the predicate's code is [pr]. *)
Theorem CL_case_pred P Γ Δ Δ0 b ci pars pr brs rho Ξ s s' t0 A0 es' :
  vctx_ok declarations P Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  #|IL.ci_pnames ci| = #|Δ| -> #|Δ| <> 0 -> tnest_arity pr = 0 ->
  Forall (twfnb P) rho -> ILDecode.switch_closed #|rho| ci pars pr brs = true ->
  IL.ifix_ok (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) = true ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Ξ -> ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ (#|Δ0| + #|Ξ|) pr t0 ->
  typing Σ (Γ ,,, Ξ ,,, Δ0) t0 A0 ->
  Δ = subst_context s' 0 Δ0 -> b = subst s' #|Δ0| t0 ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' #|Δ| pr = ts P #|Γ| #|Δ| (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  vholds_clos Σ declarations P Γ (case_pred P ci pars pr brs rho) Δ b.
Proof.
  intros Hc HΔ wΔ Ep Hk Ha0 Hrho Hsc Hfx hs hcs hcode ht0 EΔ Eb Ees' Erb HLb.
  unfold case_pred. rewrite Ep. destruct #|Δ| as [|k] eqn:Ek; [congruence|].
  assert (Ebd : tnest_body (IL.Ilam vanon (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) (lams k pr)) = pr)
    by (cbn [tnest_body]; rewrite tnest_body_lams; exact (tnest_body_0 _ Ha0)).
  pose proof Hsc as Hsc'. unfold ILDecode.switch_closed in Hsc'. cbn [IL.iclosed] in Hsc'.
  apply andb_prop in Hsc' as [Hsc' _]. apply andb_prop in Hsc' as [Hsc' _]. apply andb_prop in Hsc' as [_ Hpr].
  rewrite Ep in Hpr.
  pose proof Hfx as Hfx'. cbn [IL.ifix_ok] in Hfx'.
  apply andb_prop in Hfx' as [Hfx' _]. apply andb_prop in Hfx' as [Hfx' _]. apply andb_prop in Hfx' as [_ Hfpr].
  apply (CL_gen P Γ Δ Δ0 b _ rho Ξ s s' t0 A0 es' Hc HΔ wΔ); rewrite ?Ek, ?Ebd; auto.
  - constructor; [exact Hrho| | |reflexivity].
    + change (IL.iclosed #|rho| (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) && IL.iclosed (S #|rho|) (lams k pr) = true).
      unfold ILDecode.switch_closed in Hsc. rewrite Hsc, iclosed_lams. cbn [andb].
      rewrite <- Hpr. f_equal. lia.
    + change (IL.ifix_ok (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) && IL.ifix_ok (lams k pr) = true).
      rewrite Hfx, ifix_ok_lams. exact Hfpr.
  - cbn [tnest_arity]. rewrite tnest_arity_lams, Ha0. lia.
Qed.

(** The Π codomain ([#|Δ| = 1]): the machine's closure [Tclos (Ilam na A B) rho] of [eval]'s
    [Iprod] (a codomain is a type, not a λ); the codomain's code is [B]. *)
Theorem CL_prod_cod P Γ Δ Δ0 b na A B rho Ξ s s' t0 A0 es' :
  vctx_ok declarations P Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) -> #|Δ| = 1 -> tnest_arity B = 0 ->
  twfnb P (Tclos (IL.Ilam na A B) rho) ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Ξ -> ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ (#|Δ0| + #|Ξ|) B t0 ->
  typing Σ (Γ ,,, Ξ ,,, Δ0) t0 A0 ->
  Δ = subst_context s' 0 Δ0 -> b = subst s' #|Δ0| t0 ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' 1 B = ts P #|Γ| 1 (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 1 (trans b)) ->
  vholds_clos Σ declarations P Γ (Tclos (IL.Ilam na A B) rho) Δ b.
Proof.
  intros Hc HΔ wΔ E1 Ha0 Hw hs hcs hcode ht0 EΔ Eb Ees' Erb HLb.
  assert (Ebd : tnest_body (IL.Ilam na A B) = B) by (cbn [tnest_body]; exact (tnest_body_0 _ Ha0)).
  apply (CL_gen P Γ Δ Δ0 b _ rho Ξ s s' t0 A0 es' Hc HΔ wΔ Hw); rewrite ?E1, ?Ebd; auto.
  cbn [tnest_arity]. rewrite Ha0. reflexivity.
Qed.


(** **CL_lam** (W3b-3, the plan's [CL_short] at one binder): a λ-closure held at its readback
    [tLambda na sA sB A B b] is the [holds_clos] of its first binder, whatever the nest's arity
    (a curried λ included, where [CL_gen]'s exact-arity premise fails).  Both apply clauses are
    [apply_holds] on the one-argument spine [tApp na sA sB A B (tLambda …) a] and its β-step
    ([rn_beta]); clause 1 at [Γ ,, vass na sA A] by [holds_lift] and the fresh accumulator
    ([vfresh_vty_all], [holds_of_vty_rb]).  Clause 3 (the readback) is the caller's. *)
Theorem CL_lam P Γ c na sA sB A B b :
  vctx_ok declarations P Γ -> holds P Γ c (tLambda na sA sB A B b) ->
  (exists U, LazyReadback.trbw c = Some U /\
     LazyReadback.drop_lams 1 U = ts P #|Γ| 1 (trans b) /\
     Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 1 (trans b))) ->
  vholds_clos Σ declarations P Γ c [vass na sA A] b.
Proof.
  intros Hc Hf Hrb. pose proof HS as (wfΣ & hInj & translated).
  (* one argument [a] held by [v] at [Γ'] where [c] holds at [λ] *)
  assert (K : forall n Γ' A2 B2 b2 v a C v', vctx_ok declarations P Γ' ->
    holds P Γ' c (tLambda na sA sB A2 B2 b2) -> holds P Γ' v a -> typing Σ Γ' a A2 ->
    typing Σ Γ' (subst0 [a] b2) C -> vapply n P c [v] = Some v' ->
    ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ' (subst0 [a] b2) C v' ∥).
  { clear Hrb. intros n Γ' A2 B2 b2 v a C v' Hc' Hf' Hv ha hC Hap.
    pose proof Hf' as (_ & Hw & Hwit & _).
    destruct (vwit_typed wfΣ hInj Hw Hwit) as [(r & T & _ & hT & _)].
    destruct (inversion_tLambda (wfΣ := wfΣ) hT) as (hA & hB & hb).
    set (aa := mk_app_annot na sA sB A2 B2 a).
    assert (hl : typing Σ Γ' (tLambda na sA sB A2 B2 b2) (tProd na sA sB A2 B2)) by (apply type_Lambda; assumption).
    assert (happ : typing Σ Γ' (mkApps (tLambda na sA sB A2 B2 b2) [aa]) (B2 {0 := a}))
      by (cbn; unfold mkApp, aa; cbn; apply type_App with (sB := sB); assumption).
    destruct (apply_holds HS n P Γ' _ [aa] _ c [v] v' happ Hf' (Forall2_cons _ _ Hv (Forall2_nil _)) Hap) as [o].
    assert (r1 : Red1aNb.red1a_nb Σ Γ' (mkApps (tLambda na sA sB A2 B2 b2) [aa]) (subst0 [a] b2))
      by (cbn; unfold mkApp, aa; cbn; apply Red1aNb.rn_beta).
    destruct (Red1aNb.reds_nb_cumul (Σ := Σ) wfΣ hInj happ (Red1aNb.reds_nb_one Σ r1)) as [cv _].
    constructor. exact (origin_conv P Γ' _ _ _ C v' o cv hC). }
  split; [|split].
  - intros n B' v' HΔ wΔ hb' Hap.
    pose proof (Hc1 := vctx_ok_app P Γ [vass na sA A] Hc HΔ).
    pose proof (Hf1 := holds_lift HS P Γ [vass na sA A] c _ Hf HΔ wΔ).
    pose proof (vfresh_vty_rb_all P Γ [vass na sA A] Hc wΔ) as hfr.
    revert Hap hfr. unfold vfresh_args. cbn [length seq map List.rev app]. rewrite Nat.add_0_r.
    intros Hap hfr. inversion hfr as [|v0 a0 vs0 as0 [A1 [h1 Eh1]] _ E1 E2]; subst.
    pose proof (Forall_inv (fresh_twfnb P Γ [vass na sA A] Hc)) as Hw1. cbn in Hw1. rewrite Nat.add_0_r in Hw1.
    destruct (holds_of_vty_rb HS P (Γ ,,, [vass na sA A]) _ _ _ Hc1 wΔ Hw1 h1) as [Hv1 _].
    rewrite Eh1 in Hv1.
    assert (ha : typing Σ (Γ ,,, [vass na sA A]) (tRel 0) (lift0 1 A))
      by exact (type_Rel Σ _ 0 (vass na sA A) wΔ eq_refl).
    assert (E : b = subst0 [tRel 0] (lift 1 1 b)) by exact (eq_sym (subst_idsn_lift 1 b)).
    rewrite E in hb' |- *. cbn in Hf1.
    exact (K n _ _ _ _ _ _ B' v' Hc1 Hf1 Hv1 ha hb' Hap).
  - intros n vs ts0 C v' Hvs hsl hC Hap.
    pose proof (subslet_length hsl) as hl. rewrite List.length_rev in hl.
    destruct ts0 as [|a [|? ?]]; cbn in hl; try lia.
    inversion Hvs as [|v a' vs' ts' Hv Hnil E1 E2]; subst. inversion Hnil; subst.
    cbn [List.rev app] in hsl, hC |- *.
    inversion hsl as [|? ? ? ? ? ? hs0 ha|]; subst.
    rewrite subst_empty in ha.
    exact (K n Γ A B b v a C v' Hc Hf Hv ha hC Hap).
  - exact Hrb.
Qed.

(** W3b-3 (mirrors ValueClosHolds, W3c-4): arguments typed against an assumption context are typed against a convertible one. *)
Lemma subslet_cc {Γ Δ Δ' ts} : wf_local Σ (Γ ,,, Δ') -> conv_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ) ->
  assumptions Δ' -> assumptions Δ -> subslet Σ Γ ts Δ' -> subslet Σ Γ ts Δ.
Proof.
  pose proof HS as (wfΣ & _ & _).
  intros wf hc hΔ' hΔ hs. induction hs as [|Δ1' s1 na sT t T' hs1 IH ht|Δ1' s1 na sT t T' hs1 IH ht] in Δ, wf, hc, hΔ', hΔ |- *.
  - pose proof (Red1aCtx.conv_ctx_length hc) as E. rewrite !app_context_length in E. cbn in E.
    destruct Δ; [constructor|cbn in E; lia].
  - destruct Δ as [|d Δ1].
    { pose proof (Red1aCtx.conv_ctx_length hc) as E. rewrite !app_context_length in E. cbn in E; lia. }
    pose proof (ed := Forall_inv hΔ). pose proof (hΔ1 := Forall_inv_tail hΔ).
    destruct d as [na2 [bd|] T sT2]; [discriminate ed|].
    inversion hc as [|? ? ? ? hc1 hd]; subst.
    destruct (cumul_decls_type hd) as (s0 & cv & hT). cbn [decl_type] in cv, hT.
    pose proof (wf1 := fst (All_local_env_tip wf)).
    pose proof (cv1 := PCUICSubstitution.substitution_cumulSpec0_0 (wfΣ := wfΣ) hs1 wf1 cv). cbn [subst] in cv1.
    pose proof (hT1 := PCUICSubstitution.substitution (wfΣ := wfΣ) (Δ := []) hs1 hT). cbn [subst_context fold_context_k List.rev map app_context app] in hT1.
    constructor; [exact (IH Δ1 wf1 hc1 (Forall_inv_tail hΔ') hΔ1)|].
    exact (type_Cumul Σ Γ t _ _ s0 ht hT1 cv1).
  - exfalso. inversion hΔ' as [|? ? e _]; discriminate e.
Qed.

(** W3b-3 (mirrors ValueClosHolds, W3c-4): [vholds_clos] moves along a conversion of the binder context (the Π codomain is held
    at the domain's readback, which is only convertible to the domain instance [CL_gen] gives). *)
Lemma vholds_clos_cc P Γ c Δ Δ' b : vctx_ok declarations P Γ ->
  assumptions Δ -> assumptions Δ' -> wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, Δ') ->
  conv_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ) ->
  vholds_clos Σ declarations P Γ c Δ b -> vholds_clos Σ declarations P Γ c Δ' b.
Proof.
  pose proof HS as (wfΣ & _ & _).
  intros Hc hΔ hΔ' wΔ wΔ' hc (H1 & H2 & H3).
  assert (El : #|Δ'| = #|Δ|).
  { pose proof (Red1aCtx.conv_ctx_length hc) as E. rewrite !app_context_length in E. lia. }
  assert (Ef : vfresh_args P #|Γ| Δ' = vfresh_args P #|Γ| Δ) by (unfold vfresh_args; rewrite El; reflexivity).
  pose proof (hc' := conv_ctx_sym (wfΣ := wfΣ) wΔ' wΔ hc).
  split; [|split].
  - intros n B v' _ _ hb hap. rewrite Ef in hap.
    destruct (H1 n B v' hΔ wΔ (context_conversion_typing (wfΣ := wfΣ) hc' wΔ hb) hap) as [(u & Hu & cv)].
    constructor. exists u. split.
    + exact (VGInstance.holds_conv_ctx HS P _ _ v' u Hu (vctx_ok_app P Γ Δ' Hc hΔ') wΔ' hc).
    + exact (context_conversion_cumulSpec0 (wfΣ := wfΣ) hc wΔ' cv).
  - intros n vs ts C v' hh hsl ht hap.
    exact (H2 n vs ts C v' hh (subslet_cc wΔ' hc hΔ' hΔ hsl) ht hap).
  - rewrite El. exact H3.
Qed.

End Gen.
