(* Distributed under the terms of the MIT license. *)
(** * ValueClosHolds.v — the closure lemma [CL] (WP-V2.md §12, item 1 (g))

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
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono ILStepCalc.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReadbackTrans LazyReflect
  LazyFrontOk LazyFrontFacts LazyEngineProofs LazyAstLemmas LazyEngineFrag LazyEngineTyped LazyReadbackWhnf ValueDepth
  OriginSyntactic OriginReady.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep ValueInstance ValueOps ValueView ValueSteps ValueInject
  Red1aSpine Red1aSubst.
From MetaRocq.Lazy Require ValueWhnf ValueFrozen Red1aCtx.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ILLazyMachine.

(** ** 1. The machine on a λ-nest of exactly [#|args|] binders *)

Section Machine.
Variables (F : ILRed.flags) (mr : ILMachine.mreadings).

Lemma bind_nest_eval : forall n G fn t env rest all skip,
  tnest_arity t = #|rest| -> bind_nest F mr n G fn t env rest all skip <> Tbot ->
  exists m, bind_nest F mr n G fn t env rest all skip = eval F mr m G (tnest_body t) (List.rev rest ++ env) [].
Proof.
  induction n as [|n IH]; intros G fn t env rest all skip Ha Hne; [cbn in Hne; congruence|].
  destruct t as [| | |na A b| | | | | | | |]; cbn in Ha |- *; try (destruct rest; [|discriminate]; exists n; reflexivity).
  destruct rest as [|x rest]; [discriminate|]. injection Ha as Ha.
  cbn in Hne. destruct (IH G fn b (x :: env) rest all skip Ha Hne) as [m Hm].
  exists m. rewrite Hm. cbn [List.rev]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma apply_nest : forall n G t rho args,
  ILRed.f_beta F = true -> tnest_arity t = #|args| -> args <> [] ->
  apply F mr n G (Tclos t rho) args <> Tbot ->
  exists m, apply F mr n G (Tclos t rho) args = eval F mr m G (tnest_body t) (List.rev args ++ rho) [].
Proof.
  intros n G t rho args Hb Ha Hne Hnb.
  destruct args as [|x args]; [congruence|].
  destruct n as [|n]; [cbn in Hnb; congruence|].
  destruct n as [|n]; [cbn in Hnb; congruence|].
  destruct t as [| | |na A b| | | | | | | |]; cbn in Ha; try discriminate.
  assert (E : apply F mr (S (S n)) G (Tclos (IL.Ilam na A b) rho) (x :: args) =
    if ILRed.f_beta F then bind_nest F mr n G (Tclos (IL.Ilam na A b) rho) (IL.Ilam na A b) rho (x :: args) (x :: args) false
    else Taccu (TAclos (Tclos (IL.Ilam na A b) rho)) (x :: args)) by reflexivity.
  rewrite E, Hb in Hnb |- *.
  exact (bind_nest_eval n G _ (IL.Ilam na A b) rho (x :: args) (x :: args) false Ha Hnb).
Qed.

(** Too few arguments for the whole nest: a pap of the closure (the
    case of a λ body under [vclos]'s [k] binders, see the report: its
    decoding is the β-redex [mkIApps (lams k _) _] with the dummy domains). *)
Lemma bind_nest_short : forall n G fn t env rest all skip, #|rest| < tnest_arity t ->
  bind_nest F mr n G fn t env rest all skip = Tbot \/ bind_nest F mr n G fn t env rest all skip = Tpap fn all skip.
Proof.
  induction n as [|n IH]; intros G fn t env rest all skip Ha; [left; reflexivity|].
  destruct t as [| | |na A b| | | | | | | |]; cbn in Ha |- *; try lia.
  destruct rest as [|x rest]; [right; reflexivity|]. cbn in Ha. apply IH. lia.
Qed.

Lemma apply_short : forall n G t rho args, ILRed.f_beta F = true -> args <> [] -> #|args| < tnest_arity t ->
  apply F mr n G (Tclos t rho) args = Tbot \/ apply F mr n G (Tclos t rho) args = Tpap (Tclos t rho) args false.
Proof.
  intros n G t rho args Hb Hne Ha. destruct args as [|x args]; [congruence|].
  destruct n as [|n]; [left; reflexivity|]. destruct n as [|n]; [left; reflexivity|].
  destruct t as [| | |na A b| | | | | | | |]; cbn in Ha; try lia.
  assert (E : apply F mr (S (S n)) G (Tclos (IL.Ilam na A b) rho) (x :: args) =
    if ILRed.f_beta F then bind_nest F mr n G (Tclos (IL.Ilam na A b) rho) (IL.Ilam na A b) rho (x :: args) (x :: args) false
    else Taccu (TAclos (Tclos (IL.Ilam na A b) rho)) (x :: args)) by reflexivity.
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
Variables (decls : Ast.Env.global_declarations) (HE : LazyFrontEnv.env_ok decls) (T : LazyFront.tables) (ng D lvl : nat).
Local Abbreviation ts tb := (LazyFront.trans_at decls tb lvl LazyFront.strict_policy).

(** The decodings of [k] fresh arguments, last first (the environment
    [rev args ++ rho] of the body). *)
Definition fcodes (k : nat) : list IL.il := List.rev (map (fun i => IL.Iatom (ng + (D + i))) (seq 0 k)).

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
    destruct (Nat.ltb_spec j 0); [lia|]. rewrite Nat.sub_0_r, ValueDepth.tb_at_binder by lia. f_equal. lia.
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
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation ts P d k t := (LazyFront.trans_at declarations (vtbd P d) lvl LazyFront.strict_policy k t).
Local Abbreviation cnn P Γ x := (canon (decls := declarations) (vtbd P #|Γ|) (trans x)).
Local Abbreviation twf P := (ILLazyInv.twf (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
Local Abbreviation holds := (vholds Σ declarations).

Lemma HE : LazyFrontEnv.env_ok declarations.
Proof. destruct HS as (wfΣ & _ & translated). exact (f_HE wfΣ translated [] localenv_nil). Qed.

Lemma vctx_ok_app P Γ Δ : vctx_ok declarations P Γ -> assumptions Δ -> vctx_ok declarations P (Γ ,,, Δ).
Proof.
  intros (Ed & Er & Γ0 & Δ0 & -> & Ec & HΔ0) HΔ. split; [exact Ed|]. split; [exact Er|].
  exists Γ0, (Δ0 ,,, Δ). split; [unfold app_context; apply app_assoc|]. split; [exact Ec|].
  unfold app_context; apply List.Forall_app; split; assumption.
Qed.

Local Abbreviation fc P Γ k := (fcodes (LazyFront.lp_ng (vp_P P)) (#|Γ| - #|vp_ctx P|) k).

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
  constructor; [|constructor]. constructor. rewrite (f_F P Er). cbn.
  rewrite (f_body P Er) by lia. reflexivity.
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
Lemma apply_clos_sound n P t rho args v' as_ es :
  LazyEngine.reduce_front (vp_fuel P) (vp_decls P) (vp_ctx P) (vp_goal P) = Some (vp_P P) ->
  twf P (Tclos t rho) -> Forall (twf P) args -> tnest_arity t = #|args| -> args <> [] ->
  ILLazyDecode.tdecs (List.rev args) as_ -> ILLazyDecode.tdecs rho es ->
  vapply n P (Tclos t rho) args = Some v' ->
  twf P v' /\ exists u, ILLazyDecode.tdec v' u /\
    ILRed.ired (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))
      (ILDecode.dsubst (as_ ++ es) 0 (tnest_body t)) u.
Proof.
  intros Er Hw Hargs Ha Hne Has Hes Hv. unfold vapply in Hv.
  destruct (is_bot (apply _ _ n _ (Tclos t rho) args)) eqn:Eb; [discriminate|]. injection Hv as <-.
  pose proof (ILLazySound.is_bot_false _ Eb) as Hnb.
  assert (Hbeta : ILRed.f_beta (LazyFront.lp_F (vp_P P)) = true) by (rewrite (f_F P Er); reflexivity).
  destruct (apply_nest _ _ n _ t rho args Hbeta Ha Hne Hnb) as [m Em]. rewrite Em in Hnb |- *.
  assert (Hrho : Forall (twf P) rho /\ IL.iclosed #|rho| t = true /\ IL.ifix_ok t = true)
    by (inversion Hw; subst; auto).
  destruct Hrho as (Hrho & Hcl & Hfx).
  destruct (nest_body_closed t _ Hcl Hfx) as [Hcl' Hfx'].
  assert (Hcl'' : IL.iclosed #|List.rev args ++ rho| (tnest_body t) = true)
    by (rewrite length_app, List.length_rev, <- Ha; exact Hcl').
  destruct (ILLazySound.eval_sound _ _ _ m _ (tnest_body t) (List.rev args ++ rho) []
    (LazyEngineProofs.link_ok (vp_P P) (LazyFrontFacts.fo_gcode_ok _ _ _ _ (f_FF P Er)) n)
    (proj2 (List.Forall_app _ _ _) (conj (Forall_rev Hargs) Hrho)) (Forall_nil _) Hcl'' Hfx' Hnb) as [Hw' Hd].
  split; [exact Hw'|].
  destruct (Hd (as_ ++ es) [] (ILLazyDecode.tdecs_app _ _ _ _ Has Hes) ILLazyDecode.tds_nil) as (u & Hu & HR).
  exists u. split; [exact Hu|]. rewrite (f_mr P Er) in HR. exact HR.
Qed.

(** The parent's witness side of a closure child: a let-free [Δ], a
    context [Ξr] of the witness convertible to [Γ ,,, Δ] (typically [Γr ,,,
    Δr]), the body's witness [b_r] typed there and reducing to the held
    body [b]; its leaves loaded at depth [#|Δ|]; the closure's code a
    λ-nest of [#|Δ|] binders over a body whose decoding under [rho]'s is
    [b_r]'s code at depth [#|Δ|]. *)

Lemma conv_body Γ Δ Ξr b_r B_r b u B :
  wf_local Σ (Γ ,,, Δ) -> conv_ctx Σ (Γ ,,, Δ) Ξr -> typing Σ Ξr b_r B_r -> reds_a Σ Ξr b_r b ->
  typing Σ (Γ ,,, Δ) b B -> forall A, cumulSpec0 typing Σ (Γ ,,, Δ) Conv b_r u A ->
  cumulSpec0 typing Σ (Γ ,,, Δ) Conv b u B.
Proof.
  intros wΔ hconv hr rs hb A c. pose proof HS as (wfΣ & hInj & _).
  destruct (reds_cumul wfΣ hInj hr rs) as [c1 _].
  pose proof (context_conversion_cumulSpec0 (wfΣ := wfΣ) hconv wΔ c1) as c1'.
  pose proof (context_conversion_typing (wfΣ := wfΣ) hconv wΔ hr) as hr'.
  pose proof (cv_of wfΣ c1') as cv1. pose proof (cv_of wfΣ c) as cv2.
  pose proof (cumul_Sym typing Σ _ Conv _ _ _ (cv1 B_r hr')) as s1.
  pose proof (cv_of wfΣ s1 B hb) as s1'.
  pose proof (snd (cumul_typing wfΣ _ Conv _ _ _ s1')) as hrB.
  exact (cumul_Trans typing Σ _ Conv _ _ _ _ (wf_local_closed_context wΔ) s1' (cv2 B hrB)).
Qed.

Theorem CL_enter P Γ Δ t rho es Ξr b_r B_r b :
  vctx_ok declarations P Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  conv_ctx Σ (Γ ,,, Δ) Ξr -> typing Σ Ξr b_r B_r -> reds_a Σ Ξr b_r b ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b_r)) ->
  twf P (Tclos t rho) -> tnest_arity t = #|Δ| -> #|Δ| <> 0 ->
  ILLazyDecode.tdecs rho es -> ILDecode.dsubst es #|Δ| (tnest_body t) = ts P #|Γ| #|Δ| (trans b_r) ->
  forall n B v', typing Σ (Γ ,,, Δ) b B ->
  vapply n P (Tclos t rho) (vfresh_args P #|Γ| Δ) = Some v' ->
  ∥ vorigin (Σ := Σ) (declarations := declarations) P (Γ ,,, Δ) b B v' ∥.
Proof.
  intros Hc HΔ wΔ hconv hr rs HL Hw Ha Hk Hes Ecode n B v' hb Hv.
  pose proof HS as (wfΣ & hInj & translated). pose proof Hc as (Ed & Er & _).
  assert (Hne : vfresh_args P #|Γ| Δ <> []).
  { intros E. apply Hk. rewrite <- (vfresh_args_length P #|Γ| Δ), E. reflexivity. }
  destruct (apply_clos_sound n P t rho _ v' _ es Er Hw (fresh_twf P Γ Δ Hc)
    ltac:(rewrite vfresh_args_length; exact Ha) Hne (fresh_tdecs P Γ Δ Hc) Hes Hv) as [Hw' (U & HU & HR)].
  rewrite (fresh_code P Γ Δ es _ b_r Hc (ILLazyDecode.tdecs_closed _ _ Hes) Ecode) in HR.
  pose proof (context_conversion_typing (wfΣ := wfΣ) hconv wΔ hr) as hr'.
  destruct (holds_of_ired HS (vctx_ok_app P Γ Δ Hc HΔ) hr' (fresh_leaves P Γ Δ b_r Hc HL) Hw' HU HR)
    as [(u & Hu & _ & c)].
  constructor. exists u. split; [exact Hu|]. exact (conv_body Γ Δ Ξr b_r B_r b u B wΔ hconv hr rs hb _ c).
Qed.

(** The witnesses of held arguments (read at [Γ], [rep_c_conv]). *)
Lemma collect_ws P Γ : forall vs ts0, Forall2 (fun v t => holds P Γ v t) vs ts0 ->
  Forall (twf P) vs /\
  ∥ ∑ ws, (Forall2 (fun v w => ILLazyDecode.tdec v (cnn P Γ w) /\
                    Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans w)) /\
                    IL.iclosed 0 (cnn P Γ w) = true) vs ws) ×
     All2 (fun w t => ∑ B, typing Σ Γ w B × cumulSpec0 typing Σ Γ Conv w t B) ws ts0 ∥.
Proof.
  induction 1 as [|v t0 vs ts0 Hv _ IH].
  - split; [constructor|]. constructor. exists []. split; constructor.
  - destruct (holds_unpack HS Hv) as (Hc & Hw & [(r & B & [Hd HL] & hr & cr)] & _).
    destruct IH as [Hws [(ws & Hf & Ha)]].
    split; [constructor; assumption|]. constructor. exists (r :: ws). split.
    + constructor; [|exact Hf]. split; [exact Hd|]. split; [exact HL|].
      exact (proj1 (ValueWhnf.canon_scoped HS P Γ r B Hc hr HL)).
    + constructor; [|exact Ha]. exists B. split; assumption.
Qed.

Theorem CL_subst P Γ Δ t rho es Ξr b_r B_r b :
  vctx_ok declarations P Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  conv_ctx Σ (Γ ,,, Δ) Ξr -> typing Σ Ξr b_r B_r -> reds_a Σ Ξr b_r b ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b_r)) ->
  twf P (Tclos t rho) -> tnest_arity t = #|Δ| -> #|Δ| <> 0 ->
  ILLazyDecode.tdecs rho es -> ILDecode.dsubst es #|Δ| (tnest_body t) = ts P #|Γ| #|Δ| (trans b_r) ->
  forall n vs ts0 C v', Forall2 (fun v t => holds P Γ v t) vs ts0 ->
  subslet Σ Γ (List.rev ts0) Δ -> typing Σ Γ (subst0 (List.rev ts0) b) C ->
  vapply n P (Tclos t rho) vs = Some v' ->
  ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ (subst0 (List.rev ts0) b) C v' ∥.
Proof.
  intros Hc HΔ wΔ hconv hr rs HL Hw Ha Hk Hes Ecode n vs ts0 C v' Hvs hs hC Hv.
  pose proof HS as (wfΣ & hInj & translated). pose proof Hc as (Ed & Er & _).
  destruct (collect_ws P Γ vs ts0 Hvs) as [Hws [(ws & Hf & Hwt)]].
  pose proof (Forall2_length Hvs) as Elv. pose proof (Forall2_length Hf) as Elw.
  pose proof (subslet_length hs) as Elt. rewrite List.length_rev in Elt.
  set (rs' := List.rev ws). set (ts' := List.rev ts0).
  assert (Elr : #|rs'| = #|ts'|) by (unfold rs', ts'; rewrite !List.length_rev; lia).
  assert (Hat : held_at (Σ := Σ) Γ rs' ts' Δ).
  { intros i r' t' decl E1 E2 E3.
    assert (Eb : decl_body decl = None) by exact (proj1 (Forall_forall _ _) HΔ decl (nth_error_In _ _ E3)).
    destruct (decl_body decl); [discriminate|].
    exact (All2_nth_error i r' t' (All2_rev _ _ _ _ _ Hwt) E1 E2). }
  pose proof (context_conversion_typing (wfΣ := wfΣ) hconv wΔ hr) as hr'.
  destruct (held_at_typing wfΣ Elr Hat hs hr') as (_ & _ & hS & cS).
  (* the code *)
  assert (Hcls : forallb (fun w => IL.iclosed 0 (cnn P Γ w)) rs' = true).
  { unfold rs'. rewrite forallb_rev. clear -Hf. induction Hf as [|v w vs ws (_ & _ & H) _ IH]; [reflexivity|].
    cbn [forallb]. rewrite H. exact IH. }
  assert (Hdecs : ILLazyDecode.tdecs (List.rev vs) (map (fun w => cnn P Γ w) rs')).
  { unfold rs'. rewrite map_rev. apply ILLazyDecode.tdecs_rev. clear -Hf.
    induction Hf as [|v w vs ws (H & _) _ IH]; constructor; assumption. }
  assert (Ecan : ILDecode.dsubst (map (fun w => cnn P Γ w) rs' ++ es) 0 (tnest_body t) = cnn P Γ (subst0 rs' b_r)).
  { rewrite <- (icode_subst P Γ rs' b_r Ed Hcls). unfold icode. rewrite Ed.
    replace #|rs'| with #|Δ| by (unfold rs'; rewrite List.length_rev; lia).
    unfold ILDecode.dsubst at 2. rewrite LazyReflect.strip_tr, <- Ecode.
    unfold ILDecode.dsubst. symmetry.
    replace #|Δ| with (#|map (fun r => cnn P Γ r) rs'| + 0)%nat by (rewrite length_map; unfold rs'; rewrite List.length_rev; lia).
    rewrite IL.isubst_compose by exact (ILLazyDecode.tdecs_closed _ _ Hes). reflexivity. }
  assert (HLS : Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans (subst0 rs' b_r)))).
  { rewrite OriginSyntactic.tred_trans_subst.
    apply (LazyReflect.lv_subst lvl declarations _ (trans b_r) (map trans rs') 0 0).
    - apply Forall_map. unfold rs'. apply Forall_rev. clear -Hf.
      induction Hf as [|v w vs ws (_ & H & _) _ IH]; constructor; assumption.
    - rewrite length_map, Nat.add_0_r. cbn [Nat.add].
      replace #|rs'| with #|Δ| by (unfold rs'; rewrite List.length_rev; lia). exact HL. }
  destruct (apply_clos_sound n P t rho vs v' _ es Er Hw Hws ltac:(lia)
    ltac:(intros E; subst vs; cbn in Elv; lia) Hdecs Hes Hv) as [Hw' (U & HU & HR)].
  rewrite Ecan in HR.
  destruct (holds_of_ired HS Hc hS HLS Hw' HU HR) as [(u & Hu & _ & c)].
  constructor. exists u. split; [exact Hu|].
  (* [subst0 ts b ≡ subst0 ts b_r ≡ subst0 rs b_r ≡ u] *)
  destruct (reds_cumul wfΣ hInj hr rs) as [c1 _].
  pose proof (context_conversion_cumulSpec0 (wfΣ := wfΣ) hconv wΔ c1) as c1'.
  pose proof (substitution_cumulSpec0_0 (wfΣ := wfΣ) hs wΔ c1') as c2.
  pose proof (cumul_Sym typing Σ _ Conv _ _ _ c2) as c3.
  pose proof (wf_local_closed_context (typing_wf_local hC)) as cl.
  pose proof (cumul_Trans typing Σ _ Conv _ _ _ _ cl c3 (cumul_Trans typing Σ _ Conv _ _ _ _ cl cS c)) as c4.
  exact (cv_of wfΣ c4 C hC).
Qed.

(** **CL** (λ-nest form): the three clauses of [vholds_clos]. *)
Theorem CL P Γ Δ t rho es es' Ξr b_r B_r b :
  vctx_ok declarations P Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  conv_ctx Σ (Γ ,,, Δ) Ξr -> typing Σ Ξr b_r B_r -> reds_a Σ Ξr b_r b ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b_r)) ->
  twf P (Tclos t rho) -> tnest_arity t = #|Δ| -> #|Δ| <> 0 ->
  ILLazyDecode.tdecs rho es -> ILDecode.dsubst es #|Δ| (tnest_body t) = ts P #|Γ| #|Δ| (trans b_r) ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' #|Δ| (tnest_body t) = ts P #|Γ| #|Δ| (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  vholds_clos Σ declarations P Γ (Tclos t rho) Δ b.
Proof.
  intros Hc HΔ wΔ hconv hr rs HL Hw Ha Hk Hes Ecode Ees' Erb HLb. split; [|split].
  - intros n B v' _ _ hb Hv. exact (CL_enter P Γ Δ t rho es Ξr b_r B_r b Hc HΔ wΔ hconv hr rs HL Hw Ha Hk Hes Ecode n B v' hb Hv).
  - exact (CL_subst P Γ Δ t rho es Ξr b_r B_r b Hc HΔ wΔ hconv hr rs HL Hw Ha Hk Hes Ecode).
  - exists (ILDecode.dsubst es' 0 t). split; [rewrite LazyReadbackFacts.trbw_clos, Ees'; reflexivity|].
    split; [|exact HLb]. rewrite <- Ha, drop_lams_dsubst, Nat.add_0_r, Ha. exact Erb.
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
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation ts P d k t := (LazyFront.trans_at declarations (vtbd P d) lvl LazyFront.strict_policy k t).
Local Abbreviation twf P := (ILLazyInv.twf (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).

(** The parent's witness side, shared by the shapes. *)
Definition clos_wit (P : vprog) (Γ Δ : context) (Ξr : context) (b_r b : term) : Type :=
  vctx_ok declarations P Γ × assumptions Δ × wf_local Σ (Γ ,,, Δ) × conv_ctx Σ (Γ ,,, Δ) Ξr ×
  (∑ B_r, typing Σ Ξr b_r B_r) × reds_a Σ Ξr b_r b ×
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b_r)).

(** Fixpoint bodies ([k = #|mfix|]) and branches ([k = #|bcontext|]) with
    [k <> 0]: the body's code must not be a λ ([tnest_arity bc = 0]; see
    the report: a λ body is a pap after [k] arguments, whose decoding is
    a β-redex with the nest's dummy domains, no typed witness). *)
Theorem CL_vclos P Γ Δ Ξr b_r b bc rho es es' :
  clos_wit P Γ Δ Ξr b_r b -> #|Δ| <> 0 -> tnest_arity bc = 0 ->
  Forall (twf P) rho -> IL.iclosed (#|Δ| + #|rho|) bc = true -> IL.ifix_ok bc = true ->
  ILLazyDecode.tdecs rho es -> ILDecode.dsubst es #|Δ| bc = ts P #|Γ| #|Δ| (trans b_r) ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' #|Δ| bc = ts P #|Γ| #|Δ| (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  vholds_clos Σ declarations P Γ (vclos P #|Δ| bc rho) Δ b.
Proof.
  intros (Hc & HΔ & wΔ & hconv & (B_r & hr) & rs & HL) Hk Ha0 Hrho Hcl Hfx Hes Ec Ees' Erb HLb.
  destruct #|Δ| as [|k] eqn:Ek; [congruence|]. cbn [vclos].
  assert (Eb : tnest_body (lams (S k) bc) = bc) by (rewrite tnest_body_lams; exact (tnest_body_0 _ Ha0)).
  apply (CL HS P Γ Δ _ rho es es' Ξr b_r B_r b Hc HΔ wΔ hconv hr rs); rewrite ?Ek, ?Eb; auto.
  - constructor; [exact Hrho| |rewrite ifix_ok_lams; exact Hfx|reflexivity]. rewrite iclosed_lams. exact Hcl.
  - rewrite tnest_arity_lams, Ha0. lia.
Qed.

(** The same with the instance fix of the report applied: the body under
    a [Iforce] marker (erased by the decoding and the readback), so that
    [k] arguments always reach the body, λ or not. *)
Theorem CL_vclos_forced P Γ Δ Ξr b_r b bc rho es es' :
  clos_wit P Γ Δ Ξr b_r b -> #|Δ| <> 0 ->
  Forall (twf P) rho -> IL.iclosed (#|Δ| + #|rho|) bc = true -> IL.ifix_ok bc = true ->
  ILLazyDecode.tdecs rho es -> ILDecode.dsubst es #|Δ| bc = ts P #|Γ| #|Δ| (trans b_r) ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' #|Δ| bc = ts P #|Γ| #|Δ| (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  vholds_clos Σ declarations P Γ (Tclos (lams #|Δ| (IL.Iforce bc)) rho) Δ b.
Proof.
  intros (Hc & HΔ & wΔ & hconv & (B_r & hr) & rs & HL) Hk Hrho Hcl Hfx Hes Ec Ees' Erb HLb.
  apply (CL HS P Γ Δ _ rho es es' Ξr b_r B_r b Hc HΔ wΔ hconv hr rs); rewrite ?tnest_body_lams; auto.
  - constructor; [exact Hrho| |rewrite ifix_ok_lams; exact Hfx|destruct #|Δ|; [congruence|reflexivity]].
    rewrite iclosed_lams. exact Hcl.
  - rewrite tnest_arity_lams. cbn. lia.
Qed.

(** The case predicate ([#|pnames| = #|Δ| <> 0]): the first binder's
    domain is the case's code, scoped by the stuck case's [switch_closed]. *)
Theorem CL_case_pred P Γ Δ Ξr b_r b ci pars pr brs rho es es' :
  clos_wit P Γ Δ Ξr b_r b -> #|IL.ci_pnames ci| = #|Δ| -> #|Δ| <> 0 -> tnest_arity pr = 0 ->
  Forall (twf P) rho -> ILDecode.switch_closed #|rho| ci pars pr brs = true ->
  IL.ifix_ok (IL.Icase ci pars pr (IL.Ictor 0) brs) = true ->
  ILLazyDecode.tdecs rho es -> ILDecode.dsubst es #|Δ| pr = ts P #|Γ| #|Δ| (trans b_r) ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' #|Δ| pr = ts P #|Γ| #|Δ| (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  vholds_clos Σ declarations P Γ (case_pred P ci pars pr brs rho) Δ b.
Proof.
  intros (Hc & HΔ & wΔ & hconv & (B_r & hr) & rs & HL) Ep Hk Ha0 Hrho Hsc Hfx Hes Ec Ees' Erb HLb.
  unfold case_pred. rewrite Ep. destruct #|Δ| as [|k] eqn:Ek; [congruence|].
  assert (Eb : tnest_body (IL.Ilam vanon (IL.Icase ci pars pr (IL.Ictor 0) brs) (lams k pr)) = pr)
    by (cbn [tnest_body]; rewrite tnest_body_lams; exact (tnest_body_0 _ Ha0)).
  pose proof Hsc as Hsc'. unfold ILDecode.switch_closed in Hsc'. cbn [IL.iclosed] in Hsc'.
  apply andb_prop in Hsc' as [Hsc' _]. apply andb_prop in Hsc' as [Hsc' _]. apply andb_prop in Hsc' as [_ Hpr].
  rewrite Ep in Hpr.
  pose proof Hfx as Hfx'. cbn [IL.ifix_ok] in Hfx'.
  apply andb_prop in Hfx' as [Hfx' _]. apply andb_prop in Hfx' as [Hfx' _]. apply andb_prop in Hfx' as [_ Hfpr].
  apply (CL HS P Γ Δ _ rho es es' Ξr b_r B_r b Hc HΔ wΔ hconv hr rs); rewrite ?Ek, ?Eb; auto.
  - constructor; [exact Hrho| | |reflexivity].
    + change (IL.iclosed #|rho| (IL.Icase ci pars pr (IL.Ictor 0) brs) && IL.iclosed (S #|rho|) (lams k pr) = true).
      unfold ILDecode.switch_closed in Hsc. rewrite Hsc, iclosed_lams. cbn [andb].
      rewrite <- Hpr. f_equal. lia.
    + change (IL.ifix_ok (IL.Icase ci pars pr (IL.Ictor 0) brs) && IL.ifix_ok (lams k pr) = true).
      rewrite Hfx, ifix_ok_lams. exact Hfpr.
  - cbn [tnest_arity]. rewrite tnest_arity_lams, Ha0. lia.
Qed.

(** The Π codomain ([#|Δ| = 1]): the machine's closure [Tclos (Ilam na A
    B) rho] of [eval]'s [Iprod] (a codomain is a type, not a λ). *)
Theorem CL_prod_cod P Γ Δ Ξr b_r b na A B rho es es' :
  clos_wit P Γ Δ Ξr b_r b -> #|Δ| = 1 -> tnest_arity B = 0 ->
  twf P (Tclos (IL.Ilam na A B) rho) ->
  ILLazyDecode.tdecs rho es -> ILDecode.dsubst es 1 B = ts P #|Γ| 1 (trans b_r) ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' 1 B = ts P #|Γ| 1 (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 1 (trans b)) ->
  vholds_clos Σ declarations P Γ (Tclos (IL.Ilam na A B) rho) Δ b.
Proof.
  intros (Hc & HΔ & wΔ & hconv & (B_r & hr) & rs & HL) E1 Ha0 Hw Hes Ec Ees' Erb HLb. rewrite E1 in HL.
  assert (Eb : tnest_body (IL.Ilam na A B) = B) by (cbn [tnest_body]; exact (tnest_body_0 _ Ha0)).
  apply (CL HS P Γ Δ _ rho es es' Ξr b_r B_r b Hc HΔ wΔ hconv hr rs); rewrite ?E1, ?Eb; auto.
  cbn [tnest_arity]. rewrite Ha0. reflexivity.
Qed.

(** No binder ([#|Δ| = 0]: a branch of a constant constructor, a
    predicate without binders): the suspension itself, applied to no
    argument, is the witness's code. *)
Theorem CL_susp P Γ Δ Ξr b_r b bc rho es es' :
  clos_wit P Γ Δ Ξr b_r b -> #|Δ| = 0 ->
  Forall (twf P) rho -> IL.iclosed #|rho| bc = true -> IL.ifix_ok bc = true ->
  ILLazyDecode.tdecs rho es -> ILDecode.dsubst es 0 bc = ts P #|Γ| 0 (trans b_r) ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' 0 bc = ts P #|Γ| 0 (trans b) ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans b)) ->
  vholds_clos Σ declarations P Γ (vclos P 0 bc rho) Δ b.
Proof.
  intros (Hc & HΔ & wΔ & hconv & (B_r & hr) & rs & HL) E0 Hrho Hcl Hfx Hes Ec Ees' Erb HLb.
  apply length_zero_iff_nil in E0. subst Δ. cbn [vclos]. pose proof HS as (wfΣ & hInj & _).
  assert (Happ : forall n v', vapply n P (vsusp P bc rho) [] = Some v' -> v' = vsusp P bc rho).
  { intros n v'. unfold vapply. destruct n; cbn; intros E; injection E as <-; reflexivity. }
  assert (Hor : forall B, typing Σ Γ b B -> ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ b B (vsusp P bc rho) ∥).
  { intros B hb. pose proof (context_conversion_typing (wfΣ := wfΣ) hconv wΔ hr) as hr'.
    pose proof (vsusp_tdec P bc rho es Hes Hcl) as Hd. rewrite Ec in Hd.
    destruct (holds_of_ired HS Hc hr' HL (vsusp_twf HS P Γ bc rho Hc Hrho Hcl Hfx) Hd (rt_refl _ _ _))
      as [(u & Hu & _ & c)].
    constructor. exists u. split; [exact Hu|]. exact (conv_body HS Γ [] Ξr b_r B_r b u B wΔ hconv hr rs hb _ c). }
  split; [|split].
  - intros n B v' _ _ hb Hv. cbn [vfresh_args length seq map] in Hv. rewrite (Happ n v' Hv). exact (Hor B hb).
  - intros n vs ts0 C v' Hvs hs hC Hv.
    pose proof (subslet_length hs) as El. rewrite List.length_rev in El. cbn in El.
    apply length_zero_iff_nil in El. subst ts0. inversion Hvs; subst.
    rewrite (Happ n v' Hv). cbn [List.rev] in hC |- *. rewrite subst_empty in hC |- *. exact (Hor C hC).
  - exists (ILDecode.dsubst es' 0 bc). split; [|split; [exact Erb|exact HLb]].
    unfold vsusp. rewrite LazyReadbackFacts.trbw_thunk, Ees'. reflexivity.
Qed.

End Shapes.
