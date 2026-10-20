(* Distributed under the terms of the MIT license. *)
(** * ValueInstance.v — WP-V2': V2's theorems as spec v6's invariant clauses

    The instance's [ctx_ok]/[holds] (plan §2.2) on V2's own copies of the
    engine operations ([vprog], [vload], [vfresh], [vwhnf'], [vdec]: WP-V1
    had not committed its v6 operations when this ran), and the clauses
    [holds_ctx], [holds_means], [ctx_ok_load], [ctx_ok_push], [holds_lift],
    [load_holds], [fresh_holds], [whnf_holds], [whnf_idem], each stated as
    in [ValueSpec.v] v6 with ONE difference, the spec gap G7 (packet
    WP-V2.md §7): [ctx_ok] is indexed by the environment's declarations
    and [holds] by [cf], [Σ] and the declarations, and [holds_lift] takes
    [spec_env].  v6 makes them [Parameter]s outside [Section Spec], so they
    cannot mention [Σ]; but a value loaded from ONE environment held in
    ANOTHER that translates differently makes [whnf_holds] false. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReflect
  LazyFrontOk LazyFrontFacts LazyFrontEnv LazyEngineProofs LazyEngineImpl OriginSyntactic ValueDepth.
From MetaRocq.Lazy Require Import ValueOrigin.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The instance's definitions (V2's copies; WP-V1 re-targets them) *)

Record vprog : Type := mkvprog {
  vp_P     : LazyFront.lazy_prog;
  vp_decls : Ast.Env.global_declarations;
  vp_ctx   : Ast.Env.context;          (** the loaded context ([Γ0(P)]) *)
  vp_fuel  : nat;
  vp_goal  : Ast.term
}.

(** [load] on ONE goal (WP-B1's front end; the goal-list front end is
    WP-V1's/V3's): any other list is declined. *)
Definition vload (n : nat) (d : Ast.Env.global_declarations) (Γ : Ast.Env.context) (ts : list Ast.term)
  : option (vprog * list ILLazyMachine.tvalue) :=
  match ts with
  | [t] =>
      match LazyEngine.reduce_front n d Γ t with
      | Some P => Some (mkvprog P d Γ n t, [vgoal n P])
      | None => None
      end
  | _ => None
  end.

Definition vtbd (P : vprog) (d : nat) : LazyFront.tables :=
  ValueDepth.tb_at (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ng (vp_P P)) (d - #|vp_ctx P|).

Definition vL (P : vprog) (d : nat) : LazyFront.leaf -> Prop :=
  ValueDepth.L_at (LazyFrontFacts.tbl_mem (LazyFront.lp_lists (vp_P P))) (d - #|vp_ctx P|).

Definition vfresh (P : vprog) (d : nat) : ILLazyMachine.tvalue :=
  ILLazyMachine.Taccu (ILLazyMachine.TAid (LazyFront.lp_ng (vp_P P) + (d - #|vp_ctx P|))) [].

(** v6's [whnf] has no δ flag: forcing (a thunk forces at its creation flags). *)
Definition vwhnf' (n : nat) (P : vprog) (v : ILLazyMachine.tvalue) : option ILLazyMachine.tvalue := vwhnf true n v.

Definition vdec (P : vprog) (d : nat) (v : ILLazyMachine.tvalue) : option Ast.term := vdecode (vtbd P) d v.

(** [ctx_ok]: the program is a front end's answer at its recorded context
    in these declarations, and [Γ] is that context extended by assumptions. *)
Definition vctx_ok (decls : Ast.Env.global_declarations) (P : vprog) (Γ : context) : Prop :=
  vp_decls P = decls /\
  LazyEngine.reduce_front (vp_fuel P) (vp_decls P) (vp_ctx P) (vp_goal P) = Some (vp_P P) /\
  exists Γ0 Δ, Γ = Γ0 ,,, Δ /\ trans_local Γ0 = vp_ctx P /\ assumptions Δ.

(** [holds] (plan §2.2): V2's [vrep] at the value's flags, and the decode. *)
Definition vholds {cf : checker_flags} (Σ : global_env_ext) (decls : Ast.Env.global_declarations)
  (P : vprog) (Γ : context) (v : ILLazyMachine.tvalue) (t : term) : Prop :=
  vctx_ok decls P Γ /\
  exists δ, vrep_at (Σ := Σ) (decls := vp_decls P) (vp_P P) (vtbd P) Γ (vL P #|Γ|) δ v t /\
    vdec P #|Γ| v = Some (trans t).

(** ** Bridges to [ValueOrigin]'s sections *)

Lemma vtbd_eq P (Γ0 : context) : trans_local Γ0 = vp_ctx P -> tbd (vp_P P) Γ0 = vtbd P.
Proof.
  intros E. unfold tbd, vtbd. assert (#|Γ0| = #|vp_ctx P|) as ->; [|reflexivity].
  rewrite <- E. unfold trans_local. now rewrite length_map.
Qed.

Lemma vL_eq P (Γ0 : context) : trans_local Γ0 = vp_ctx P ->
  Ld Γ0 (LazyFrontFacts.tbl_mem (LazyFront.lp_lists (vp_P P))) = vL P.
Proof.
  intros E. unfold Ld, vL. assert (#|Γ0| = #|vp_ctx P|) as ->; [|reflexivity].
  rewrite <- E. unfold trans_local. now rewrite length_map.
Qed.

Section Facts.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Variables (P : vprog) (Γ0 : context).
Hypothesis Er : LazyEngine.reduce_front (vp_fuel P) decls (vp_ctx P) (vp_goal P) = Some (vp_P P).
Hypothesis Ec : trans_local Γ0 = vp_ctx P.

Local Abbreviation P0 := (vp_P P).
Local Abbreviation L0 := (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P0)).

Lemma f_FF : LazyFrontFacts.front_facts decls (vp_ctx P) (vp_goal P) P0.
Proof. exact (LazyEngineProofs.reduce_front_facts _ _ _ _ _ Er). Qed.

Lemma f_mr : ILMachine.mr_rd (LazyFront.lp_mr P0) = LazyFront.lp_rd P0.
Proof. exact (LazyFrontFacts.fo_mr _ _ _ _ f_FF). Qed.

Lemma f_ng : forall a, L0 (LazyFront.Latom a) -> LazyFront.tb_atom (LazyFront.lp_tb P0) a < LazyFront.lp_ng P0.
Proof. exact (LazyFrontFacts.fo_atom_lt _ _ _ _ f_FF). Qed.

Lemma f_body : forall g, LazyFront.lp_ng P0 <= g -> LazyFront.lp_body P0 g = None.
Proof.
  intros g Hg. rewrite (LazyFrontFacts.fo_body _ _ _ _ f_FF). destruct (Nat.ltb_spec g (LazyFront.lp_ng P0)); [lia|reflexivity].
Qed.

Lemma f_F : LazyFront.lp_F P0 = LazyFront.lazy_flags (LazyFront.lp_body P0).
Proof. exact (LazyFrontFacts.fo_F _ _ _ _ f_FF). Qed.

Hypothesis wfΓ0 : wf_local Σ Γ0.

Lemma f_EF : LazyFrontOk.env_front decls (trans_local Γ0).
Proof. exact (LazyEngineImpl.front_env wfΣ translated (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) Γ0 wfΓ0). Qed.

Lemma f_FO : LazyFrontOk.front_ok decls (trans_local Γ0) (LazyFront.front_level decls) (LazyFront.lp_tb P0)
  (LazyFront.lp_rd P0) (LazyFront.lp_glob P0) (LazyFront.lp_F P0) (LazyFront.lp_body P0) L0.
Proof. pose proof f_EF as H. rewrite Ec in H |- *. exact (LazyEngineProofs.reduce_front_ok _ _ _ _ _ H Er). Qed.

Lemma f_HE : LazyFrontEnv.env_ok decls.
Proof. exact (LazyFrontOk.env_front_env_ok _ _ f_EF). Qed.

End Facts.

Lemma vctx_len {decls P Γ} : vctx_ok decls P Γ -> #|vp_ctx P| <= #|Γ|.
Proof.
  intros (_ & _ & Γ0 & Δ & -> & Ec & _). rewrite <- Ec, app_context_length. unfold trans_local. rewrite length_map. lia.
Qed.

(** ** The clauses *)

Section Spec.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.

Definition spec_env : Type :=
  wf Σ × Property1 Σ ×
  (trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation ctx_ok := (vctx_ok declarations).

Theorem holds_ctx : forall P Γ v t, holds P Γ v t -> ctx_ok P Γ.
Proof. intros P Γ v t [H _]. exact H. Qed.

Theorem holds_means : forall P Γ v t, holds P Γ v t -> vdec P #|Γ| v = Some (trans t).
Proof. intros P Γ v t [_ (δ & _ & H)]. exact H. Qed.

Theorem ctx_ok_load : forall n Γ ts P vs,
  vload n declarations (trans_local Γ) (map trans ts) = Some (P, vs) -> ctx_ok P Γ.
Proof.
  intros n Γ ts P vs. unfold vload. destruct (map trans ts) as [|t [|t' l]]; try discriminate.
  destruct (LazyEngine.reduce_front n declarations (trans_local Γ) t) as [P0|] eqn:Er; [|discriminate].
  intros E. injection E as <- _. split; [reflexivity|]. split; [exact Er|].
  exists Γ, []. split; [reflexivity|]. split; [reflexivity|constructor].
Qed.

Theorem ctx_ok_push : forall P Γ na s A, ctx_ok P Γ -> ctx_ok P (Γ ,, vass na s A).
Proof.
  intros P Γ na s A (Ed & Er & Γ0 & Δ & -> & Ec & HΔ). split; [exact Ed|]. split; [exact Er|].
  exists Γ0, (vass na s A :: Δ). split; [reflexivity|]. split; [exact Ec|]. constructor; [reflexivity|exact HΔ].
Qed.

(** [whnf_idem]: a forced well-formed value is not a thunk. *)
Theorem whnf_idem : forall P Γ t n v v',
  holds P Γ v t -> vwhnf' n P v = Some v' -> vwhnf' n P v' = Some v'.
Proof.
  intros P Γ t n v v' [_ (δ & Hr & _)] Hw. unfold vwhnf', vwhnf in *.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection Hw as <-.
  destruct (ILLazySound.force_val_sound _ _ _ v (vrep_twf _ _ Hr) (ILLazySound.is_bot_false _ Eb)) as (_ & Hnt & _).
  pose proof (LazyEngineProofs.not_thunk _ Hnt) as Ht.
  destruct (ILLazyMachine.force_val v); cbn in Ht, Eb |- *; try discriminate; reflexivity.
Qed.

(** [fresh_holds]: the level atom has no body ([twa_id]) and reads back
    as [tRel 0] through [tb_at_level]. *)
Theorem fresh_holds : forall P Γ na s A,
  ctx_ok P Γ -> wf_local Σ (Γ ,, vass na s A) ->
  holds P (Γ ,, vass na s A) (vfresh P #|Γ|) (tRel 0).
Proof.
  intros P Γ na s A Hc wfx. pose proof (vctx_len Hc) as Hle. pose proof Hc as (Ed & Er & _).
  split; [exact (ctx_ok_push P Γ na s A Hc)|]. exists true.
  set (k := (#|Γ ,, vass na s A| - #|vp_ctx P|)).
  assert (Ek : k = S (#|Γ| - #|vp_ctx P|)) by (unfold k; cbn; lia).
  assert (Eg : LazyFront.tb_atom (vtbd P #|Γ ,, vass na s A|) (LazyFront.AHyp 0) = (LazyFront.lp_ng (vp_P P) + (#|Γ| - #|vp_ctx P|))%nat).
  { unfold vtbd. fold k. rewrite ValueDepth.tb_at_binder by lia. f_equal. lia. }
  split.
  - split.
    + constructor; [|constructor]. constructor. cbn [vflags]. rewrite (f_F P Er). cbn.
      rewrite (f_body P Er) by lia. reflexivity.
    + constructor. exists (tRel 0), (lift0 1 (decl_type (vass na s A))). split; [split|].
      * cbn [trans]. unfold canon. rewrite LazyReflect.tr_rel. cbn [Nat.ltb]. rewrite Nat.sub_0_r, Eg.
        change (IL.Iatom (LazyFront.lp_ng (vp_P P) + (#|Γ| - #|vp_ctx P|))%nat)
          with (IL.mkIApps (IL.Iatom (LazyFront.lp_ng (vp_P P) + (#|Γ| - #|vp_ctx P|))%nat) []).
        constructor; constructor.
      * cbn [trans]. rewrite LazyReflect.lv_rel. cbn. constructor; [|constructor]. unfold vL. fold k. cbn. left. lia.
      * apply cumul_Refl. apply type_Rel; [exact wfx|reflexivity].
  - unfold vdec, vdecode. cbn. destruct (Nat.ltb_spec (LazyFront.lp_ng (vp_P P) + (#|Γ| - #|vp_ctx P|)) (LazyFront.lp_ng (vp_P P))); [lia|].
    cbn. do 2 f_equal. lia.
Qed.

(** [load_holds] per goal: [load_rep1] + [load_means1]. *)
Theorem load_holds : spec_env -> forall n Γ ts As P vs,
  All2 (fun t A => typing Σ Γ t A) ts As ->
  vload n declarations (trans_local Γ) (map trans ts) = Some (P, vs) ->
  Forall2 (fun v t => holds P Γ v t) vs ts.
Proof.
  intros (wfΣ & hInj & translated) n Γ ts As P vs HT.
  intros E0. pose proof (ctx_ok_load n Γ ts P vs E0) as Hc. revert E0.
  unfold vload. destruct ts as [|t [|t' l]]; cbn [map]; try discriminate.
  inversion HT as [|? A ? ? ht _]; subst.
  destruct (LazyEngine.reduce_front n declarations (trans_local Γ) (trans t)) as [P0|] eqn:Er; [|discriminate].
  intros E. injection E as <- <-.
  assert (Hl : vload1 n declarations (trans_local Γ) (trans t) = Some (P0, vgoal n P0)) by (unfold vload1; rewrite Er; reflexivity).
  constructor; [|constructor].
  split; [exact Hc|]. exists true.
  pose proof (vtbd_eq (mkvprog P0 declarations (trans_local Γ) n (trans t)) Γ eq_refl) as Etb.
  pose proof (vL_eq (mkvprog P0 declarations (trans_local Γ) n (trans t)) Γ eq_refl) as EL.
  cbn [vp_P vp_decls] in *. rewrite <- Etb, <- EL. split.
  - exact (load_rep1 wfΣ translated (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) n Γ t A P0 _ ht Hl).
  - unfold vdec. rewrite <- Etb.
    exact (load_means1 wfΣ translated (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) n Γ t A P0 _ ht Hl).
Qed.

(** [whnf_holds]: [force_origin] (values built at δ on) and
    [force_origin_off_split] + [iflex_flex] (built at δ off). *)
Theorem whnf_holds : spec_env -> forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t ->
  vwhnf' n P v = Some v' ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A × (EngineSpec.whnf_s Σ Γ u + vflex_head Σ Γ u) ∥.
Proof.
  intros (wfΣ & hInj & translated) n P Γ t A v v' ht [Hc (δ & Hr & Hd)] Hw.
  pose proof Hc as (Ed & Er & Γ0 & Δ & EΓ & Ec & HΔ). rewrite Ed in Er, Hr. subst Γ.
  pose proof (wf_local_app_l _ _ _ (typing_wf_local ht)) as wfΓ0.
  rewrite <- (vtbd_eq P Γ0 Ec), <- (vL_eq P Γ0 Ec) in Hr.
  destruct (prog_at_ext (vp_P P) Γ0 _ (f_HE wfΣ translated Γ0 wfΓ0) (f_FO wfΣ translated P Γ0 Er Ec wfΓ0)
    (f_mr P Er) (f_ng P Er) (f_body P Er) Δ HΔ) as [FO Emr].
  unfold vwhnf', vwhnf in Hw.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection Hw as <-.
  pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
  pose proof (ILLazySound.force_val_sound _ _ _ v (vrep_twf _ _ Hr) Hne) as (Hw' & _ & _).
  destruct (LazyEngineProofs.trbw_total _ _ _ _ Hw') as [x Hx].
  destruct δ.
  - destruct (force_origin wfΣ hInj translated _ _ _ _ _ _ _ _ FO Emr t A v x ht Hr Hne Hx)
      as [[(u & Eu & ctu & hnf & hu & rep)] Hw2].
    constructor. exists u. split; [|split; [exact ctu|left; exact hnf]].
    split; [exact Hc|]. exists true. rewrite <- (vtbd_eq P Γ0 Ec), <- (vL_eq P Γ0 Ec). rewrite Ed.
    split; [split; [exact Hw2|constructor; exact rep]|].
    unfold vdec, vdecode. rewrite <- (vtbd_eq P Γ0 Ec), Hx, Eu. reflexivity.
  - destruct (force_origin_off_split wfΣ hInj translated _ _ _ _ _ _ _ _ FO Emr t A v x ht Hr Hne Hx)
      as [(u & Eu & ctu & hu & hnf & rep)].
    assert (Hdec : vdec P #|Γ0 ,,, Δ| (ILLazyMachine.force_val v) = Some (trans u)).
    { unfold vdec, vdecode. rewrite <- (vtbd_eq P Γ0 Ec), Hx, Eu. reflexivity. }
    assert (Hh : holds P (Γ0 ,,, Δ) (ILLazyMachine.force_val v) u).
    { split; [exact Hc|]. exists false. rewrite <- (vtbd_eq P Γ0 Ec), <- (vL_eq P Γ0 Ec). rewrite Ed.
      split; [split; [exact Hw'|constructor; exact rep]|]. exact Hdec. }
    destruct hnf as [hnf|(Hfl & _ & HLu)].
    + constructor. exists u. split; [exact Hh|]. split; [exact ctu|]. left; exact hnf.
    + destruct (iflex_flex wfΣ translated (Γ0 ,,, Δ) _ _ _ _ _ _ FO _ Hfl u A hu HLu eq_refl) as [Hf].
      constructor. exists u. split; [exact Hh|]. split; [exact ctu|]. right; exact Hf.
Qed.

(** [holds_lift] (G1): [vrep_weaken] for the invariant; for the decode,
    the readback of a held value is itself a canonical code ([trbw_sound]
    + [canon_ired]), so it reads back one level deeper as the lifted term
    ([tb_at_shift] + [tr_lift2] + [canon_back]).  No change to [tb_at] is
    needed: the invariant excludes levels at or above the depth. *)
Theorem holds_lift : spec_env -> forall P Γ Δ v t,
  holds P Γ v t -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  holds P (Γ ,,, Δ) v (lift0 #|Δ| t).
Proof.
  intros (wfΣ & hInj & translated) P Γ Δ v t [Hc (δ & Hr & Hd)] HΔ wfx.
  pose proof Hc as (Ed & Er & Γ0 & Δ0 & EΓ & Ec & HΔ0). rewrite Ed in Er, Hr. subst Γ.
  pose proof (wf_local_app_l _ _ _ (wf_local_app_l _ _ _ wfx)) as wfΓ0.
  set (HE := f_HE wfΣ translated Γ0 wfΓ0).
  set (FO0 := f_FO wfΣ translated P Γ0 Er Ec wfΓ0).
  assert (Hc' : ctx_ok P (Γ0 ,,, Δ0 ,,, Δ)).
  { split; [exact Ed|]. split; [rewrite Ed; exact Er|]. exists Γ0, (Δ0 ,,, Δ).
    split; [unfold app_context; apply app_assoc|]. split; [exact Ec|]. unfold app_context; apply List.Forall_app; split; assumption. }
  rewrite <- (vtbd_eq P Γ0 Ec), <- (vL_eq P Γ0 Ec) in Hr.
  split; [exact Hc'|]. exists δ. rewrite <- (vtbd_eq P Γ0 Ec), <- (vL_eq P Γ0 Ec). rewrite Ed.
  split; [exact (vrep_weaken wfΣ (vp_P P) Γ0 _ HE Δ0 Δ δ v t wfx Hr)|].
  (* the decode, one level deeper *)
  destruct (prog_at_ext (vp_P P) Γ0 _ HE FO0 (f_mr P Er) (f_ng P Er) (f_body P Er) Δ0 HΔ0) as [FO Emr].
  destruct (prog_at_ext (vp_P P) Γ0 _ HE FO0 (f_mr P Er) (f_ng P Er) (f_body P Er) (Δ0 ,,, Δ)
    ltac:(unfold app_context; apply List.Forall_app; split; assumption)) as [FO' _].
  replace (Γ0 ,,, (Δ0 ,,, Δ)) with (Γ0 ,,, Δ0 ,,, Δ) in FO' by (unfold app_context; now rewrite app_assoc).
  unfold vdec, vdecode in Hd |- *. rewrite <- (vtbd_eq P Γ0 Ec) in Hd |- *.
  destruct (LazyReadback.trbw v) as [x|] eqn:Ex; [|discriminate]. injection Hd as Hd.
  destruct Hr as [Hw [(s & B & [Hds HL] & cst)]].
  pose proof (fst (cumul_typing wfΣ _ Conv s t B cst)) as hs.
  destruct (LazyReadbackFacts.trbw_sound _ _ _ v _ x Hw Hds Ex) as [HR _].
  rewrite Emr in HR.
  assert (HR' : ILRed.ired (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))
                  (canon (decls := declarations) (tbd (vp_P P) Γ0 #|Γ0 ,,, Δ0|) (trans s)) x).
  { destruct δ; [exact HR|exact (ired_nodelta _ _ _ _ _ HR)]. }
  destruct (canon_ired wfΣ hInj translated _ _ _ _ _ _ _ FO hs HL HR') as [[w [-> [_ [hw HLw]]]]].
  rewrite (canon_back wfΣ translated _ _ _ _ _ _ _ FO hw HLw) in Hd.
  (* the code of [w] at depth d is the code of [lift0 #|Δ| w] at depth d + #|Δ| *)
  assert (Ek : #|Γ0 ,,, Δ0 ,,, Δ| - #|Γ0| = (#|Δ| + (#|Γ0 ,,, Δ0| - #|Γ0|))%nat) by (rewrite !app_context_length; lia).
  assert (Ecode : canon (decls := declarations) (tbd (vp_P P) Γ0 #|Γ0 ,,, Δ0|) (trans w) =
                  canon (decls := declarations) (tbd (vp_P P) Γ0 #|Γ0 ,,, Δ0 ,,, Δ|) (trans (lift0 #|Δ| w))).
  { unfold canon, tbd. rewrite Ek, OriginSyntactic.tred_trans_lift. symmetry.
    exact (ValueDepth.tr_lift2 declarations HE _ _ (ValueDepth.tb_at_agree2 _ _ _ _) _ _ _ _ _ _
      (ValueDepth.tb_at_shift (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ng (vp_P P)) _ #|Δ|)). }
  pose proof (weakening Σ _ Δ w B wfΣ wfx hw) as hw'.
  assert (HLw' : Forall (Ld Γ0 (LazyFrontFacts.tbl_mem (LazyFront.lp_lists (vp_P P))) #|Γ0 ,,, Δ0 ,,, Δ|)
                   (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans (lift0 #|Δ| w)))).
  { unfold Ld. rewrite Ek, OriginSyntactic.tred_trans_lift, (ValueDepth.lv_lift_sh declarations HE _ _ 0).
    apply LazyReflect.Forall_map_intro. apply Forall_forall. intros l Hl. apply ValueDepth.L_at_shift.
    exact (proj1 (Forall_forall _ _) HLw l Hl). }
  rewrite Ecode, (canon_back wfΣ translated _ _ _ _ _ _ _ FO' hw' HLw').
  f_equal. rewrite !OriginSyntactic.tred_trans_lift, Hd. reflexivity.
Qed.

End Spec.
