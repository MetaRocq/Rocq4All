(* Distributed under the terms of the MIT license. *)
(** * ValueWhnf.v — the instance's [whnf] with the cofixpoint step (G12, v6.4)

    [vwhnfc n P v]: force [v]; then, at most [n] times, if the forced
    value's readback has a projected cofixpoint at the bottom of its spine
    ([ValueCofix.credex]), force the thunk of the unfolded code.  The
    kernel's `whd_stack` with `knr`'s [FCoFix] row under [Zproj]
    (`cClosure.ml:1900-1910`); the departure (readback + re-evaluation of
    the frames from their codes) is discussed in [ValueCofix].

    Part A: a typed term with a projected cofixpoint at the bottom of its
    spine ([vcofix_head], the spec's [cofix_head], constructor for
    constructor) has an erasure on which [tcredex] fires — the
    completeness half that [head_exposed] needs at the loop's exit. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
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

(** ** A. [cofix_head] fires [tcredex] *)

(** The spec's [cofix_head] (v6.7: the case rule on a relevant inductive). *)
Inductive vcofix_head {cf : checker_flags} (Σ : global_env_ext) (Γ : context) : term -> Type :=
| vch_proj_cofix p u pars s mfix idx args :
    vcofix_head Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
| vch_app na sA sB A B f a : vcofix_head Σ Γ f -> vcofix_head Σ Γ (tApp na sA sB A B f a)
| vch_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    vcofix_head Σ Γ c -> vcofix_head Σ Γ (tCase ci p c brs)
| vch_proj p u pars s c : vcofix_head Σ Γ c -> vcofix_head Σ Γ (tProj p u pars s c)
| vch_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    vcofix_head Σ Γ arg.(aa_arg) -> vcofix_head Σ Γ (mkApps (tFix mfix idx) args).

Section Fires.
Context {decls : Ast.Env.global_declarations}.

Lemma tgo_nth l k a : nth_error l k = Some a -> tcredex decls a <> None -> tgo decls l k <> None.
Proof.
  induction l as [|b l IH] in k |- *; intros E H; [destruct k; discriminate|]. destruct k as [|k]; cbn in E |- *.
  - injection E as ->. destruct (tcredex decls a); [discriminate|contradiction].
  - destruct (tgo decls l k) eqn:Eg; [discriminate|]. exfalso. exact (IH k E H Eg).
Qed.

Lemma tgo_app l l' k : tgo decls l k <> None -> tgo decls (l ++ l') k <> None.
Proof.
  induction l as [|b l IH] in k |- *; intros H; [destruct k; contradiction|]. destruct k as [|k]; cbn in H |- *.
  - destruct (tcredex decls b); [discriminate|contradiction].
  - destruct (tgo decls l k) eqn:Eg; [|contradiction]. destruct (tgo decls (l ++ l') k) eqn:Eg'; [discriminate|].
    exfalso. exact (IH k ltac:(rewrite Eg; discriminate) Eg').
Qed.

(** One more argument keeps a redex. *)
Lemma tcredex_mkApp g a : tcredex decls g <> None -> tcredex decls (Ast.mkApps g [a]) <> None.
Proof.
  intros H. destruct g; try (cbn in H; contradiction).
  - (* app *) cbn [Ast.mkApps app]. destruct (is_tfix g) eqn:Ef.
    + destruct g; try discriminate. rewrite tcredex_app_fix in H |- *.
      destruct (fix_rel_t mfix idx); [|contradiction]. destruct (nth_error mfix idx); [|contradiction].
      destruct (tgo decls args (TemplateBasicAst.rarg d)) eqn:Eg; [|contradiction].
      pose proof (tgo_app args [a] (TemplateBasicAst.rarg d) ltac:(rewrite Eg; discriminate)) as H'.
      destruct (tgo decls (args ++ [a]) _); [discriminate|contradiction].
    + rewrite tcredex_app_nonfix in H |- * by exact Ef. destruct (tcredex decls g); [discriminate|contradiction].
  - (* case *) cbn [Ast.mkApps]. rewrite tcredex_app_nonfix by reflexivity. destruct (tcredex decls _); [discriminate|contradiction].
  - (* proj *) cbn [Ast.mkApps]. rewrite tcredex_app_nonfix by reflexivity. destruct (tcredex decls _); [discriminate|contradiction].
Qed.

End Fires.

Section FiresTyped.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Theorem cofix_head_fires Γ u A : typing Σ Γ u A -> vcofix_head Σ Γ u -> tcredex decls (trans u) <> None.
Proof.
  intros h ch. induction ch in A, h |- *.
  - (* projected cofixpoint *)
    destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    destruct (annotated_mkApps_head hc) as [U hU].
    destruct (inversion_tCoFix hU) as [decl [_ [_ [Edecl _]]]].
    cbn [trans]. rewrite trans_mkApps, tred_trans_cofix. cbn [tcredex].
    assert (Hu : tred_unfold true (map tred_erased_def mfix) idx <> None).
    { unfold tred_unfold. rewrite nth_error_map, Edecl. discriminate. }
    destruct args as [|a args]; cbn [map Ast.mkApps tcofix_unf].
    + destruct (tred_unfold true _ idx); [discriminate|contradiction].
    + destruct (tred_unfold true _ idx); [discriminate|contradiction].
  - (* application *)
    cbn [trans]. apply tcredex_mkApp. exact (IHch _ (annotated_app_head h)).
  - (* relevant case *)
    pose proof (typing_case_scrutinee h) as hc.
    pose proof (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' wfΣ translated h)) as Hr.
    cbn [trans] in Hr |- *. unfold LazyReflect.rfrag in Hr. cbn [LazyAstLemmas.htest LazyReflect.rnode] in Hr.
    apply andb_prop in Hr as [Hready _].
    destruct (LazyFrontOk.case_view_relevance _ _ _ _ Hready) as (md & id & Ei & Erel).
    destruct (inductive_tred wfΣ translated d) as [md' [id' [Ei' Erel']]].
    rewrite Ei in Ei'. injection Ei' as <- <-.
    cbn [tcredex]. destruct (LazyFront.case_view decls _ _ _) as [cv|]; cbn [LazyFront.is_frozen] in Erel.
    + specialize (IHch _ hc). destruct (tcredex decls (trans c)); [discriminate|contradiction].
    + rewrite Erel' in Erel. congruence.
  - (* projection *)
    destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    cbn [trans tcredex]. destruct (tcofix_unf (trans c)); [discriminate|].
    specialize (IHch _ hc). destruct (tcredex decls (trans c)); [discriminate|contradiction].
  - (* fixpoint on a relevant recursive argument *)
    destruct (spine_argument_typing h e0) as [ha hdom].
    pose proof e as unf'. unfold unfold_fix in unf'.
    destruct (nth_error mfix idx) as [dd|] eqn:declared; [|discriminate].
    injection unf' as en _. subst narg.
    destruct (fix_argument_binder wfΣ hInj h declared e0 ha hdom) as [na [binder rel]].
    rewrite trans_fix_app. destruct args as [|a0 args0]; [destruct (rarg dd); discriminate|].
    cbn [map Ast.mkApps]. rewrite tcredex_app_fix.
    assert (Er : fix_rel_t (map tred_erased_def mfix) idx = true).
    { unfold fix_rel_t. rewrite tred_fix_relevance_trans, declared, binder. cbn. rewrite rel.
      match goal with H : relevance_of_sort _ = Relevant |- _ => rewrite H end; reflexivity. }
    rewrite Er, nth_error_map, declared. cbn [option_map].
    assert (Eg : tgo decls (map (fun a => trans (aa_arg a)) (a0 :: args0)) (rarg dd) <> None).
    { apply (tgo_nth _ _ (trans (aa_arg arg))); [rewrite nth_error_map, e0; reflexivity|exact (IHch _ ha)]. }
    cbn [tred_erased_def TemplateBasicAst.rarg]. destruct (tgo _ _ _); [discriminate|contradiction].
Qed.

End FiresTyped.

(** ** B. The loop *)

Section Loop.
Import ILLazyMachine.

(** The thunk of a code at the program's fuel (the fuel of its creation,
    as every suspension of the program). *)
Definition vthunkc (P : vprog) (c : IL.il) : tvalue := vthunk (vp_fuel P) (vp_P P) c.

(** One cofixpoint step on a forced value: [None] the forcing diverged
    (fuel), [Some None] no projected cofixpoint at the bottom, [Some (Some
    w')] the next forced value. *)
Definition vstep (P : vprog) (w : tvalue) : option (option tvalue) :=
  match LazyReadback.trbw w with
  | Some x =>
      match credex (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ng (vp_P P)) x with
      | Some x' => let w' := force_val (vthunkc P x') in if is_bot w' then None else Some (Some w')
      | None => Some None
      end
  | None => Some None
  end.

Fixpoint vloop (k : nat) (P : vprog) (w : tvalue) : option tvalue :=
  match k with
  | 0 => None
  | S k =>
      match vstep P w with
      | Some None => Some w
      | Some (Some w') => vloop k P w'
      | None => None
      end
  end.

(** The instance's [whnf]: force, then at most [n] cofixpoint steps. *)
Definition vwhnfc (n : nat) (P : vprog) (v : tvalue) : option tvalue :=
  match vwhnf' n P v with Some w => vloop (S n) P w | None => None end.

Lemma vloop_mono k k' P w r : k <= k' -> vloop k P w = Some r -> vloop k' P w = Some r.
Proof.
  induction k as [|k IH] in k', w |- *; intros Hk E; [discriminate|]. destruct k' as [|k']; [lia|].
  cbn [vloop] in E |- *. destruct (vstep P w) as [[w'|]|]; [|exact E|discriminate]. apply IH; [lia|exact E].
Qed.

Lemma vloop_exit k P w r : vloop k P w = Some r -> vstep P r = Some None.
Proof.
  induction k as [|k IH] in w |- *; intros E; [discriminate|]. cbn [vloop] in E.
  destruct (vstep P w) as [[w'|]|] eqn:Es; [exact (IH _ E)|injection E as <-; exact Es|discriminate].
Qed.

End Loop.

(** ** C. The step and the loop hold *)

Section Holds.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).

(** The tables facts [credex_ts] asks for, at a context the program knows. *)
Lemma tables_facts P Γ : vctx_ok declarations P Γ -> wf_local Σ Γ ->
  let tb := vtbd P #|Γ| in let Tc := LazyFront.lp_tb (vp_P P) in let ng := LazyFront.lp_ng (vp_P P) in
  let L := vL P #|Γ| in
  (forall l, L l -> l <> LazyFront.Lbad) /\
  (forall m i, L (LazyFront.Latom (LazyFront.ACofix m i)) ->
     LazyFront.tb_atom tb (LazyFront.ACofix m i) < ng /\
     LazyFront.tb_atom_of Tc (LazyFront.tb_atom tb (LazyFront.ACofix m i)) = LazyFront.ACofix m i /\
     LazyFront.tb_atom Tc (LazyFront.ACofix m i) = LazyFront.tb_atom tb (LazyFront.ACofix m i)) /\
  (forall a, L (LazyFront.Latom a) -> (forall m i, a <> LazyFront.ACofix m i) -> LazyFront.tb_atom tb a < ng ->
     forall m i, LazyFront.tb_atom_of Tc (LazyFront.tb_atom tb a) <> LazyFront.ACofix m i) /\
  (forall i fr, L (LazyFront.Lind i fr) -> snd (LazyFront.tb_ind_of Tc (LazyFront.tb_ind tb i fr)) = fr).
Proof.
  intros Hc wΓ tb Tc ng L. destruct (inst_at HS P Γ Hc wΓ) as [FO _].
  pose proof Hc as (Ed & Er & _). rewrite Ed in Er.
  pose proof (ValueView.L_inv P Γ FO) as Hinv. pose proof (vctx_len Hc) as Hlen.
  pose proof (ValueView.atom_loaded P Γ FO (f_ng P Er) Hlen) as Hld.
  split; [|split; [|split]].
  - intros l Hl ->. exact (Hinv _ Hl).
  - intros m i Hl. destruct (Hld _ Hl ltac:(intros j; discriminate)) as (E1 & E2 & E3).
    unfold tb. rewrite E1. auto.
  - intros a Hl Hn Hg m i E. pose proof (Hinv _ Hl) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
    set (g := LazyFront.tb_atom (vtbd P #|Γ|) a) in *.
    assert (Hat : LazyFront.tb_atom_of (vtbd P #|Γ|) g =
                  match LazyFront.tb_atom_of Tc g with LazyFront.AHyp j => LazyFront.AHyp (j + (#|Γ| - #|vp_ctx P|)) | b => b end).
    { assert (Hlt : Nat.ltb g (LazyFront.lp_ng (vp_P P)) = true) by (apply Nat.ltb_lt; exact Hg).
      unfold vtbd, ValueDepth.tb_at. cbn [LazyFront.tb_atom_of]. rewrite Hlt. reflexivity. }
    change (LazyFront.tb_atom_of Tc g = LazyFront.ACofix m i) in E. rewrite E in Hat. rewrite Hat in Hi. exact (Hn m i (eq_sym Hi)).
  - intros i fr Hl. pose proof (Hinv _ Hl) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
    change (LazyFront.tb_ind_of Tc (LazyFront.tb_ind tb i fr) = (i, fr)) in Hi. rewrite Hi. reflexivity.
Qed.

End Holds.
