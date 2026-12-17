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

(** ** B0. Can a value hold a projected cofixpoint? (WP-V7 fix 2)

    [vcofix_possible Tc ng w = false] guarantees that [credex] finds
    nothing in [w]'s readback ([vcofix_possible_none]), so [vstep] reads
    [w] back only when the test answers [true].  The test follows the
    positions [credex] descends, on the value itself: the scrutinee of a
    stuck projection ([TAproj]) or match ([TAswitch]) and the recursive
    argument of a stuck fixpoint ([TAfix], when the fixpoint's arguments
    stop exactly at it); it answers [true] at a projection whose scrutinee
    may have a cofixpoint-encoding atom at its head ([vhead_cofix]) and,
    conservatively, at any value whose readback's head it cannot see
    without the readback (a local thunk's code, a closure whose code is not
    a λ, the remaining accumulators).  As the kernel, which sees the
    [FCoFix] head when a [Zproj]/[ZcaseT] frame is on the stack
    (`cClosure.ml`, [knr]), the decision is made from the value's head
    and spine, not from a reconstructed term; a value-level weak head
    (constructor block, λ-closure, product, fixpoint, global atom, stuck
    application of a non-cofixpoint atom) answers [false] in O(1). *)

Section CofixTest.
Import IL ILLazyMachine.
Variables (Tc : LazyFront.tables) (ng : gidx).

Definition vatom_cofix (g : gidx) : bool :=
  gidx_ltb g ng && match LazyFront.tb_atom_of Tc g with LazyFront.ACofix _ _ => true | _ => false end.

(** May the head of [v]'s readback be a cofixpoint-encoding atom? *)
Definition vhead_cofix (v : tvalue) : bool :=
  match v with
  | Tclos (Ilam _ _ _) _ | Tfix _ _ _ | Tblock _ _ _ _ _ | Tprod _ _ _ | Tbot => false
  | Tthunk (Some g, _, _) _ => vatom_cofix g
  | Taccu (TAid g) _ => vatom_cofix g
  | Taccu (TActor _) _ | Taccu (TAproj _ _) _ | Taccu (TAswitch _ _ _ _ _ _) _ => false
  | _ => true
  end.

(** The fixpoint's recursive argument is at position [n] (or the
    component is missing, where [credex] answers [None]). *)
Definition vrarg_at (mfix : list (aname * il * nat * il)) (i n : nat) : bool :=
  match nth_error mfix i with Some d => Nat.eqb (fd_rarg d) n | None => true end.

Fixpoint vcofix_possible (v : tvalue) : bool :=
  match v with
  | Tclos (Ilam _ _ _) _ | Tfix _ _ _ | Tblock _ _ _ _ _ | Tprod _ _ _ | Tbot => false
  | Tthunk (Some _, _, _) _ => false
  | Tpap (Tclos (Ilam _ _ _) _) _ _ => false
  | Taccu a _ =>
      match a with
      | TAid _ | TActor _ => false
      | TAproj _ c => vhead_cofix c || vcofix_possible c
      | TAswitch _ _ _ c _ _ => vcofix_possible c
      | TAfix r fp =>
          match fp with
          | Tfix mfix _ i => if vrarg_at mfix i 0 then vcofix_possible r else true
          | Tpap (Tfix mfix _ i) fargs _ => if vrarg_at mfix i #|fargs| then vcofix_possible r else true
          | _ => true
          end
      | _ => true
      end
  | _ => true
  end.

(** *** Soundness *)

Lemma vcp_credex_nonfix h ts : (forall f a, h <> Iapp f a) -> (forall m i, h <> Ifix m i) ->
  ValueCofix.credex Tc ng h = None -> ValueCofix.credex Tc ng (mkIApps h ts) = None.
Proof.
  intros Ha Hf Hc. induction ts as [|b ts IH] using rev_ind; [exact Hc|].
  rewrite mkIApps_app. cbn [mkIApps ValueCofix.credex]. rewrite (ILRed.spine_mkIApps_head h ts Ha).
  destruct h; try (rewrite IH; reflexivity). exfalso; eapply Hf; reflexivity.
Qed.

Lemma vcp_credex_fix m i l1 a l2 : (forall d, nth_error m i = Some d -> fd_rarg d = #|l1|) ->
  ValueCofix.credex Tc ng a = None -> ValueCofix.credex Tc ng (mkIApps (Ifix m i) (l1 ++ a :: l2)) = None.
Proof.
  intros Hr Ha. induction l2 as [|b l2 IH] using rev_ind.
  - rewrite mkIApps_app. cbn [mkIApps ValueCofix.credex].
    rewrite (ILRed.spine_mkIApps_head (Ifix m i) l1 ltac:(discriminate)).
    destruct (ILRed.fix_rel_ok m i); [|reflexivity]. destruct (nth_error m i) as [d|] eqn:E; [|reflexivity].
    rewrite (Hr d eq_refl), Nat.eqb_refl, Ha. reflexivity.
  - replace (l1 ++ a :: l2 ++ [b]) with ((l1 ++ a :: l2) ++ [b]) by (rewrite <- app_assoc; reflexivity).
    rewrite mkIApps_app. cbn [mkIApps ValueCofix.credex].
    rewrite (ILRed.spine_mkIApps_head (Ifix m i) _ ltac:(discriminate)).
    destruct (ILRed.fix_rel_ok m i); [|reflexivity]. destruct (nth_error m i) as [d|] eqn:E; [|reflexivity].
    rewrite (Hr d eq_refl), length_app. cbn [length].
    replace (Nat.eqb (#|l1| + S #|l2|) #|l1|) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Nat.ltb #|l1| (#|l1| + S #|l2|)) with true by (symmetry; apply Nat.ltb_lt; lia).
    rewrite IH. reflexivity.
Qed.

(** The decoding of a fixpoint value: the fixpoint, its components'
    recursive argument positions unchanged. *)
Lemma vcp_dsubst_fix es mfix i : exists m', ILDecode.dsubst es 0 (Ifix mfix i) = Ifix m' i /\
  (forall d', nth_error m' i = Some d' -> exists d, nth_error mfix i = Some d /\ fd_rarg d' = fd_rarg d).
Proof.
  unfold ILDecode.dsubst. cbn [strip isubst]. eexists; split; [reflexivity|].
  intros d'. rewrite !nth_error_map. destruct (nth_error mfix i) as [d|]; [|discriminate].
  cbn [option_map]. intros E. injection E as <-. exists d. split; [reflexivity|].
  destruct d as [[[na ty] ra] b]. reflexivity.
Qed.

Lemma vrarg_at_dsubst es mfix i n m' : vrarg_at mfix i n = true ->
  ILDecode.dsubst es 0 (Ifix mfix i) = Ifix m' i -> forall d', nth_error m' i = Some d' -> fd_rarg d' = n.
Proof.
  intros Hv E d' Ed'. destruct (vcp_dsubst_fix es mfix i) as (m'' & E' & Hm). rewrite E in E'. injection E' as <-.
  destruct (Hm d' Ed') as (d & Ed & Er). unfold vrarg_at in Hv. rewrite Ed in Hv. apply Nat.eqb_eq in Hv. congruence.
Qed.

Lemma vcp_drop_lams_lam k t : k < tnest_arity t -> exists na A b, LazyReadback.drop_lams k t = Ilam na A b.
Proof.
  induction k as [|k IH] in t |- *; destruct t; cbn [tnest_arity]; intros H; try lia.
  - do 3 eexists; reflexivity.
  - cbn [LazyReadback.drop_lams]. apply IH. lia.
Qed.

Lemma vcp_cofix_unfold_head x h args : spine x = (h, args) -> (forall g, h = Iatom g -> vatom_cofix g = false) ->
  ValueCofix.cofix_unfold Tc ng x = None.
Proof.
  intros E H. unfold ValueCofix.cofix_unfold. rewrite E. destruct h as [|g| | | | | | | | | |]; try reflexivity.
  specialize (H _ eq_refl). unfold vatom_cofix in H. destruct (gidx_ltb g ng); [|reflexivity].
  cbn [andb] in H. destruct (LazyFront.tb_atom_of Tc g); try reflexivity; discriminate.
Qed.

Local Ltac red_in H := cbv beta iota in H.

Lemma vhead_cofix_none v x : vhead_cofix v = false -> LazyReadback.trbw v = Some x ->
  ValueCofix.cofix_unfold Tc ng x = None.
Proof.
  intros Hv Ex. destruct v as [t rho|f args skip|mfix rho i|[[o p] e] th|r np bt prho fs|na vA vB|a args|];
    cbn [vhead_cofix] in Hv; try discriminate.
  - destruct t; try discriminate. rewrite LazyReadbackFacts.trbw_clos in Ex.
    destruct (LazyReadback.trbws rho) as [es|]; red_in Ex; [|discriminate]. injection Ex as <-. reflexivity.
  - rewrite LazyReadbackFacts.trbw_fix in Ex.
    destruct (LazyReadback.trbws rho) as [es|]; red_in Ex; [|discriminate]. injection Ex as <-. reflexivity.
  - destruct o as [g|]; [|discriminate]. rewrite LazyReadbackFacts.trbw_gthunk in Ex. injection Ex as <-.
    apply (vcp_cofix_unfold_head _ (Iatom g) []); [reflexivity|]. intros g' E; injection E as <-; exact Hv.
  - rewrite LazyReadbackFacts.trbw_blk in Ex.
    destruct (LazyReadback.trbws prho) as [es|]; red_in Ex; [|discriminate].
    destruct (LazyReadback.trbws fs) as [ts|]; red_in Ex; [|discriminate]. injection Ex as <-.
    eapply vcp_cofix_unfold_head; [apply ILRed.spine_mkIApps_head; intros ? ? ?; discriminate|]. intros ? ?; discriminate.
  - rewrite LazyReadbackFacts.trbw_prod in Ex.
    destruct (LazyReadback.trbw vA) as [tA|]; red_in Ex; [|discriminate].
    destruct (LazyReadback.trbw vB) as [tB|]; red_in Ex; [|discriminate].
    destruct tB; try discriminate. injection Ex as <-. reflexivity.
  - rewrite LazyReadbackFacts.trbw_accu in Ex.
    destruct (LazyReadback.trbw_atom a) as [ta|] eqn:Ea; red_in Ex; [|discriminate].
    destruct (LazyReadback.trbws args) as [ts|]; red_in Ex; [|discriminate]. injection Ex as <-.
    destruct a as [g|r|c|na d A b rho|r fp|q c|ci pars pr c brs rho|c]; try discriminate.
    + cbn [LazyReadback.trbw_atom] in Ea. injection Ea as <-.
      eapply vcp_cofix_unfold_head; [apply ILRed.spine_mkIApps_head; intros ? ? ?; discriminate|].
      intros g' E; injection E as <-; exact Hv.
    + cbn [LazyReadback.trbw_atom] in Ea. injection Ea as <-.
      eapply vcp_cofix_unfold_head; [apply ILRed.spine_mkIApps_head; intros ? ? ?; discriminate|]. intros ? ?; discriminate.
    + cbn [LazyReadback.trbw_atom] in Ea.
      destruct (LazyReadback.trbw c) as [tc|]; red_in Ea; [|discriminate]. injection Ea as <-.
      eapply vcp_cofix_unfold_head; [apply ILRed.spine_mkIApps_head; intros ? ? ?; discriminate|]. intros ? ?; discriminate.
    + rewrite LazyReadbackFacts.trbw_aswitch in Ea.
      destruct (LazyReadback.trbw c) as [tc|]; red_in Ea; [|discriminate].
      destruct (LazyReadback.trbws rho) as [es|]; red_in Ea; [|discriminate]. injection Ea as <-.
      eapply vcp_cofix_unfold_head; [apply ILRed.spine_mkIApps_head; intros ? ? ?; discriminate|]. intros ? ?; discriminate.
Qed.

Fixpoint vcofix_possible_none v x {struct v} : vcofix_possible v = false -> LazyReadback.trbw v = Some x ->
  ValueCofix.credex Tc ng x = None.
Proof.
  intros Hv Ex. destruct v as [t rho|f args skip|mfix rho i|[[o p] e] th|r np bt prho fs|na vA vB|a args|];
    cbn [vcofix_possible] in Hv; try discriminate.
  - destruct t; try discriminate. rewrite LazyReadbackFacts.trbw_clos in Ex.
    destruct (LazyReadback.trbws rho) as [es|]; red_in Ex; [|discriminate]. injection Ex as <-. reflexivity.
  - destruct f as [t rho| | | | | | |]; try discriminate. destruct t; try discriminate.
    rewrite LazyReadbackFacts.trbw_pap in Ex.
    destruct (LazyReadback.trbws args) as [ts|]; red_in Ex; [|discriminate]. destruct skip; red_in Ex.
    + rewrite LazyReadbackFacts.trbw_clos in Ex.
      destruct (LazyReadback.trbws rho) as [es|]; red_in Ex; [|discriminate]. injection Ex as <-.
      apply vcp_credex_nonfix; [discriminate|discriminate|reflexivity].
    + destruct (LazyReadback.trbws rho) as [es|]; red_in Ex; [|discriminate].
      destruct (Nat.ltb _ _) eqn:El.
      * apply Nat.ltb_lt in El. destruct (vcp_drop_lams_lam _ _ El) as (na' & A' & b' & Ed). rewrite Ed in Ex.
        injection Ex as <-. reflexivity.
      * rewrite LazyReadbackFacts.trbw_clos in Ex.
        destruct (LazyReadback.trbws rho) as [es'|]; red_in Ex; [|discriminate]. injection Ex as <-.
        apply vcp_credex_nonfix; [discriminate|discriminate|reflexivity].
  - rewrite LazyReadbackFacts.trbw_fix in Ex.
    destruct (LazyReadback.trbws rho) as [es|]; red_in Ex; [|discriminate]. injection Ex as <-. reflexivity.
  - destruct o as [g|]; [|discriminate]. rewrite LazyReadbackFacts.trbw_gthunk in Ex. injection Ex as <-. reflexivity.
  - rewrite LazyReadbackFacts.trbw_blk in Ex.
    destruct (LazyReadback.trbws prho) as [es|]; red_in Ex; [|discriminate].
    destruct (LazyReadback.trbws fs) as [ts|]; red_in Ex; [|discriminate]. injection Ex as <-.
    apply vcp_credex_nonfix; [discriminate|discriminate|reflexivity].
  - rewrite LazyReadbackFacts.trbw_prod in Ex.
    destruct (LazyReadback.trbw vA) as [tA|]; red_in Ex; [|discriminate].
    destruct (LazyReadback.trbw vB) as [tB|]; red_in Ex; [|discriminate].
    destruct tB; try discriminate. injection Ex as <-. reflexivity.
  - rewrite LazyReadbackFacts.trbw_accu in Ex.
    destruct (LazyReadback.trbw_atom a) as [ta|] eqn:Ea; red_in Ex; [|discriminate].
    destruct (LazyReadback.trbws args) as [ts|] eqn:Ets; red_in Ex; [|discriminate]. injection Ex as <-.
    destruct a as [g|r|c|na d A b rho|r fp|q c|ci pars pr c brs rho|c]; try discriminate.
    + cbn [LazyReadback.trbw_atom] in Ea. injection Ea as <-.
      apply vcp_credex_nonfix; [discriminate|discriminate|reflexivity].
    + cbn [LazyReadback.trbw_atom] in Ea. injection Ea as <-.
      apply vcp_credex_nonfix; [discriminate|discriminate|reflexivity].
    + (* stuck fixpoint: [credex] goes to the recursive argument *)
      destruct fp as [|f fargs sk|mfix rho i| | | | |]; try discriminate.
      * destruct f as [| |mfix rho i| | | | |]; try discriminate.
        destruct (vrarg_at mfix i #|fargs|) eqn:Ev; [|discriminate].
        rewrite LazyReadbackFacts.trbw_afix in Ea. red_in Ea.
        destruct (LazyReadback.trbw r) as [tr|] eqn:Er; red_in Ea; [|discriminate].
        rewrite LazyReadbackFacts.trbw_fix in Ea.
        destruct (LazyReadback.trbws rho) as [es|]; red_in Ea; [|discriminate].
        destruct (LazyReadback.trbws fargs) as [tfs|] eqn:Efs; red_in Ea; [|discriminate]. injection Ea as <-.
        destruct (vcp_dsubst_fix es mfix i) as (m' & Em' & _). rewrite Em'.
        change (Iapp (mkIApps (Ifix m' i) tfs) tr) with (mkIApps (mkIApps (Ifix m' i) tfs) [tr]).
        rewrite <- mkIApps_app, <- mkIApps_app. cbn [List.app].
        apply vcp_credex_fix; [|exact (vcofix_possible_none r tr Hv Er)].
        rewrite (LazyReadbackFacts.trbws_length _ _ Efs). exact (vrarg_at_dsubst _ _ _ _ _ Ev Em').
      * destruct (vrarg_at mfix i 0) eqn:Ev; [|discriminate].
        rewrite LazyReadbackFacts.trbw_afix in Ea. red_in Ea.
        destruct (LazyReadback.trbw r) as [tr|] eqn:Er; red_in Ea; [|discriminate].
        rewrite LazyReadbackFacts.trbw_fix in Ea.
        destruct (LazyReadback.trbws rho) as [es|]; red_in Ea; [|discriminate]. injection Ea as <-.
        destruct (vcp_dsubst_fix es mfix i) as (m' & Em' & _). rewrite Em'.
        change (mkIApps (Iapp (Ifix m' i) tr) ts) with (mkIApps (Ifix m' i) ([] ++ tr :: ts)).
        apply vcp_credex_fix; [|exact (vcofix_possible_none r tr Hv Er)].
        exact (vrarg_at_dsubst _ _ _ _ _ Ev Em').
    + (* stuck projection *)
      apply Bool.orb_false_iff in Hv as [Hh Hc].
      cbn [LazyReadback.trbw_atom] in Ea.
      destruct (LazyReadback.trbw c) as [tc|] eqn:Ec; red_in Ea; [|discriminate]. injection Ea as <-.
      apply vcp_credex_nonfix; [discriminate|discriminate|].
      cbn [ValueCofix.credex]. rewrite (vhead_cofix_none c tc Hh Ec), (vcofix_possible_none c tc Hc Ec). reflexivity.
    + (* stuck match *)
      rewrite LazyReadbackFacts.trbw_aswitch in Ea.
      destruct (LazyReadback.trbw c) as [tc|] eqn:Ec; red_in Ea; [|discriminate].
      destruct (LazyReadback.trbws rho) as [es|]; red_in Ea; [|discriminate]. injection Ea as <-.
      apply vcp_credex_nonfix; [discriminate|discriminate|].
      unfold ILDecode.switch_term. cbn [ValueCofix.credex]. rewrite (vcofix_possible_none c tc Hv Ec).
      destruct (ValueCofix.frozen_ci _ _); reflexivity.
Qed.

End CofixTest.

(** ** B. The loop *)

Section Loop.
Import ILLazyMachine.

(** The thunk of a code at the program's fuel (the fuel of its creation,
    as every suspension of the program). *)
Definition vthunkc (P : vprog) (c : IL.il) : tvalue := vsthunk P c.

Lemma vthunkc_eq P c : vthunkc P c = vthunk (vp_fuel P) (vp_P P) c.
Proof. apply vsthunk_eq. Qed.

(** One cofixpoint step on a forced value, by the readback: [None] the
    forcing diverged (fuel), [Some None] no projected cofixpoint at the
    bottom, [Some (Some w')] the next forced value. *)
Definition vstep_rb (P : vprog) (w : tvalue) : option (option tvalue) :=
  match LazyReadback.trbw w with
  | Some x =>
      match credex (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ngi (vp_P P)) x with
      | Some x' => let w' := force_val (vthunkc P x') in if is_bot w' then None else Some (Some w')
      | None => Some None
      end
  | None => Some None
  end.

(** The step: the readback only when the value-level test
    ([vcofix_possible], section B0) cannot rule a projected cofixpoint out
    (WP-V7 fix 2: the readback was the whole run-phase cost). *)
Definition vstep (P : vprog) (w : tvalue) : option (option tvalue) :=
  if vcofix_possible (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ngi (vp_P P)) w then vstep_rb P w else Some None.

Lemma vstep_eq P w : vstep P w = vstep_rb P w.
Proof.
  unfold vstep. destruct (vcofix_possible _ _ w) eqn:Ev; [reflexivity|].
  unfold vstep_rb. destruct (LazyReadback.trbw w) as [x|] eqn:Ex; [|reflexivity].
  rewrite (vcofix_possible_none _ _ w x Ev Ex). reflexivity.
Qed.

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
  let tb := vtbd P #|Γ| in let Tc := LazyFront.lp_tb (vp_P P) in let ng := LazyFront.lp_ngi (vp_P P) in
  let L := vL P #|Γ| in
  (forall l, L l -> l <> LazyFront.Lbad) /\
  (forall m i, L (LazyFront.Latom (LazyFront.ACofix m i)) ->
     GIdx.gidx_to_nat (LazyFront.tb_atom tb (LazyFront.ACofix m i)) < GIdx.gidx_to_nat ng /\
     LazyFront.tb_atom_of Tc (LazyFront.tb_atom tb (LazyFront.ACofix m i)) = LazyFront.ACofix m i /\
     LazyFront.tb_atom Tc (LazyFront.ACofix m i) = LazyFront.tb_atom tb (LazyFront.ACofix m i)) /\
  (forall a, L (LazyFront.Latom a) -> (forall m i, a <> LazyFront.ACofix m i) -> GIdx.gidx_to_nat (LazyFront.tb_atom tb a) < GIdx.gidx_to_nat ng ->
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
    unfold tb. rewrite E1. unfold ng. rewrite (LazyFront.lp_ngi_eq (vp_P P)), GIdx.gidx_to_of. auto.
  - intros a Hl Hn Hg m i E. pose proof (Hinv _ Hl) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
    set (g := LazyFront.tb_atom (vtbd P #|Γ|) a) in *.
    assert (Hat : LazyFront.tb_atom_of (vtbd P #|Γ|) g =
                  match LazyFront.tb_atom_of Tc g with LazyFront.AHyp j => LazyFront.AHyp (j + (#|Γ| - #|vp_ctx P|)) | b => b end).
    { assert (Hlt : GIdx.gidx_ltb g (LazyFront.lp_ngi (vp_P P)) = true) by (rewrite GIdx.gidx_ltb_spec; apply Nat.ltb_lt; exact Hg).
      unfold vtbd, ValueDepth.tb_at. cbn [LazyFront.tb_atom_of]. rewrite Hlt. reflexivity. }
    change (LazyFront.tb_atom_of Tc g = LazyFront.ACofix m i) in E. rewrite E in Hat. rewrite Hat in Hi. exact (Hn m i (eq_sym Hi)).
  - intros i fr Hl. pose proof (Hinv _ Hl) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
    change (LazyFront.tb_ind_of Tc (LazyFront.tb_ind tb i fr) = (i, fr)) in Hi. rewrite Hi. reflexivity.
Qed.


Local Abbreviation canon P Γ t := (canon (decls := declarations) (vtbd P #|Γ|) (trans t)).

(** A held forced value's readback is the code of a typed reduct of its
    witness, held too and convertible to the held term. *)
Lemma held_readback P Γ w u A : typing Σ Γ u A -> holds P Γ w u ->
  ∥ ∑ u0 x, (LazyReadback.trbw w = Some x) × (x = canon P Γ u0) × holds P Γ w u0 ×
     cumulSpec0 typing Σ Γ Conv u u0 A × typing Σ Γ u0 A ×
     Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u0)) ∥.
Proof.
  intros hu Hh. pose proof HS as (wfΣ & hInj & translated).
  destruct (holds_unpack HS Hh) as (Hc & Hw & [(r & B & [Hd HL] & hr & cru)] & _).
  pose proof (typing_wf_local hu) as wΓ.
  destruct (inst_at HS P Γ Hc wΓ) as [FO Emr].
  destruct (LazyEngineProofs.trbw_total _ _ _ _ _ _ Hw) as [x Hx].
  destruct (LazyReadbackFacts.trbw_sound _ _ _ _ _ w _ x Hw Hd Hx) as [HR _]. rewrite Emr in HR.
  destruct (canon_ired_a wfΣ hInj translated Γ _ _ _ _ _ _ FO hr HL HR) as [[u0 [-> [ru0 [hu0 HLu0]]]]].
  pose proof (fst (reds_cumul wfΣ hInj hr ru0)) as cru0.
  pose proof (conv_at wfΣ Γ hu cru cru0) as c.
  constructor. exists u0, (canon P Γ u0). split; [exact Hx|]. split; [reflexivity|]. split.
  - apply holds_pack; [exact Hc|exact wΓ|exact Hw| |].
    + constructor. exists r, B. split; [split; assumption|]. split; [exact hr|exact ru0].
    + unfold vdec, vdecode. rewrite Hx. f_equal. exact (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hu0 HLu0).
  - split; [exact c|]. split; [exact (snd (cumul_typing wfΣ _ _ _ _ _ c))|exact HLu0].
Qed.

Lemma env_ok_at P Γ : vctx_ok declarations P Γ -> wf_local Σ Γ -> LazyFrontEnv.env_ok declarations.
Proof.
  intros (Ed & Er & Γ0 & Δ & -> & Ec & _) wΓ. pose proof HS as (wfΣ & _ & translated).
  exact (f_HE wfΣ translated Γ0 (wf_local_app_l _ _ _ wΓ)).
Qed.

Lemma typed_frag P Γ u A : vctx_ok declarations P Γ -> typing Σ Γ u A ->
  LazyReflect.rfrag declarations (trans u) = true /\ LazyFrontTotal.fixok_at lvl declarations (trans u) = true.
Proof.
  intros Hc hu. pose proof HS as (wfΣ & _ & translated).
  pose proof (pfrag_of' wfΣ translated hu) as pf. split; [exact (LazyFrontOk.pfrag_rfrag _ _ pf)|].
  exact (proj2 (LazyFrontEnv.syn_clean _ (env_ok_at P Γ Hc (typing_wf_local hu)) lvl (trans u) 0
    (LazyFrontOk.pfrag_tsyn _ _ pf) (LazyFrontEnv.below_top declarations (trans u)))).
Qed.

Lemma credex_canon P Γ u A : vctx_ok declarations P Γ -> typing Σ Γ u A ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u)) ->
  credex (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ngi (vp_P P)) (canon P Γ u) =
  option_map (LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy 0) (tcredex declarations (trans u)).
Proof.
  intros Hc hu HL. destruct (tables_facts P Γ Hc (typing_wf_local hu)) as (HB & HA1 & HA2 & HI).
  destruct (typed_frag P Γ u A Hc hu) as [Hr Hf].
  exact (credex_ts declarations (vtbd P #|Γ|) _ _ lvl _ HB HA1 HA2 HI (trans u) Hr Hf HL).
Qed.

(** At the exit: the held term exposes its head ([whnf_s], no projected
    cofixpoint at the bottom). *)
Lemma vstep_exit P Γ w u A : typing Σ Γ u A -> holds P Γ w u -> ILLazyInv.is_thunk w = false ->
  vstep P w = Some None ->
  ∥ ∑ u0, holds P Γ w u0 × cumulSpec0 typing Σ Γ Conv u u0 A ×
     (EngineSpec.whnf_s Σ Γ u0 × (vcofix_head Σ Γ u0 -> False)) ∥.
Proof.
  intros hu Hh Hnt Es. pose proof HS as (wfΣ & hInj & translated).
  destruct (held_readback P Γ w u A hu Hh) as [(u0 & x & Hx & -> & Hh0 & c & hu0 & HL0)].
  pose proof (holds_ctx (Σ := Σ) (declarations := declarations) P Γ w u Hh) as Hc. destruct (inst_at HS P Γ Hc (typing_wf_local hu)) as [FO Emr].
  rewrite vstep_eq in Es; unfold vstep_rb in Es. rewrite Hx in Es. rewrite (credex_canon P Γ u0 A Hc hu0 HL0) in Es.
  destruct (tcredex declarations (trans u0)) eqn:Et; cbn [option_map] in Es.
  - destruct (ILLazyMachine.is_bot _); discriminate.
  - destruct (holds_unpack HS Hh0) as (_ & Hw & _).
    destruct (canon_whnf wfΣ hInj translated Γ _ _ _ _ _ _ _ FO Emr hu0 HL0 Hw Hnt Hx) as [Hnf].
    constructor. exists u0. split; [exact Hh0|]. split; [exact c|]. split; [exact Hnf|].
    intros ch. exact (cofix_head_fires wfΣ hInj translated Γ u0 A hu0 ch Et).
Qed.

(** The strict code of a typed term is scoped. *)
Lemma canon_scoped P Γ u A : vctx_ok declarations P Γ -> typing Σ Γ u A ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u)) ->
  IL.iclosed 0 (canon P Γ u) = true /\ IL.ifix_ok (canon P Γ u) = true.
Proof.
  intros Hc hu HL. destruct (tables_facts P Γ Hc (typing_wf_local hu)) as (HB & _).
  destruct (typed_frag P Γ u A Hc hu) as [_ Hf].
  refine (let H := LazyFrontTotal.code_ok declarations (vtbd P #|Γ|) (fun _ => True) lvl LazyFront.strict_policy (trans u) 0 _ Hf in
          conj (proj1 H) (proj1 (proj2 H))).
  apply Forall_forall. intros l Hl. pose proof (proj1 (Forall_forall _ _) HL l Hl) as Hl'.
  destruct l; cbn; auto.
Qed.

(** The forcing of the thunk of a typed term's code holds a reduct. *)
Lemma thunk_holds P Γ u A w' : vctx_ok declarations P Γ -> typing Σ Γ u A ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u)) ->
  ILLazyMachine.force_val (vthunkc P (canon P Γ u)) = w' -> ILLazyMachine.is_bot w' = false ->
  ILLazyInv.is_thunk w' = false /\ ∥ ∑ u2, holds P Γ w' u2 × cumulSpec0 typing Σ Γ Conv u u2 A ∥.
Proof.
  intros Hc hu HL Ew Hb. pose proof HS as (wfΣ & hInj & translated).
  destruct (canon_scoped P Γ u A Hc hu HL) as [Hcl Hfx].
  pose proof Hc as (Ed & Er & _). rewrite Ed in Er.
  destruct (inst_at HS P Γ Hc (typing_wf_local hu)) as [FO Emr].
  rewrite vthunkc_eq in Ew; unfold vthunk in Ew. cbn [ILLazyMachine.force_val] in Ew. rewrite Thunk.Thunk.force_delay in Ew. subst w'.
  pose proof (ILLazySound.is_bot_false _ Hb) as Hne.
  destruct (ILLazySound.whnf_sound _ _ _ _ _ (fun t u h => h) _ _ _ [] (LazyEngineProofs.link_ok (vp_P P)
              (LazyFrontFacts.fo_gcode_ok _ _ _ _ (f_FF P Er)) (vp_fuel P)) (Forall_nil _) Hcl Hfx Hne)
    as (Hw & Hnt & Hdw).
  split; [exact (LazyEngineProofs.not_thunk _ Hnt)|].
  destruct (Hdw [] ILLazyDecode.tds_nil) as (U & HdU & HR).
  replace (ILDecode.dsubst [] 0 (canon P Γ u)) with (canon P Γ u) in HR
    by (unfold ILDecode.dsubst; rewrite IL.isubst_nil; symmetry; exact (canon_strip (decls := declarations) (vtbd P #|Γ|) LazyFront.strict_policy (trans u))).
  rewrite Emr in HR.
  destruct (holds_of_ired HS Hc hu HL Hw HdU HR) as [(u2 & Hh2 & _ & c)].
  constructor. exists u2. split; [exact Hh2|exact c].
Qed.

(** A step: the next forced value holds a term convertible to the held one. *)
Lemma vstep_next P Γ w u A w' : typing Σ Γ u A -> holds P Γ w u ->
  vstep P w = Some (Some w') ->
  ILLazyInv.is_thunk w' = false /\ ∥ ∑ u2, holds P Γ w' u2 × cumulSpec0 typing Σ Γ Conv u u2 A ∥.
Proof.
  intros hu Hh Es. pose proof HS as (wfΣ & hInj & translated).
  destruct (held_readback P Γ w u A hu Hh) as [(u0 & x & Hx & -> & Hh0 & c & hu0 & HL0)].
  pose proof (holds_ctx (Σ := Σ) (declarations := declarations) P Γ w u Hh) as Hc.
  rewrite vstep_eq in Es; unfold vstep_rb in Es. rewrite Hx in Es. rewrite (credex_canon P Γ u0 A Hc hu0 HL0) in Es.
  destruct (tcredex declarations (trans u0)) as [T1|] eqn:Et; cbn [option_map] in Es; [|discriminate].
  pose proof (tcredex_red1t declarations (trans_local Γ) _ _ Et) as step.
  destruct (red1t_origin wfΣ hInj translated hu0 step) as (u1 & Eu1 & r1 & hu1).
  assert (HL1 : Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u1))).
  { rewrite Eu1. exact (tcredex_leaves declarations lvl _ _ _ HL0 Et). }
  assert (Ecode : LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy 0 T1 = canon P Γ u1)
    by (rewrite <- Eu1; reflexivity).
  rewrite Ecode in Es.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val (vthunkc P (canon P Γ u1)))) eqn:Eb; [discriminate|].
  injection Es as <-.
  destruct (thunk_holds P Γ u1 A _ Hc hu1 HL1 eq_refl Eb) as [Hnt [(u2 & Hh2 & c2)]].
  split; [exact Hnt|]. constructor. exists u2. split; [exact Hh2|].
  pose proof (red1a_cumul wfΣ hInj Γ u0 u1 A hu0 r1) as c1.
  pose proof (wf_local_closed_context (typing_wf_local hu)) as cl.
  exact (cumul_Trans typing Σ Γ Conv _ _ _ A cl c (cumul_Trans typing Σ Γ Conv _ _ _ A cl c1 c2)).
Qed.

Lemma held_typed P Γ v t : holds P Γ v t -> ∥ ∑ B, typing Σ Γ t B ∥.
Proof.
  intros Hh. pose proof HS as (wfΣ & hInj & _).
  destruct Hh as [_ [_ [[Hr] _]]]. destruct (rep_c_conv wfΣ hInj Hr) as (r & B & _ & _ & c).
  constructor. exists B. exact (snd (cumul_typing wfΣ _ _ _ _ _ c)).
Qed.

Lemma held_twf P Γ v t : holds P Γ v t ->
  ILLazyInv.twf (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (LazyFront.lp_F (vp_P P))) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) v.
Proof. intros [_ [Hw _]]. exact Hw. Qed.

Lemma vloop_holds P Γ t A : forall k w u v',
  typing Σ Γ t A -> holds P Γ w u -> ILLazyInv.is_thunk w = false -> cumulSpec0 typing Σ Γ Conv t u A ->
  vloop k P w = Some v' ->
  ILLazyInv.is_thunk v' = false /\
  ∥ ∑ u', holds P Γ v' u' × cumulSpec0 typing Σ Γ Conv t u' A ×
      (EngineSpec.whnf_s Σ Γ u' × (vcofix_head Σ Γ u' -> False)) ∥.
Proof.
  pose proof HS as (wfΣ & hInj & _).
  induction k as [|k IH]; intros w u v' ht Hh Hnt c E; [discriminate|].
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c)) as hu.
  pose proof (wf_local_closed_context (typing_wf_local ht)) as cl.
  cbn [vloop] in E. destruct (vstep P w) as [[w'|]|] eqn:Es; [|injection E as <-|discriminate].
  - destruct (vstep_next P Γ w u A w' hu Hh Es) as [Hnt' [(u2 & Hh2 & c2)]].
    exact (IH w' u2 v' ht Hh2 Hnt' (cumul_Trans typing Σ Γ Conv _ _ _ A cl c c2) E).
  - split; [exact Hnt|].
    destruct (vstep_exit P Γ w u A hu Hh Hnt Es) as [(u0 & Hh0 & c0 & hx)].
    constructor. exists u0. split; [exact Hh0|]. split; [exact (cumul_Trans typing Σ Γ Conv _ _ _ A cl c c0)|exact hx].
Qed.

(** **VL1 for the instance's [whnf].** *)
Theorem whnfc_holds : forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc n P v = Some v' ->
  ILLazyInv.is_thunk v' = false /\
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A ×
      (EngineSpec.whnf_s Σ Γ u × (vcofix_head Σ Γ u -> False)) ∥.
Proof.
  intros n P Γ t A v v' ht Hh E. unfold vwhnfc in E.
  destruct (vwhnf' n P v) as [w|] eqn:Ew; [|discriminate].
  destruct (whnf_holds HS n P Γ t A v w ht Hh Ew) as [(u & Hh1 & c & _)].
  pose proof (ValueView.whnf_fixed_not_thunk (whnf_idem P Γ t n v w Hh Ew)) as Hnt.
  exact (vloop_holds P Γ t A (S n) w u v' ht Hh1 Hnt c E).
Qed.

Theorem whnfc_idem : forall P Γ t n v v', holds P Γ v t -> vwhnfc n P v = Some v' -> vwhnfc n P v' = Some v'.
Proof.
  intros P Γ t n v v' Hh E. destruct (held_typed P Γ v t Hh) as [[B ht]].
  destruct (whnfc_holds n P Γ t B v v' ht Hh E) as [Hnt [(u & Hh' & _)]].
  unfold vwhnfc in E |- *. destruct (vwhnf' n P v) as [w|]; [|discriminate].
  pose proof (vloop_exit _ _ _ _ E) as Ex.
  assert (Ef : vwhnf' n P v' = Some v').
  { unfold vwhnf', vwhnf. pose proof (held_twf P Γ v' u Hh') as Hw.
    destruct v'; cbn in Hnt |- *; try discriminate; try reflexivity. exfalso. exact (ILLazyInv.twf_not_bot _ _ _ _ _ Hw). }
  rewrite Ef. cbn [vloop]. rewrite Ex. reflexivity.
Qed.

End Holds.

(** Fuel: the forcing does not read [n] and the loop's values do not
    depend on it (every suspension runs at the program's fuel), so a
    bigger [n] gives the same value. *)
Theorem whnfc_mono_eq n n' P v v' : n <= n' -> vwhnfc n P v = Some v' -> vwhnfc n' P v = Some v'.
Proof.
  intros Hn. unfold vwhnfc, vwhnf', vwhnf. cbv zeta. destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)); [intros E; discriminate|].
  apply vloop_mono. lia.
Qed.

(** v6.10's [whnf_fix]: a fixed point at one fuel is the answer at every
    fuel that answers. *)
Theorem whnfc_fix : forall n m P v v', vwhnfc m P v = Some v -> vwhnfc n P v = Some v' -> v' = v.
Proof.
  intros n m P v v' Em En. destruct (Nat.le_ge_cases m n) as [H|H].
  - rewrite (whnfc_mono_eq m n P v v H Em) in En. congruence.
  - rewrite (whnfc_mono_eq n m P v v' H En) in Em. congruence.
Qed.

Theorem whnfc_mono : forall n n' P d v v' u,
  n <= n' -> vwhnfc n P v = Some v' -> vdec P d v' = Some u ->
  exists v'', vwhnfc n' P v = Some v'' /\ vdec P d v'' = Some u.
Proof. intros n n' P d v v' u Hn E Ed. exists v'. split; [exact (whnfc_mono_eq n n' P v v' Hn E)|exact Ed]. Qed.

(** ** D. A [whnf_s] term has no δ-redex at the bottom (v6.7 [flex_head]) *)

(** The spec's [flex_head] (v6.7: relevant cases, relevant recursive
    arguments), constructor for constructor. *)
Inductive vflex7 {cf : checker_flags} (Σ : global_env_ext) (Γ : context) : term -> Type :=
| vf_const c u decl body :
    declared_constant Σ c decl -> decl.(cst_body) = Some body -> vflex7 Σ Γ (tConst c u)
| vf_rel i decl body :
    nth_error Γ i = Some decl -> decl.(decl_body) = Some body -> vflex7 Σ Γ (tRel i)
| vf_app na sA sB A B f a : vflex7 Σ Γ f -> vflex7 Σ Γ (tApp na sA sB A B f a)
| vf_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    vflex7 Σ Γ c -> vflex7 Σ Γ (tCase ci p c brs)
| vf_proj p u pars s c : vflex7 Σ Γ c -> vflex7 Σ Γ (tProj p u pars s c)
| vf_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    vflex7 Σ Γ arg.(aa_arg) -> vflex7 Σ Γ (mkApps (tFix mfix idx) args).

Section Flex.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma mkApps_head_neq h l x : isApp h = false -> isApp x = false -> h <> x -> mkApps h l <> x.
Proof.
  intros Hh Hx Hn E. destruct l as [|a l] using rev_ind; [cbn in E; exact (Hn E)|].
  rewrite mkApps_app in E. cbn in E. subst x. discriminate.
Qed.

Ltac mkneq := match goal with
  | H : mkApps ?h ?l = ?x |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) H)
  | H : ?x = mkApps ?h ?l |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) (eq_sym H))
  end.

Lemma mkApps_fix_app m i args na sA sB A B f a :
  mkApps (tFix m i) args = tApp na sA sB A B f a ->
  ∑ args' x, (args = args' ++ [x]) × (f = mkApps (tFix m i) args') × (x.(aa_arg) = a).
Proof.
  intros E. destruct args as [|x args'] using rev_ind; [discriminate|]. clear IHargs'.
  rewrite mkApps_app in E. cbn in E. injection E as _ _ _ _ _ <- <-. exists args', x. auto.
Qed.

Lemma flex_cofix Γ m i : forall l, vflex7 Σ Γ (mkApps (tCoFix m i) l) -> False.
Proof.
  intros l H. remember (mkApps (tCoFix m i) l) as t eqn:Et. induction H in l, Et |- *.
  - mkneq.
  - mkneq.
  - destruct l as [|x l] using rev_ind; [discriminate|]. clear IHl. rewrite mkApps_app in Et. cbn in Et.
    injection Et as _ _ _ _ _ -> _. exact (IHvflex7 l eq_refl).
  - mkneq.
  - mkneq.
  - destruct (mkApps_eq_inj Et eq_refl eq_refl) as [E _]. discriminate.
Qed.

Lemma nth_error_app_lt {X} (l l' : list X) k : k < #|l| -> nth_error (l ++ l') k = nth_error l k.
Proof. intros H. apply nth_error_app1. exact H. Qed.

(** The prefix of a blocked fixpoint application is neutral. *)
Lemma whne_fix_prefix Γ m i args' x narg fn :
  unfold_fix m i = Some (narg, fn) ->
  ((nth_error (map aa_arg (args' ++ [x])) narg = None) +
   (∑ a, (nth_error (map aa_arg (args' ++ [x])) narg = Some a) × EngineSpec.whne_s Σ Γ a) +
   (∑ a, (nth_error (args' ++ [x]) narg = Some a) × isSortRel a.(aa_sdom) Irrelevant)) ->
  EngineSpec.whne_s Σ Γ (mkApps (tFix m i) args').
Proof.
  intros Eu H. destruct (lt_dec narg #|args'|) as [Hl|Hl].
  - destruct H as [[H|(a & Ha & Hw)]|(a & Ha & Hr)].
    + exfalso. rewrite map_app, nth_error_app_lt in H by (rewrite length_map; exact Hl).
      apply nth_error_None in H. rewrite length_map in H. lia.
    + rewrite map_app, nth_error_app_lt in Ha by (rewrite length_map; exact Hl).
      exact (EngineSpec.ws_fix_stuck Σ Γ m i args' narg fn a Eu Ha Hw).
    + rewrite nth_error_app_lt in Ha by exact Hl. exact (EngineSpec.ws_fix_irrel Σ Γ m i args' narg fn a Eu Ha Hr).
  - apply (EngineSpec.ws_fix_short Σ Γ m i args' narg fn Eu). apply nth_error_None. rewrite length_map. lia.
Qed.

Ltac fixeq := match goal with Ex : mkApps (tFix _ _) _ = mkApps (tFix _ _) _ |- _ =>
  destruct (mkApps_eq_inj Ex eq_refl eq_refl) as [Eh Ea]; injection Eh as Em Ei; subst end;
  match goal with U1 : unfold_fix ?m ?i = Some _, U2 : unfold_fix ?m ?i = Some _ |- _ =>
    rewrite U1 in U2; injection U2 as ? ?; subst end.

Theorem flex_whne Γ t : vflex7 Σ Γ t -> EngineSpec.whne_s Σ Γ t -> False.
Proof.
  intros H. induction H; intros ne.
  - (* const *) remember (tConst c u) as x eqn:Ex. destruct ne; try discriminate;
      try mkneq.
    injection Ex as -> ->.     match goal with D1 : declared_constant _ ?c ?d1, D2 : declared_constant _ ?c ?d2 |- _ =>
      assert (d1 = d2) by exact (declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) D1)
                                  (declared_constant_to_gen (wfΣ := wfΣ) D2)); subst; congruence end.
  - (* rel *) remember (tRel i) as x eqn:Ex. destruct ne; try discriminate;
      try mkneq.
    injection Ex as ->. match goal with H1 : nth_error Γ ?i = Some _, H2 : option_map _ (nth_error Γ ?i) = _ |- _ =>
      rewrite H1 in H2; cbn in H2; congruence end.
  - (* app *) remember (tApp na sA sB A B f a) as x eqn:Ex. destruct ne; try discriminate.
    + injection Ex as _ _ _ _ _ -> _. exact (IHvflex7 ne).
    + destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & x & -> & -> & _).
      apply IHvflex7. apply (whne_fix_prefix Γ mfix idx args' x narg fn e). left; left; exact e0.
    + destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & x & -> & -> & _).
      apply IHvflex7. apply (whne_fix_prefix Γ mfix idx args' x narg fn e). left; right; exists a0; split; assumption.
    + destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & x & -> & -> & _).
      apply IHvflex7. apply (whne_fix_prefix Γ mfix idx args' x narg fn e). right; exists a0; split; assumption.
  - (* case *) remember (tCase ci p c brs) as x eqn:Ex. destruct ne; try discriminate;
      try mkneq.
    + injection Ex as -> -> -> ->. exact (IHvflex7 ne).
    + injection Ex as -> -> -> ->.
      match goal with D1 : declared_inductive _ ?i ?m1 ?d1, D2 : declared_inductive _ ?i ?m2 ?d2 |- _ =>
        destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) D1) (declared_inductive_to_gen (wfΣ := wfΣ) D2))
          as [_ ->]; congruence end.
  - (* proj *) remember (tProj p u pars s c) as x eqn:Ex. destruct ne; try discriminate;
      try mkneq.
    + injection Ex as -> -> -> -> ->. exact (IHvflex7 ne).
    + injection Ex; intros; subst. match goal with Hf : vflex7 _ _ _ |- _ => exact (flex_cofix Γ _ _ _ Hf) end.
  - (* fix *) remember (mkApps (tFix mfix idx) args) as x eqn:Ex. destruct ne.
    all: try mkneq.
    + (* app *) symmetry in Ex. destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & x & -> & -> & _).
      match goal with E : isFixApp _ = false |- _ => unfold isFixApp in E; rewrite head_mkApps in E; discriminate end.
        + (* undef *) destruct args as [|y args] using rev_ind; [cbn in Ex; injection Ex as -> ->; congruence|].
      rewrite mkApps_app in Ex. discriminate.
    + fixeq. match goal with N1 : nth_error ?l ?k = Some _, N2 : nth_error (map aa_arg ?l) ?k = None |- _ =>
        rewrite nth_error_map, N1 in N2; discriminate end.
    + fixeq. match goal with N1 : nth_error ?l ?k = Some _, N2 : nth_error (map aa_arg ?l) ?k = Some _ |- _ =>
        rewrite nth_error_map, N1 in N2; injection N2 as <- end. exact (IHvflex7 ne).
    + fixeq. match goal with N1 : nth_error ?l ?k = Some ?a1, N2 : nth_error ?l ?k = Some ?a2 |- _ =>
        rewrite N1 in N2; injection N2 as <- end. congruence.
Qed.

Lemma flex_shape Γ t : vflex7 Σ Γ t ->
  match t with tConst _ _ | tRel _ | tApp _ _ _ _ _ _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ => True | _ => False end.
Proof.
  intros H. destruct H; try exact I.
  destruct args as [|y args] using rev_ind; [destruct narg; discriminate|]. rewrite mkApps_app. exact I.
Qed.

Theorem flex_whnf Γ t : vflex7 Σ Γ t -> EngineSpec.whnf_s Σ Γ t -> False.
Proof.
  intros H nf. destruct nf.
  - exact (flex_whne Γ t H w).
  - exact (flex_shape Γ _ H).
  - exact (flex_shape Γ _ H).
  - exact (flex_shape Γ _ H).
  - exact (flex_shape Γ _ H).
  - exact (flex_shape Γ _ H).
  - exact (flex_cofix Γ _ _ [] H).
  - exact (flex_cofix Γ _ _ _ H).
Qed.

End Flex.

(** ** E. [unfold1] of the eager instance

    The instance's values are built at δ on (WP-B1's lazy flags: every
    atom with a body is unfolded by the machine), and [vwhnfc] fires the
    cofixpoint steps, so a held weak head has nothing left for [unfold1]:
    it always declines ([EagerValueM]).  Its clauses: [unfold1_holds] and
    [unfold1_mono] are immediate; [unfold1_rigid] is [whnfc_holds] +
    M-e ([whnf_s_erasure]: the held term and the answer's term have one
    erasure) + [flex_whnf]; [unfold1_progress]'s premise is contradictory
    by the same argument. *)

Definition vunfold1c (n : nat) (P : vprog) (v : ILLazyMachine.tvalue) : option (option ILLazyMachine.tvalue) := Some None.

Section Unfold.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).

Theorem unfold1c_holds : forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t -> vunfold1c n P v = Some (Some v') ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A ×
      ((EngineSpec.whnf_s Σ Γ u + vflex7 Σ Γ u) × (vcofix_head Σ Γ u -> False)) ∥.
Proof. intros n P Γ t A v v' _ _ E. discriminate. Qed.

Lemma held_whnf_s n P Γ t A v : typing Σ Γ t A -> holds P Γ v t -> vwhnfc n P v = Some v ->
  ∥ EngineSpec.whnf_s Σ Γ t ∥.
Proof.
  intros ht Hh E. pose proof HS as (wfΣ & hInj & translated).
  destruct (whnfc_holds HS n P Γ t A v v ht Hh E) as [_ [(u & Hu & c & Hnf & _)]].
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c)) as hu.
  assert (Et : trans t = trans u).
  { pose proof (holds_means (Σ := Σ) (declarations := declarations) P Γ v t Hh) as E1.
    pose proof (holds_means (Σ := Σ) (declarations := declarations) P Γ v u Hu) as E2.
    rewrite E1 in E2. congruence. }
  constructor. exact (whnf_s_erasure wfΣ hInj translated ht hu Et Hnf).
Qed.

Theorem unfold1c_rigid : forall n P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc n P v = Some v -> vunfold1c n P v = Some None ->
  ∥ EngineSpec.whnf_s Σ Γ t × (vflex7 Σ Γ t -> False) ∥.
Proof.
  intros n P Γ t A v ht Hh E _. pose proof HS as (wfΣ & _ & _).
  destruct (held_whnf_s n P Γ t A v ht Hh E) as [Hnf]. constructor. split; [exact Hnf|].
  intros Hf. exact (flex_whnf wfΣ Γ t Hf Hnf).
Qed.

(** v6.10: the whnf premise at an independent fuel [m]. *)
Theorem unfold1c_rigid_m : forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc m P v = Some v -> vunfold1c n P v = Some None ->
  ∥ EngineSpec.whnf_s Σ Γ t × (vflex7 Σ Γ t -> False) ∥.
Proof. intros n m P Γ t A v ht Hh E _. exact (unfold1c_rigid m P Γ t A v ht Hh E eq_refl). Qed.

Theorem unfold1c_progress : forall P Γ t A v n,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc n P v = Some v -> vflex7 Σ Γ t ->
  exists n' v', vunfold1c n' P v = Some (Some v').
Proof.
  intros P Γ t A v n ht Hh E Hf. pose proof HS as (wfΣ & _ & _).
  destruct (held_whnf_s n P Γ t A v ht Hh E) as [Hnf]. exfalso. exact (flex_whnf wfΣ Γ t Hf Hnf).
Qed.

End Unfold.

Theorem unfold1c_mono : forall (dec : nat -> ILLazyMachine.tvalue -> option Ast.term) n n' P (d : nat) v r,
  n <= n' -> vunfold1c n P v = Some r ->
  exists r', vunfold1c n' P v = Some r' /\
    match r, r' with
    | None, None => True
    | Some v', Some v'' => forall u, dec d v' = Some u -> dec d v'' = Some u
    | _, _ => False
    end.
Proof. intros dec n n' P d v r _ E. injection E as <-. exists None. split; [reflexivity|exact I]. Qed.

(** ** F. [view_means] at the instance's [whnf] *)

Section ViewMeans.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).

(** A held fixed point of [vwhnfc] is a fixed point of the forcing. *)
Lemma vwhnfc_fixed n P Γ t v : vholds Σ declarations P Γ v t -> vwhnfc n P v = Some v -> vwhnf' n P v = Some v.
Proof.
  intros Hh E. destruct (held_typed HS P Γ v t Hh) as [[B ht]].
  destruct (whnfc_holds HS n P Γ t B v v ht Hh E) as [Hnt _].
  unfold vwhnf', vwhnf. pose proof (held_twf P Γ v t Hh) as Hw.
  destruct v; cbn in Hnt |- *; try discriminate; try reflexivity.
  all: exfalso; exact (ILLazyInv.twf_not_bot _ _ _ _ _ Hw).
Qed.

Theorem view_means_c : forall n P Γ t v h K,
  vholds Σ declarations P Γ v t -> vwhnfc n P v = Some v -> ValueView.vview P v = (h, K) ->
  exists x, ValueView.xdecode_head (vdec P) #|Γ| h = Some x /\ ValueView.xdecode_frames (vdec P) #|Γ| K x = Some (trans t).
Proof.
  intros n P Γ t v h K Hh E Hv. exact (ValueView.view_means_env HS n P Γ t v h K Hh (vwhnfc_fixed n P Γ t v Hh E) Hv).
Qed.

End ViewMeans.
