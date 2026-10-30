(* Distributed under the terms of the MIT license. *)
(** * ValueTreeGoodViewWit.v — urp-u7vw: the exact-witness part of [H_view] at [wit := gwit]
    ([ValueTreeGoodView.gview_wit true]).  Gate [lazy/gates/WP-urp-u7vw.md].

    STOP: the λ head's body closure.  The view of a λ-closure [w = Tclos (Ilam na A b) rho] is
    [(HLambda na vA w, [])]: the body closure is [w] itself.  [grho_lambda] (and the Iface's
    [rho_lambda]) asks [gclos_wit Γ [vass na sA A0] w b0] of the body [b0] of the viewed λ.
    When [b] is again a λ (a curried λ, e.g. [fun x y => x]), [w] applied to ONE argument is
    the partial application [Tpap w [x] false] ([ILLazyMachine.bind_nest]'s [nil] case), whose
    decoding is the β-REDEX ([td_pap]); but [gclos_wit] asks it to witness a reduct of the
    CONTRACTUM [b0{0 := t}] (resp. of [b0] for the fresh argument), a λ — and no partial
    application is an exact witness of a λ ([ValueTreeGoodView.pap_not_lam]).  Hence
    [gview_wit fg] (any flag) and the Iface's [view_wit] (the same [rho_lambda]/[clos_wit])
    fail at every witnessed curried λ-closure ([gview_wit_curried_false],
    [H_view_gR_curried_false]).

    §3 (urp-u7v5, gate [lazy/gates/WP-urp-u7v5.md]) STOP: the CURRENT [H_view_spec] (LAZY_URP_NOFUEL
    §2.10.2) is false at a [whnf] answer that is a local thunk ([H_view_spec_thunk_false],
    [H_view_spec_false]): [H_view_spec] has no premise on the [whnf] INPUT, and [whnf] of a nested
    thunk answers the inner thunk, whose view is [vdummy]. *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateConversion.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyTerm Thunk.
From MetaRocq.Lazy Require Import PartialLazy ValueCall VGTree ValueDriverTree ValueTreeEngine ValueSpec ValueOrigin
  VGInstance VGReduct VGReductPlug.
From MetaRocq.Lazy Require PartialLazyFuel ValueTreeOps ValueTreeVerdict ValueTreeDomain ValueTreeGood ValueTreeGoodOps
  ValueTreeOpsDomain ValueTreeGoodPlug VGView VGDecl VGInject VGViewHolds EngineSpec LazyFront VGOps VGPlugHolds
  ValueTyped ValueTypedSubst ValueTypedViewInv.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require Import ValueRep.
From MetaRocq.Lazy Require OriginTyped.
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping.

Set Default Goal Selector "!".
From MetaRocq.Lazy Require ValueTreeGoodView Red1aSpine VGClosHolds ValueTreeMeasure ValueTreeCore VGTree ValueWhnf LazyReadbackFacts.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.

Set Default Goal Selector "!".
Import ListNotations.

(** ** 1. The machine: a curried λ-closure applied to one argument is a partial application *)

Lemma apply_curried F mr n G na A na2 A2 b rho x : ILRed.f_beta F = true ->
  ILLazyMachine.apply F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (S (S (S (S n)))) G (ILLazyMachine.Tclos (IL.Ilam na A (IL.Ilam na2 A2 b)) rho) [x] =
  ILLazyMachine.Tpap (ILLazyMachine.Tclos (IL.Ilam na A (IL.Ilam na2 A2 b)) rho) [x] false.
Proof. intros Hb. rewrite ILLazyMachine.M.apply_S, ILLazyMachine.M.grab_S, Hb, ILLazyMachine.M.bind_nest_S. cbv beta iota. rewrite ILLazyMachine.M.bind_nest_S. reflexivity. Qed.

(** ** 2. The λ head's body closure: false at a curried λ *)

Section Curried.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Variable Q : vprog.
Local Abbreviation P := (strip_lazy Q).
Local Abbreviation wit := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation G := (graph ebody).
Import ILLazyMachine.

(** A curried λ-closure is no [gclos_wit] of the body of a λ: its application to the fresh
    level of the binder is the partial application, which witnesses no reduct of a λ. *)
Lemma gclos_wit_curried_false Γ na0 sA0 A0 b0 na A na2 A2 b rho :
  vctx_ok declarations Q Γ ->
  (exists na2' sA2 sB2 A2' B2 b', b0 = tLambda na2' sA2 sB2 A2' B2 b') ->
  wf_local Σ (Γ ,,, [vass na0 sA0 A0]) -> (exists B, ∥ typing Σ (Γ ,,, [vass na0 sA0 A0]) b0 B ∥) ->
  ~ ValueTreeGoodView.gclos_wit (Σ := Σ) (declarations := declarations) Q Γ [vass na0 sA0 A0]
      (Tclos (IL.Ilam na A (IL.Ilam na2 A2 b)) rho) b0.
Proof.
  intros Hc (na2' & sA2 & sB2 & A2' & B2 & b' & ->) wΔ hb [_ Hfr].
  destruct (Hfr ltac:(repeat constructor) wΔ hb) as [[o Ho] Hres]. clear Hfr.
  pose proof Hc as (_ & Er & _).
  set (cl := Tclos (IL.Ilam na A (IL.Ilam na2 A2 b)) rho) in *.
  set (fr := VGInject.vfresh_args Q #|Γ| [vass na0 sA0 A0]) in *.
  assert (Efr : fr = [vfresh Q (#|Γ| + 0)]) by reflexivity.
  pose proof Ho as Ho0. unfold PartialLazy.graph in Ho.
  change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Capply P cl fr)
    (PartialLazy.orec_bind (ILLazyTree.ev_body (pF P) (pmr P) (ValueCall.Eapply (pp_G P) cl fr))
       (fun w => PartialLazy.o_ret (ValueCall.pdef w))) o) in Ho.
  apply PartialLazy.orec_graph_returns in Ho. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Ho) as (wv & Hw1 & Hk).
  apply PartialLazy.orec_returns_ret_inv in Hk.
  apply ValueTreeGood.returns_ev in Hw1. destruct (ValueTreeGood.ev_graph_fuel _ _ _ wv Hw1) as [n0 Hn0].
  specialize (Hn0 (S (S (S (S n0)))) ltac:(lia)). ILLazyTree.run_fold_in Hn0.
  rewrite Efr in Hn0. rewrite (apply_curried _ _ n0 _ na A na2 A2 b rho _ (f_vbeta Q Er)) in Hn0. subst wv.
  cbn [ValueCall.pdef is_bot] in Hk. subst o.
  destruct (Hres _ Ho0) as (r' & Hw' & [[rr] _]).
  destruct (Red1aSpine.reds_lambda_inv _ _ _ _ _ _ _ _ rr) as (A3 & b3 & -> & _ & _).
  refine (ValueTreeGoodView.pap_not_lam Q _ cl _ false _ _ _ _ _ _ _ (proj1 Hw')). discriminate.
Qed.

(** The view clause: [gview_wit fg] fails at a witnessed curried λ-closure. *)
Theorem gview_wit_curried_false fg Γ w r hK na A na2 A2 b rho :
  w = Tclos (IL.Ilam na A (IL.Ilam na2 A2 b)) rho ->
  (exists na1 sA1 sB1 A1 B1 na2' sA2 sB2 A2' B2 b', r = tLambda na1 sA1 sB1 A1 B1 (tLambda na2' sA2 sB2 A2' B2 b')) ->
  wit Γ w r -> ValueTreeDomain.tres (pview_t P w) hK -> ~ ValueTreeGoodView.gview_wit (Σ := Σ) (declarations := declarations) Q fg Γ w r hK.
Proof.
  intros Ew (na1 & sA1 & sB1 & A1 & B1 & na2' & sA2 & sB2 & A2' & B2 & b' & ->) Hw Ht (r0 & [rr] & Hv).
  pose proof (VGReduct.rwit_ctx (ValueTreeGood.gwit_rwit _ _ _ _ Hw)) as Hc.
  destruct (VGReduct.rwit_typed (ValueTreeGood.gwit_rwit _ _ _ _ Hw)) as [(Br & hr)].
  pose proof (ValueTreeGoodView.reds_typing_g HS Γ _ _ Br hr rr) as h0.
  destruct (Red1aSpine.reds_lambda_inv _ _ _ _ _ _ _ _ (Red1aNb.reds_a_of_nb Σ rr)) as (A3 & b3 & -> & _ & rb).
  destruct (Red1aSpine.reds_lambda_inv _ _ _ _ _ _ _ _ rb) as (A4 & b4 & -> & _ & _).
  subst w. unfold pview_t in Ht. cbn [pspine_t] in Ht.
  destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (vA & _ & H1). apply ValueTreeDomain.tres_ret_inv in H1. subst hK.
  cbn [fst snd] in Hv.
  inversion Hv as [x h K hv Hh _ Hx| | |]; subst.
  inversion Hx; subst.
  inversion Hh as [|?|? ? ? ? ? ? ? ? _ Hcl| | | |]; subst.
  pose proof HS as (wfΣ & _ & _). destruct (PCUICAlphaAdmissible.inversion_tLambda h0) as (_ & _ & hb).
  exact (gclos_wit_curried_false Γ _ _ _ _ na A na2 A2 b rho Hc (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _
    (ex_intro _ _ (ex_intro _ _ eq_refl)))))) (typing_wf_local hb) (ex_intro _ _ (sq hb)) Hcl).
Qed.

(** The same for the Iface's [rwit] reading ([ValueTreeDomain.clos_wit]/[view_wit]).
    A curried λ-closure is no [clos_wit] of the body of a λ: its application to the fresh
    level of the binder is the partial application, which witnesses no reduct of a λ. *)
Lemma clos_wit_curried_false Γ na0 sA0 A0 b0 na A na2 A2 b rho :
  vctx_ok declarations Q Γ ->
  (exists na2' sA2 sB2 A2' B2 b', b0 = tLambda na2' sA2 sB2 A2' B2 b') ->
  wf_local Σ (Γ ,,, [vass na0 sA0 A0]) -> (exists B, ∥ typing Σ (Γ ,,, [vass na0 sA0 A0]) b0 B ∥) ->
  ~ ValueTreeDomain.clos_wit (Σ := Σ) Q (rwit (Σ := Σ) (declarations := declarations) Q) Γ [vass na0 sA0 A0]
      (Tclos (IL.Ilam na A (IL.Ilam na2 A2 b)) rho) b0.
Proof.
  intros Hc (na2' & sA2 & sB2 & A2' & B2 & b' & ->) wΔ hb [_ Hfr].
  destruct (Hfr ltac:(repeat constructor) wΔ hb) as [[o Ho] Hres]. clear Hfr.
  pose proof Hc as (_ & Er & _).
  set (cl := Tclos (IL.Ilam na A (IL.Ilam na2 A2 b)) rho) in *.
  set (fr := VGInject.vfresh_args Q #|Γ| [vass na0 sA0 A0]) in *.
  assert (Efr : fr = [vfresh Q (#|Γ| + 0)]) by reflexivity.
  pose proof Ho as Ho0. unfold PartialLazy.graph in Ho.
  change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Capply P cl fr)
    (PartialLazy.orec_bind (ILLazyTree.ev_body (pF P) (pmr P) (ValueCall.Eapply (pp_G P) cl fr))
       (fun w => PartialLazy.o_ret (ValueCall.pdef w))) o) in Ho.
  apply PartialLazy.orec_graph_returns in Ho. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Ho) as (wv & Hw1 & Hk).
  apply PartialLazy.orec_returns_ret_inv in Hk.
  apply ValueTreeGood.returns_ev in Hw1. destruct (ValueTreeGood.ev_graph_fuel _ _ _ wv Hw1) as [n0 Hn0].
  specialize (Hn0 (S (S (S (S n0)))) ltac:(lia)). ILLazyTree.run_fold_in Hn0.
  rewrite Efr in Hn0. rewrite (apply_curried _ _ n0 _ na A na2 A2 b rho _ (f_vbeta Q Er)) in Hn0. subst wv.
  cbn [ValueCall.pdef is_bot] in Hk. subst o.
  destruct (Hres _ Ho0) as (r' & Hw' & [[rr] _]).
  destruct (Red1aSpine.reds_lambda_inv _ _ _ _ _ _ _ _ rr) as (A3 & b3 & -> & _ & _).
  refine (ValueTreeGoodView.pap_not_lam Q _ cl _ false _ _ _ _ _ _ _ Hw'). discriminate.
Qed.

(** [view_wit_curried_false] and [H_view_spec_curried_false] (the refutations of the OLD Iface
    [rho_lambda] with a body closure) were removed with the view interface of LAZY_URP_NOFUEL §2.10
    ([rho_lambda] keeps the domain only); the gate WP-urp-u7vw records their statements.
    [clos_wit_curried_false] stays (a fact about [clos_wit], whose text is unchanged). *)

(** Hence [H_view_gR_spec fg] (for both flags; the OLD texts, frozen in [ValueTreeGoodView] §5) fails at every witnessed whnf answer
    that is a curried λ-closure. *)
Corollary H_view_gR_curried_false fg Γ v w r hK na A na2 A2 b rho :
  ValueTreeGoodView.H_view_gR_spec (Σ := Σ) (declarations := declarations) Q fg -> G (Cwhnf P v) (Some w) ->
  w = Tclos (IL.Ilam na A (IL.Ilam na2 A2 b)) rho ->
  (exists na1 sA1 sB1 A1 B1 na2' sA2 sB2 A2' B2 b', r = tLambda na1 sA1 sB1 A1 B1 (tLambda na2' sA2 sB2 A2' B2 b')) ->
  wit Γ w r -> ValueTreeDomain.tres (pview_t P w) hK -> False.
Proof.
  intros H Hg Ew Er Hw Ht.
  exact (gview_wit_curried_false fg Γ w r hK na A na2 A2 b rho Ew Er Hw Ht (proj1 (proj2 (H Γ v w r Hg Hw) hK Ht))).
Qed.

End Curried.

(** ** 3. STOP (urp-u7v5): [H_view_spec] at a whnf answer that is a thunk

    [H_view_spec] reads the view of ANY [whnf] answer [w] with a witness; nothing makes [w] a
    non-thunk: [whnf_body] forces its input ONCE ([force_val]) and answers it (C0 deleted the
    cofixpoint loop).  So a nested thunk
    [v = Tthunk _ th0] with [force th0 = w = Tthunk (None, Iatom g, []) th'] has the whnf answer
    [w] itself.  [w] is a witness of every term whose code is the atom [g] (e.g. an assumption
    variable: [H_fresh]), and it is [good] ([force th'] is the atom's accumulator).  But the view
    of a thunk is [vdummy = HSort type0] with no frame, so [view_wit] asks the witness to reduce
    to [tSort type0]: false for an assumption variable ([H_view_spec_thunk_false]).  The fuelled
    side and the plan's table (LAZY_URP_NOFUEL §2.10.1, last row: "[Tthunk] … excluded by [twf]
    … [whnf] forces") assume a well-formed INPUT [v] (a forced [twf] thunk is no thunk,
    [ILLazyInv.tw_thunk]); the Iface's [H_view_spec] has no premise on [v]. *)

Section ThunkStop.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Variable Q : vprog.
Local Abbreviation P := (strip_lazy Q).
Local Abbreviation G := (graph ebody).
Local Abbreviation rwit := (rwit (Σ := Σ) (declarations := declarations)).
Local Abbreviation rred := (rred (Σ := Σ)).
Import ILLazyMachine.

(** [whnf] of a thunk forcing to a local thunk of an atom: that thunk. *)
Lemma whnf_nested_thunk og c e th0 g th' :
  Thunk.Thunk.force th0 = Tthunk (None, IL.Iatom g, []) th' ->
  G (Cwhnf P (Tthunk (og, c, e) th0)) (Some (Tthunk (None, IL.Iatom g, []) th')).
Proof.
  intros E. unfold PartialLazy.graph.
  change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody
    (ValueCall.Cwhnf P (Tthunk (og, c, e) th0)) (VGTree.whnf_body P (Tthunk (og, c, e) th0))
    (Some (Tthunk (None, IL.Iatom g, []) th'))).
  unfold VGTree.whnf_body. cbn [force_val]. rewrite E. cbn [is_bot].
  constructor.
Qed.

(** A thunk of an atom witnesses what the atom's accumulator witnesses, and is [good]. *)
Lemma thunk_rwit Γ r g th' : Thunk.Thunk.force th' = Taccu (TAid g) [] ->
  rwit Q Γ (Taccu (TAid g) []) r -> rwit Q Γ (Tthunk (None, IL.Iatom g, []) th') r.
Proof.
  intros Eth (Hc & Hw & Hd & HL & Ht).
  assert (Ec : ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans r) = IL.Iatom g).
  { inversion Hd as [| | | | | | |? ? ta ts Hda Hds E1 E2]; subst.
    inversion Hda; subst. inversion Hds; subst. reflexivity. }
  split; [exact Hc|]. split; [|split; [|split; [exact HL|]]].
  3:{ destruct Ht as [(hB & r' & B' & hv)]. constructor. split; [exact hB|].
      pose proof HS as (wfΣ' & hInj & _).
      pose proof (hr' := ValueTyped.vty_typing wfΣ' hInj hv).
      pose proof (hca := ValueTypedViewInv.vty_id_code _ _ _ hv).
      exists (subst0 [] r'), (subst0 [] B').
      change (subst0 [] r') with (subst0 (@nil term) r'). eapply ValueTyped.vty_thunk with (Δ := []); [constructor|exact hca|exact hr'|].
      right. rewrite Eth, !subst_empty. exists r'. split; [exact hv|]. split; [reflexivity|].
      exact (ValueTypedSubst.conv_refl hr'). }
  - constructor; [constructor|split; reflexivity|]. right. rewrite Eth.
    split; [exact Hw|]. split; [reflexivity|]. intros T HT.
    inversion HT as [| | |p0 e0 th0 es Hes _ E1 E2| | | |]; subst. inversion Hes; subst.
    exists (IL.Iatom g). split; [exact (ILLazyDecode.td_accu _ [] _ [] (ILLazyDecode.tda_id _) ILLazyDecode.tds_nil)|].
    apply rt_refl.
  - rewrite Ec. exact (ILLazyDecode.td_thunk (IL.Iatom g) [] th' [] ILLazyDecode.tds_nil eq_refl).
Qed.

Lemma thunk_good k g th' : Thunk.Thunk.force th' = Taccu (TAid g) [] ->
  ValueTreeGood.good Q k (Tthunk (None, IL.Iatom g, []) th').
Proof.
  intros Eth. exists 0. intros M _. apply ILLazyTerm.hh2_thunk; rewrite Eth; [discriminate|].
  constructor; [constructor|intros x []].
Qed.

(** A view of a thunk read on a witness: the witness reduces to [tSort type0]. *)
Lemma view_wit_thunk Γ w r hK : ILLazyInv.is_thunk w = true -> ValueTreeDomain.tres (pview_t P w) hK ->
  ValueTreeDomain.view_wit (Σ := Σ) (declarations := declarations) Q (rwit Q) Γ w r hK -> ∥ reds_a Σ Γ r (tSort Sort.type0) ∥.
Proof.
  intros Et Ht (r0 & rr & Hv & _). destruct w; try discriminate Et.
  unfold pview_t in Ht. cbn [pspine_t] in Ht. apply ValueTreeDomain.tres_ret_inv in Ht. subst hK.
  cbn [fst snd VGView.vdummy] in Hv.
  inversion Hv as [x h K hv Hh _ Hx| | |]; subst.
  inversion Hh; subst. inversion Hx; subst. exact (proj1 rr).
Qed.

(** The §2.10.2 text of [ValueTreeDomain.H_view_spec] that this section refutes (no premise on the
    [whnf] input; the Iface text gained one in urp-u7f3t, coordinator's repair (b)). *)
Definition H_view_spec_old : Prop :=
  forall Γ v w r, G (Cwhnf P v) (Some w) -> rwit Q Γ w r ->
    comp_domain ebody (pview_t P w) /\
    forall hK, ValueTreeDomain.tres (pview_t P w) hK -> ValueTreeDomain.view_wit (Σ := Σ) (declarations := declarations) Q (rwit Q) Γ w r hK.

(** **The refutation.**  At any witness [r] of an atom's accumulator. *)
Theorem H_view_spec_thunk_false Γ r g th0 th' :
  H_view_spec_old ->
  Thunk.Thunk.force th' = Taccu (TAid g) [] -> Thunk.Thunk.force th0 = Tthunk (None, IL.Iatom g, []) th' ->
  rwit Q Γ (Taccu (TAid g) []) r -> ∥ reds_a Σ Γ r (tSort Sort.type0) ∥.
Proof.
  intros H Eth Eth0 Hr.
  set (v := Tthunk (None, IL.Iatom g, []) th0). set (w := Tthunk (None, IL.Iatom g, []) th').
  pose proof (whnf_nested_thunk None (IL.Iatom g) [] th0 g th' Eth0) as Hg.
  destruct (H Γ v w r Hg (thunk_rwit Γ r g th' Eth Hr)) as [_ Hres].
  assert (Ht : ValueTreeDomain.tres (pview_t P w) (VGView.vdummy, [])) by constructor.
  exact (view_wit_thunk Γ w r _ eq_refl Ht (Hres _ Ht)).
Qed.

(** Hence [H_view_spec] is false as soon as the program's context has an assumption
    extension: the fresh level of an assumption is the witnessed atom, and an assumption
    variable reduces to nothing but itself.  (The [gwit] reading fails at the same values:
    [thunk_good].) *)
Corollary H_view_spec_false Γ Δ i : H_view_spec_old ->
  vctx_ok declarations Q Γ -> ValueOrigin.assumptions Δ -> wf_local Σ (Γ ,,, Δ) -> i < #|Δ| -> False.
Proof.
  intros H Hc HΔ wf Hi.
  pose proof (ValueTreeGood.H_fresh_ok Q Γ Δ i Hc HΔ wf Hi) as Hr. unfold vfresh in Hr.
  set (g := GIdx.gidx_add_nat _ _) in Hr.
  destruct (H_view_spec_thunk_false (Γ ,,, Δ) _ g (Thunk.Thunk.pure (Tthunk (None, IL.Iatom g, []) (Thunk.Thunk.pure (Taccu (TAid g) [])))) (Thunk.Thunk.pure (Taccu (TAid g) [])) H
    (Thunk.Thunk.force_pure _ _) (Thunk.Thunk.force_pure _ _) Hr) as [rr].
  inversion rr as [|? y ? r1 _]; subst.
  destruct (ValueTreeCore.red1a_rel_body (Σ := Σ) _ _ _ r1) as (d & b & Ed & Eb).
  rewrite nth_error_app_context_lt in Ed by lia.
  pose proof (proj1 (Forall_forall _ _) HΔ d (nth_error_In _ _ Ed)) as E. congruence.
Qed.

End ThunkStop.
