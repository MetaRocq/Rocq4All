(* Distributed under the terms of the MIT license. *)
(** * ValueTreeEntriesHead.v — the weak-head entry: definedness and the [whnf_step] contract (WP-LIM-10)

    [LAZY_URP_NOFUEL.md] §2.15 item 10 and risk (v), §3 WP-LIM-10.  Gate [lazy/gates/WP-urp-lim910.md].

    [ValueTreeEntries.value_head_pw delta oracle] on a typed type [A : tSort s]
    is defined, and an answer [raw] is [trans H] of a [whnf] [H] with
    [H : tSort s] and [A ≡ H : tSort s] ([head_verdict_value]): the split
    step's [whnf_step] contract ([direct_model_head_complete]).

    Risk (v) of the plan (the readback's annotations) does not arise: the
    readback of a value with a witness [r] ([VGReduct.rwit]: the value's
    ghost decoding is the strict code of the typed [r]) is the [trans] of
    a typed [u] convertible to [r] ([pdecode_origin], GF-2: [u] is the
    readback [rb h] of the value's closure typing, coupled to [r] under
    [hNorm] by [VGReduct.rwit_couple]; [holds_of_vty_full] makes the
    value's readback [canon (trans u)], which [ValueOrigin.canon_back]
    reads back to [trans u]); the annotations are [u]'s.
    - [Dreduce hyps true vA] at the root invariant of a reduction call
      ([own] = the loaded witness of [A]) is defined and its answer has a
      witness reachable from [A]'s by the kernel's reduction [red1a_k*]
      (quotient and singleton steps included, WP-Q; [ValueTreeRoot.dr_total_g],
      [PostC] of [Dreduce] at δ on: [reduced true]), which is conversion
      and keeps the type ([ValueTreeTotal.rred_kn_cumul]);
    - the shape test ([head_shape]: sort, product, inductive type) on
      [trans u] makes [u] a [whnf] ([head_shape_whnf], the three [whnf]
      constructors; an inductive type by [template_trans_inductive_inv]);
      a typed [A] already of that shape is its own answer. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionSimulations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From IL2 Require ILLazyMachine ILLazyInv ILRed.
From MetaRocq.Lazy Require EngineSpec PartialLazy ValueCall ValueDriverTree ValueTreeEngine VGInstance VGReduct VGOps
  ValueRep ValueOrigin LazyReadback LazyReadbackFacts LazyEngineProofs LazyFront ValueDirectModel ValueDirectEntries
  ValueTreeEntries ValueTreeEntriesTypes ValueTreeRoot ValueTreeGood ValueTreeDomain ValueTreeTotal ValueTreeMeasure
  ValueTreeVerdict ValueTree ValueTableSN Red1aK Red1aOrdK StagedAgree.
From Partial Require Import Partial.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ValueCall ValueTreeEngine ValueTreeEntries.

(** ** 1. The shape test gives a [whnf] *)

Section Shape.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ).

Lemma head_shape_whnf Γ H T : typing Σ Γ H T -> head_shape (trans H) = true -> ∥ TypingCertificates.whnf Σ Γ H ∥.
Proof.
  intros typed shape.
  destruct (trans H) eqn:E; cbn in shape; try discriminate shape.
  - apply TemplateConversionSimulations.TemplateConversionSimulation.template_trans_sort_inv in E. subst H.
    constructor. apply PCUICNormalCertificate.TypingCertificates.dn_whnf_sort.
  - destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_product_inv _ _ _ _ E) as (sa & sb & C & D & ((-> & _) & _)).
    constructor. apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod.
  - destruct t; try discriminate shape.
    assert (decomposed : AstUtils.decompose_app (trans H) = (Ast.tInd ind u, args)) by (rewrite E; reflexivity).
    destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_inductive_inv wfΣ hInj typed decomposed) as (args' & -> & _).
    constructor. apply PCUICNormalCertificate.TypingCertificates.dn_whnf_ind.
  - assert (decomposed : AstUtils.decompose_app (trans H) = (Ast.tInd ind u, [])) by (rewrite E; reflexivity).
    destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_inductive_inv wfΣ hInj typed decomposed) as (args' & -> & _).
    constructor. apply PCUICNormalCertificate.TypingCertificates.dn_whnf_ind.
Qed.
End Shape.

(** ** 2. The readback of a witnessed value *)

Section Readback.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hNorm : TypingCertificates.DeepNormalizationIn Σ.

(** GF-2: off the guard path (no IL chain is reflected).  The coupling [rwit_couple] (under
    [hNorm]) gives the readback [rb h] of [w]'s closure typing, convertible to [r] at [B];
    [holds_of_vty_full] gives [trbw w = canon (trans (rb h))], which [canon_back] reads back. *)
Lemma pdecode_origin Q Γ w r B T :
  VGReduct.rwit (Σ := Σ) (declarations := declarations) Q Γ w r -> typing Σ Γ r B ->
  pdecode (strip_lazy Q) #|Γ| w = Some T ->
  ∥ ∑ u, (T = trans u) × cumulSpec0 typing Σ Γ Conv r u B × typing Σ Γ u B ∥.
Proof.
  intros Hr hr E. pose proof HS as (wfΣ & hInj & translated).
  pose proof Hr as (Hc & Hw & _).
  destruct (VGOps.inst_at HS Q Γ Hc (typing_wf_local hr)) as [FO Emr].
  destruct (VGReduct.rwit_couple HS hNorm Hr) as [(r' & B' & h & _ & _ & hc)].
  destruct (hc B hr) as [hu c].
  destruct (VGInstance.holds_of_vty_full HS Q Γ w r' B' Hc (typing_wf_local hr) Hw h) as [(_ & _ & Ex & _ & HLu)].
  unfold pdecode in E. rewrite Ex in E. injection E as <-.
  constructor. exists (ValueTypedReadback.rb h). split; [|split; [exact c|exact hu]].
  exact (ValueOrigin.canon_back wfΣ translated Γ _ _ _ _ _ _ FO hu HLu).
Qed.
End Readback.

(** ** 3. The entry: definedness and answers *)

Section Head.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hNorm : TypingCertificates.DeepNormalizationIn Σ.
Hypothesis hInjA : forall φ, ∥ Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Hypothesis sn : EngineSpec.SN Σ.
Hypothesis hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ.
Hypothesis snk : Red1aK.SN_k Σ.
Context {hH : LazyHeads Σ}.
Local Abbreviation universes := (TemplateConversion.template_universes Σ).
Local Abbreviation gw Q := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).

(** The root call of a loaded type: defined, its answer has a witness reachable from [A]'s. *)
Lemma reduce_root oracle Q Γ hyps vA rA :
  ValueTreeVerdict.refuel Q ->
  (VGInstance.vp_delta Q = false \/ exists Pe, Q = ValueTree.to_vg Pe /\ ValueTreeVerdict.erefuel Pe) ->
  ValueTreeDomain.ctx_rel (Σ := Σ) (declarations := declarations) Q (gw Q) hyps Γ ->
  gw Q Γ vA rA ->
  PartialLazy.domain ebody (Cdr universes oracle true (strip_lazy Q) (Dreduce hyps true vA)) /\
  forall w hK, PartialLazy.graph ebody (Cdr universes oracle true (strip_lazy Q) (Dreduce hyps true vA)) (Some (w, hK)) ->
    exists r', gw Q Γ w r' /\ ValueTreeTotal.rred_kn (Σ := Σ) Γ rA r'.
Proof.
  intros Hrf Hinst hc wA. pose proof HS as (wfΣ & hInj & translated).
  set (E0 := fun _ : nat => false).
  destruct (ValueTreeRoot.dr_total_g HS hInjA snA Q Hrf Hinst sn hNorm hComparison snk oracle true
    (Dreduce hyps true vA)
    (ValueTreeMeasure.mkGhost 1 None None None (Some (Some (Γ, E0, rA))) 1 0) Γ E0) as [D Post].
  - constructor; cbn.
    + apply ValueTreeMeasure.mu_good_iff. cbn.
      split; [exact I|]. split; [exact I|]. split; [exact I|].
      exact (ValueTreeTotal.wit_good_some (ValueTreeDomain.wfΣ HS) hNorm (ValueTreeDomain.hInj HS) hComparison snk (gw Q)
        (fun Γ' v r h => VGReduct.rwit_typed (ValueTreeGood.gwit_rwit _ _ _ _ h)) Γ E0 vA rA wA).
    + reflexivity.
    + reflexivity.
    + intros i e. discriminate e.
    + intros e. discriminate e.
    + split; [reflexivity|]. split; [reflexivity|].
      exists rA, (Some (Γ, E0, rA)). split; [reflexivity|]. split; [exact wA|apply Red1aOrdK.ele_refl].
  - split; [exact hc|exact I].
  - split; [exact D|]. intros w hK hw.
    destruct (Post _ hw w hK eq_refl) as [[_ R] _]. exact (R rA wA).
Qed.

Theorem head_verdict_pw delta oracle :
  ValueDirectEntries.head_verdict Σ (value_head_pw delta oracle declarations universes).
Proof.
  intros Γ A s sorted. pose proof HS as (wfΣ & hInj & translated).
  unfold value_head_pw.
  destruct (head_shape (trans A)) eqn:shape.
  { exists (Some (trans A)). split; [apply hasdef_ret|]. intros raw e. injection e as <-.
    exists A. split; [reflexivity|].
    destruct (head_shape_whnf wfΣ hInj Γ A _ sorted shape) as [nf].
    constructor. split; [split; [exact sorted|exact (cumul_Refl typing Σ Γ Conv A (tSort s) sorted)]|exact nf]. }
  pose proof (wfΓ := typing_wf_local sorted).
  destruct (ValueTreeRoot.hyps_typed HS Γ wfΓ) as [As typedH].
  pose proof (DL := ValueTableSN.load_domain_typed wfΣ hInjA snA translated delta Γ _ (tSort s :: As) wfΓ
     (All2_cons sorted typedH)).
  change (map trans (A :: mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ))
    with (trans A :: map trans (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ)) in DL.
  rewrite <- ValueTreeEntriesNos.trans_hyp_goals in DL.
  set (cl := Cload delta declarations (trans_local Γ) (trans A :: hyp_goals (trans_local Γ))) in *.
  assert (HLex : exists rl, PartialLazy.graph ebody cl rl /\ PartialLazy.computational_pfix_fast ebody ev_sel ev_fast cl ↦ rl).
  { pose proof (GL := PartialLazy.computational_pfix_fast_graph ebody ev_sel ev_fast cl DL).
    exists (value (PartialLazy.computational_pfix_fast ebody ev_sel ev_fast cl) DL). split; [exact GL|].
    exact (proj1 (PartialLazy.computational_pfix_fast_graph_iff ebody ev_sel ev_fast cl _) GL). }
  destruct HLex as [rl [GL HL]].
  destruct rl as [[P vs]|]; [|exists None; split; [eapply hasdef_bind; [exact HL|]; apply hasdef_ret|discriminate]].
  assert (GL' : PartialLazy.graph ebody (Cload delta declarations (trans_local Γ)
     (map trans (A :: mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ))) (Some (P, vs))).
  { cbn [map]. rewrite <- ValueTreeEntriesNos.trans_hyp_goals. exact GL. }
  destruct (ValueTreeEntriesTypes.loaded_witnesses HS sn delta Γ _ (tSort s :: As) P vs wfΓ (All2_cons sorted typedH) GL')
    as (Q & -> & Hrf & Hinst & Hc & Hw).
  inversion Hw as [|vA ? hyps ? HA Hw1]; subst.
  destruct HA as (rA & wA & [(BA & cA)]).
  pose proof (hc := ValueTreeEntriesTypes.loaded_ctx_rel HS Q Γ hyps wfΓ Hc Hw1).
  destruct (reduce_root oracle Q Γ hyps vA rA Hrf Hinst hc wA) as [DC PC].
  set (cc := Cdr universes oracle true (strip_lazy Q) (Dreduce hyps true vA)) in *.
  assert (HCex : exists o, PartialLazy.graph ebody cc o /\ PartialLazy.computational_pfix_fast ebody ev_sel ev_fast cc ↦ o).
  { pose proof (GC := PartialLazy.computational_pfix_fast_graph ebody ev_sel ev_fast cc DC).
    exists (value (PartialLazy.computational_pfix_fast ebody ev_sel ev_fast cc) DC). split; [exact GC|].
    exact (proj1 (PartialLazy.computational_pfix_fast_graph_iff ebody ev_sel ev_fast cc _) GC). }
  destruct HCex as [o [GC HC]].
  exists (head_answer (strip_lazy Q) #|trans_local Γ| o). split.
  { eapply hasdef_bind; [exact HL|]. cbv beta iota. eapply hasdef_bind; [exact HC|]. apply hasdef_ret. }
  intros raw e. unfold head_answer in e.
  destruct o as [[w hK]|]; [|discriminate].
  destruct (pdecode (strip_lazy Q) #|trans_local Γ| w) as [T|] eqn:ET; [|discriminate].
  destruct (head_shape T) eqn:shapeT; [|discriminate]. injection e as <-.
  destruct (PC w hK GC) as (r' & wr' & rr).
  (* [A ≡ rA] at [tSort s], then the reductions [rA ↠ r'] (the kernel's, [red1a_k*]: quotient and
     singleton steps included, WP-Q) and [r' ↠ u]. *)
  pose proof (cA' := ValueTreeRoot.conv_at HS cA sorted).
  pose proof (tA := snd (cumul_typing wfΣ _ Conv _ _ _ cA')).
  destruct (ValueTreeTotal.rred_kn_cumul wfΣ hInj tA rr) as [[c1] [t1]].
  rewrite PCUICToTemplate.trans_local_length in ET.
  destruct (pdecode_origin HS hNorm Q Γ w r' (tSort s) T (ValueTreeGood.gwit_rwit _ _ _ _ wr') t1 ET) as [[u [-> [c2 hu]]]].
  exists u. split; [reflexivity|].
  destruct (head_shape_whnf wfΣ hInj Γ u _ hu shapeT) as [nf].
  constructor. split; [split; [exact hu|]|exact nf].
  pose proof (closed := typing_closed_context (wfΣ := wfΣ) sorted).
  exact (cumul_Trans typing Σ Γ Conv _ _ _ _ closed cA' (cumul_Trans typing Σ Γ Conv _ _ _ _ closed c1 c2)).
Qed.
End Head.

(** ** 4. Under the engines' assumptions *)

Theorem head_verdict_value (delta : bool) {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (assumed : ValueTreeRoot.lazy_engine_assumptions cf gc Σ) declarations
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations) :
  ValueDirectEntries.head_verdict Σ
    (value_head_pw delta ValueDirectModel.kernel_oracle declarations (TemplateConversion.template_universes Σ)).
Proof.
  pose proof (Build_LazyHeads _ _ _ (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison)) as hH.
  destruct (ValueTreeRoot.engine_assumptions_split assumed) as [[[snA hInjA] [sn]] [snk]].
  exact (head_verdict_pw (wfΣ, (hInj, translated)) hNorm hInjA snA sn hComparison snk delta ValueDirectModel.kernel_oracle).
Qed.
