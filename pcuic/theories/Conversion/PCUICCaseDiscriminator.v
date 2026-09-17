(* Distributed under the terms of the MIT license. *)
(** * A match on any irrelevant singleton scrutinee, as a discriminator

    The deep type test of an irrelevant singleton match separates its two
    compared types only up to the normal forms that one derivation of each
    chose.  Uniqueness of those normal forms is proved by contradiction with a
    SECOND match on the same scrutinee: its return type is a constant product
    over the type in question, its branch a constant function, so that
    unequal normal forms make it neutral while the declarative iota rule
    equates it to its branch.  Constructor injectivity then forbids a neutral
    type convertible to a sort.  This file builds that match for an arbitrary
    irrelevant singleton match, in place of a distinguished [ProofUnit]
    declaration.

    The two compared types of the new match are the case predicate applied to
    its arguments, and the branch type, both telescopes of lambdas over a
    constant body.  [beta_const_telescope] turns a spine substitution for such
    a telescope into the typing, the weak head reduction and the typed
    conversion to the body; the spines are
    [PCUICCasePredicate.case_predicate_spine_subst] and
    [PCUICBranchSpine.branch_type_spine_subst]. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec PCUICCases
     PCUICValidity PCUICValidityFull PCUICSubslet PCUICSubstitution
     PCUICContextSubst PCUICCasePredicate PCUICSigmaCalculus PCUICValidityCase
     PCUICWeakeningTyp PCUICClosed PCUICClosedTyp PCUICIndSpine PCUICWfUniverses
     PCUICRenameConv PCUICWeakeningConv PCUICRenameTyp PCUICProjTypeValid PCUICConstructSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalRename
     PCUICChainProdInj PCUICBranchSpine PCUICAlgoConvHybridCase PCUICNormalInjectivity
     PCUICNormalFormEquality PCUICNormalReductionSound.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Lemma subst_it_mkLambda_or_LetIn n k ctx t :
  subst n k (it_mkLambda_or_LetIn ctx t) =
  it_mkLambda_or_LetIn (subst_context n k ctx) (subst n (length ctx + k) t).
Proof.
  induction ctx in n, k, t |- *; simpl; try congruence.
  pose (subst_context_snoc n k ctx a). unfold snoc in e. rewrite e. clear e.
  simpl. rewrite -> IHctx.
  pose (subst_context_snoc n k ctx a). simpl. now destruct a as [na [b|] ty].
Qed.

Section BetaTelescope.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma whred1_mkApps {Γ f f'} args :
  whred1 Σ Γ f f' -> whred1 Σ Γ (mkApps f args) (mkApps f' args).
Proof.
  induction args as [|a args ih] using rev_ind; intro h; [exact h|].
  rewrite !mkApps_app /=. apply dn_app. now apply ih.
Qed.

(** A lambda telescope over a let-free context, applied to a spine of it:
    typed at the body's sort, weak head reducing to the substituted body, and
    convertible to it. *)
Lemma beta_telescope {Γ Ξ args σ B S} :
  spine_subst (Σ := Σ) Γ args σ Ξ ->
  assumption_context Ξ ->
  Σ ;;; Γ ,,, Ξ |- B : tSort S ->
  (Σ ;;; Γ |- mkApps (it_mkLambda_or_LetIn Ξ B) args : tSort S)
  × cumulSpec0 typing Σ Γ Conv (mkApps (it_mkLambda_or_LetIn Ξ B) args) (subst0 σ B) (tSort S)
  × whred Σ Γ (mkApps (it_mkLambda_or_LetIn Ξ B) args) (subst0 σ B).
Proof.
  intros sp hass hB.
  pose proof (wfS := typing_wf_sort wfΣ hB).
  pose proof (hlam := PCUICValidityCase.type_it_mkLambda_or_LetIn hB).
  pose proof (asp := arity_spine_it_mkProd_or_LetIn_sort wfS sp).
  split; [exact (type_arity_spine hlam asp)|].
  clear hlam asp.
  revert args σ B sp hass hB wfS.
  induction Ξ as [|d Δ] using PCUICInduction.ctx_length_rev_ind;
    intros args σ B sp hass hB wfS.
  - destruct sp as [wfΓ _ cs _]. depelim cs. cbn. rewrite subst_empty.
    split; [apply cumul_Refl; exact hB|apply dn_red_refl].
  - rename X into IH.
    destruct sp as [wfΓ wfΓΞ cs subsl].
    destruct d as [na [b|] ty].
    { exfalso. apply assumption_context_app in hass as [_ h]. depelim h. }
    apply subslet_app_inv in subsl as [subsld subsl'].
    apply context_subst_app in cs as [cs cs'].
    cbn in cs, cs', subsld.
    depelim subsld. depelim subsld. rewrite subst_empty in t0.
    destruct args as [|a args].
    { exfalso. depelim cs'. now destruct args. }
    cbn in cs, cs'. depelim cs'. depelim cs'.
    cbn in H. noconf H. rewrite H0 in H1. noconf H1.
    rewrite H0 in cs subsl'.
    rewrite it_mkLambda_or_LetIn_app /=.
    assert (hB0 : Σ ;;; (Γ ,, vass na ty) ,,, Δ |- B : tSort S).
    { rewrite /app_context /snoc in hB |- *. cbn. rewrite -app_assoc in hB. exact hB. }
    cbn [mkLambda_or_LetIn decl_body decl_type decl_name].
    assert (wf0 : wf_local Σ ((Γ ,, vass na ty) ,,, Δ)) by exact (typing_wf_local hB0).
    pose proof (hj := wf0). apply All_local_env_app_inv in hj as [hj _].
    apply All_local_env_tip in hj as [_ hj].
    set (L := it_mkLambda_or_LetIn Δ B).
    pose proof (hL := PCUICValidityCase.type_it_mkLambda_or_LetIn hB0).
    destruct (type_it_mkProd_or_LetIn_sort (Γ := Γ ,, vass na ty) (Δ := Δ)
                (type_Sort Σ _ S wf0 wfS)) as [sB hsB].
    pose proof (hbeta := cumul_beta typing Σ Γ Conv na ty L a
                           (it_mkProd_or_LetIn Δ (tSort S)) sB hj hL hsB t0).
    rewrite /subst1 /L subst_it_mkLambda_or_LetIn subst_it_mkProd_or_LetIn /= Nat.add_0_r
      in hbeta.
    assert (sp' : spine_subst (Σ := Σ) Γ args (firstn #|Δ| σ) (subst_context [a] 0 Δ)).
    { constructor; [exact wfΓ| |exact cs|exact subsl'].
      exact (substitution_wf_local (subslet_ass_tip t0) wf0). }
    pose proof (asp' := arity_spine_it_mkProd_or_LetIn_sort wfS sp').
    pose proof (hcong := cumul_mkApps_conv_arity_spine (conv_arity_spine_refl asp') _ _ hbeta).
    assert (hB' : Σ ;;; Γ ,,, subst_context [a] 0 Δ |- subst [a] #|Δ| B : tSort S)
      by exact (substitution (subslet_ass_tip t0) hB0).
    assert (hass' : assumption_context (subst_context [a] 0 Δ)).
    { apply assumption_context_subst_ctx. apply assumption_context_app in hass as [h _].
      exact h. }
    destruct (IH (subst_context [a] 0 Δ) ltac:(len; lia) _ _ _ sp' hass' hB' wfS)
      as [ihc ihr].
    assert (eσ : subst0 (firstn #|Δ| σ) (subst [a] #|Δ| B) = subst0 σ B).
    { rewrite -{2}(firstn_skipn #|Δ| σ) H0 subst_app_simpl.
      pose proof (h := context_subst_length cs). len in h. rewrite -h. reflexivity. }
    rewrite eσ in ihc ihr.
    split.
    + eapply cumul_Trans; [exact (wf_local_closed_context wfΓ)|exact hcong|exact ihc].
    + eapply dn_red_step; [|exact ihr].
      apply whred1_mkApps.
      pose proof (hb := dn_beta Σ Γ na ty L a).
      rewrite /subst1 /L subst_it_mkLambda_or_LetIn Nat.add_0_r in hb. exact hb.
Qed.

End BetaTelescope.

(** ** Composing a reduction in front of a type normalization *)

Section RedCompose.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma deep_type_red_compose {Γ X Y n s} :
  typing Σ Γ X (tSort s) -> whred Σ Γ X Y ->
  cumulSpec0 typing Σ Γ Conv X Y (tSort s) ->
  deep_type Σ Γ Y n s -> deep_type Σ Γ X n s.
Proof.
  intros hX r hc h. unfold deep_type in h. depelim h. depelim h1.
  eapply dn_type_red; [|exact h2].
  apply dn_red_type; [exact hX| |exact h1_2|].
  - exact (deep_whred_trans r h1_1).
  - eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local hX))|exact hc|exact c].
Qed.

End RedCompose.

Lemma lift_case_branch_context {ind mdecl cdecl p bctx} k :
  closedn_ctx #|p.(pparams)| (cstr_branch_context ind mdecl cdecl) ->
  #|bctx| = #|cstr_args cdecl| ->
  lift_context k 0 (case_branch_context ind mdecl p bctx cdecl) =
  case_branch_context_gen ind mdecl (map (lift0 k) p.(pparams)) p.(puinst) bctx cdecl.
Proof.
  intros hcl hlen.
  rewrite /case_branch_context /case_branch_context_gen /pre_case_branch_context_gen.
  rewrite -rename_context_lift_context rename_context_set_binder_name.
  { rewrite inst_case_context_length cstr_branch_context_length. exact hlen. }
  rewrite rename_context_lift_context lift_inst_case_context //.
Qed.

(** ** The discriminator match *)

Section Discriminator.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {Γ : context} {ci : case_info} {p : predicate term} {c : term}
  {brs : list (branch term)}.
Context (d : irrelevant_case_data Σ Γ ci p c brs).
Context (hass : assumption_context (ind_params d.(ic_mdecl) ,,, ind_indices d.(ic_idecl)))
  (hargs : assumption_context (cstr_args d.(ic_cdecl))).
Context (Ξ : context) (wfΞ : wf_local Σ (Γ ,,, Ξ)).
Context (T : term) (S : sort) (hT : typing Σ (Γ ,,, Ξ) T (tSort S)).
Context (b : term) (hb : typing Σ (Γ ,,, Ξ) b T).

Let Δ := Γ ,,, Ξ.
Let k := #|Ξ|.
Let mdecl := d.(ic_mdecl).
Let idecl := d.(ic_idecl).
Let cdecl := d.(ic_cdecl).
Let br := d.(ic_branch).
Let ind := ci.(ci_ind).
Let m := #|cstr_args cdecl|.
Let n := #|pcontext p|.
Let c' := lift0 k c.
Let pars' := map (lift0 k) p.(pparams).
Let idx' := map (lift0 k) d.(ic_indices).
Let q := mk_predicate pars' idx' p.(puinst) p.(pcontext) (lift0 n T).
Let ci' := mk_case_info ind ci.(ci_npar) (relevance_of_sort S).
Let br' := mk_branch br.(bcontext) (lift0 m b).
Let tm := tCase ci' q c' [br'].
Let predctx := case_predicate_context ind mdecl idecl p.
Let predctx' := case_predicate_context ind mdecl idecl q.
Let cb := case_branch_result ci mdecl idecl p br cdecl.
Let cb' := case_branch_result ci' mdecl idecl q br' cdecl.
Let I' := mkApps (tInd ind p.(puinst)) (pars' ++ idx').

(** The match, as a term over the data it is built from. *)
Definition disc_term : term := tm.

(** The original match's side conditions, at its own indices. *)
Lemma disc_orig_side :
  ∑ ps, case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
          d.(ic_indices) predctx.
Proof.
  destruct (case_typing_inv (ic_case_typing d))
    as (indices & ps & mdecl0 & idecl0 & hd & _ & _ & hs & _).
  pose proof (ic_declared d) as hd'.
  destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd)
              (declared_inductive_to_gen (wfΣ := wfΣ) hd')) as [<- <-].
  assert (e : indices = d.(ic_indices)).
  { destruct hs as [_ _ _ _ _ _ _ _ _ _ e]. rewrite -e. exact (ic_pindices d). }
  rewrite e in hs. exact (ps; hs).
Qed.

Lemma disc_declc : declared_constructor Σ (ind, 0) mdecl idecl cdecl.
Proof. split; [exact (ic_declared d)|]. rewrite (ic_one_constructor d). reflexivity. Qed.

Lemma disc_scrutinee : typing Σ Δ c' I'.
Proof.
  pose proof (h := weakening Σ Γ Ξ _ _ wfΣ wfΞ (ic_scrutinee d)).
  rewrite lift_mkApps map_app /= in h. exact h.
Qed.

Lemma disc_irrelevant : is_irrelevant typing Σ Δ I'.
Proof.
  destruct (ic_irrelevant d) as [s [hs hr]]. exists s. split; [|exact hr].
  pose proof (h := weakening Σ Γ Ξ _ _ wfΣ wfΞ hs).
  rewrite lift_mkApps map_app /= in h. exact h.
Qed.

Lemma disc_predctx : predctx' = lift_context k 0 predctx.
Proof.
  destruct (irrelevant_case_facts d) as (wfp & _).
  symmetry. exact (lift_case_predicate_context k (ic_declared d) wfp).
Qed.

Lemma disc_predctx_len : #|predctx'| = n.
Proof.
  destruct (irrelevant_case_facts d) as (wfp & _).
  rewrite disc_predctx lift_context_length.
  exact (case_predicate_context_length (ci := ci) wfp).
Qed.

Lemma disc_predctx_ass : assumption_context predctx'.
Proof.
  destruct disc_orig_side as [ps hs]. destruct hs as [_ wfp _ _ convpctx _ _ _ _ _ _].
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  rewrite disc_predctx. apply assumption_context_lift_context.
  rewrite /predctx (case_predicate_context_eq convpctx) /inst_case_predicate_context.
  rewrite /inst_case_context. apply assumption_context_subst_ctx.
  apply assumption_context_subst_instance.
  apply (assumption_context_alpha (eq_context_upto_names_sym convpctx)).
  rewrite /ind_predicate_context (expand_lets_ctx_assumption_context _ _ hassp).
  constructor. exact hassi.
Qed.

Lemma disc_ret : typing Σ (Δ ,,, predctx') (lift0 n T) (tSort S).
Proof.
  destruct disc_orig_side as [ps hs]. destruct hs as [_ _ _ wfpctx _ _ _ _ _ _ _].
  assert (wf' : wf_local Σ (Δ ,,, predctx')).
  { rewrite disc_predctx. exact (weakening_wf_local wfpctx wfΞ). }
  pose proof (h := weakening_typing (Γ := Δ) (Γ' := []) (Γ'' := predctx') wf' hT).
  cbn in h. rewrite disc_predctx_len in h. exact h.
Qed.

Lemma disc_ind_inst :
  ctx_inst (typing Σ) Δ (pars' ++ idx')
    (List.rev (subst_instance p.(puinst) (ind_params mdecl ,,, ind_indices idecl : context))).
Proof.
  destruct disc_orig_side as [ps hs]. destruct hs as [_ wfp cu _ _ _ _ indinst _ _ _].
  pose proof (wfΓ := typing_wf_local (ic_scrutinee d)).
  pose proof (wfΞt := ind_params_indices_wf_local (ic_declared d)).
  pose proof (wfall := ind_telescope_wf_local (ic_declared d) cu wfΞt wfΓ).
  destruct (ctx_inst_spine_subst wfall indinst) as [s0 [_ _ cs sub]].
  rewrite (context_subst_assumption_rev (assumption_context_subst_instance _ _ hass) cs) in sub.
  pose proof (sub' := subslet_lift Γ Ξ _ _ wfΞ sub).
  rewrite closed_ctx_lift in sub'.
  { rewrite closedn_subst_instance_context.
    exact (closed_wf_local (Σ := (Σ.1, ind_universes mdecl)) wfΣ wfΞt). }
  rewrite map_rev in sub'.
  assert (hlen : #|map (lift0 k) (pparams p ++ ic_indices d)|
                 = context_assumptions (ind_params mdecl ,,, ind_indices idecl)).
  { rewrite length_map. pose proof (h := ctx_inst_length indinst).
    rewrite context_assumptions_rev context_assumptions_subst_instance in h. exact h. }
  pose proof (sp := ind_telescope_spine_subst (ic_declared d) cu wfΞt hass wfΞ sub' hlen).
  pose proof (asp := arity_spine_it_mkProd_or_LetIn_sort (ind_sort_wf (ic_declared d) cu wfΞ) sp).
  assert (hlenu : #|map (lift0 k) (pparams p ++ ic_indices d)|
                  = context_assumptions ((ind_params mdecl ,,, ind_indices idecl)@[puinst p]))
    by (rewrite context_assumptions_subst_instance; exact hlen).
  pose proof (ctxi := arity_spine_ctx_inst _ hlenu asp).
  rewrite map_app in ctxi. exact ctxi.
Qed.

Lemma disc_side :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci' q S mdecl idecl idx' predctx'.
Proof.
  destruct disc_orig_side as [ps hs].
  destruct hs as [eqnpars wfp cu wfpctx convpctx allowelim elimrel indinst notcofin noprojs indeq].
  constructor.
  - exact eqnpars.
  - split; [rewrite /q /= length_map; exact (proj1 wfp)|exact (proj2 wfp)].
  - exact cu.
  - change (wf_local Σ (Δ ,,, predctx')). rewrite disc_predctx.
    exact (weakening_wf_local wfpctx wfΞ).
  - exact convpctx.
  - exact (ic_elimination d S).
  - reflexivity.
  - exact disc_ind_inst.
  - exact notcofin.
  - exact noprojs.
  - reflexivity.
Qed.

(** The result type reduces to [T]. *)
Lemma disc_result :
  (typing Σ Δ (case_result_type ci' mdecl idecl q idx' c') (tSort S))
  × cumulSpec0 typing Σ Δ Conv (case_result_type ci' mdecl idecl q idx' c') T (tSort S)
  × whred Σ Δ (case_result_type ci' mdecl idecl q idx' c') T.
Proof.
  destruct (case_predicate_spine_subst Δ ci' q c' idx' S mdecl idecl wfΞ (ic_declared d)
              disc_side disc_scrutinee) as [sP spP].
  pose proof (h := beta_telescope spP disc_predctx_ass disc_ret).
  assert (e : subst0 sP (lift0 n T) = T).
  { apply simpl_subst_k. rewrite -disc_predctx_len. symmetry.
    destruct spP as [_ _ _ hsub]. exact (subslet_length hsub). }
  rewrite e in h. exact h.
Qed.

Lemma disc_cb1 : cb'.1 = lift_context k 0 cb.1.
Proof.
  destruct (irrelevant_case_facts d) as (wfp & wb & hcl & halpha & hclb).
  assert (hclc : closedn_ctx #|pparams p| (cstr_branch_context ind mdecl cdecl)).
  { rewrite (proj1 wfp). exact (closed_cstr_branch_context_npars disc_declc). }
  assert (hlen : #|forget_types (bcontext br)| = #|cstr_args cdecl|).
  { rewrite /forget_types length_map. exact (wf_branch_length wb). }
  rewrite /cb' /cb /case_branch_result !case_branch_type_fst.
  rewrite (lift_case_branch_context k hclc hlen). reflexivity.
Qed.

Lemma disc_cb1_len : #|cb'.1| = m.
Proof.
  destruct (irrelevant_case_facts d) as (_ & wb & _ & halpha & _).
  rewrite /cb' /case_branch_result case_branch_type_fst.
  rewrite (case_branch_context_length (ind := ind) (p := q) wb).
  exact (wf_branch_length wb).
Qed.

Lemma disc_wfcb : wf_local Σ (Δ ,,, cb'.1).
Proof.
  rewrite disc_cb1. exact (weakening_wf_local (ic_context_wf d) wfΞ).
Qed.

(** The branch type reduces to the lifted [T]. *)
Lemma disc_branch :
  (typing Σ (Δ ,,, cb'.1) cb'.2 (tSort S))
  × cumulSpec0 typing Σ (Δ ,,, cb'.1) Conv cb'.2 (lift0 #|cb'.1| T) (tSort S)
  × whred Σ (Δ ,,, cb'.1) cb'.2 (lift0 #|cb'.1| T).
Proof.
  destruct (irrelevant_case_facts d) as (wfp & wb & hcl & halpha & hclb).
  pose proof (wfcb := disc_wfcb).
  destruct (branch_type_spine_subst (ci := ci') (ptm := case_predicate_term ci' mdecl idecl q)
              hass hargs disc_declc disc_side wb halpha wfcb)
    as (args & s & e & sp).
  assert (hB : typing Σ ((Δ ,,, cb'.1) ,,, lift_context m 0 predctx')
                 (lift m (#|predctx'| + 0) (lift0 n T)) (tSort S)).
  { rewrite Nat.add_0_r.
    pose proof (h := weakening_typing (Γ := Δ) (Γ' := predctx') (Γ'' := cb'.1) wfcb disc_ret).
    rewrite disc_cb1_len in h. exact h. }
  pose proof (hb0 := beta_telescope sp (assumption_context_lift_context _ _ _ disc_predctx_ass) hB).
  rewrite lift_it_mkLambda_or_LetIn in e.
  assert (e2 : subst0 s (lift m (#|predctx'| + 0) (lift0 n T)) = lift0 #|cb'.1| T).
  { rewrite Nat.add_0_r disc_predctx_len disc_cb1_len.
    rewrite (simpl_lift T n 0 m n); try lia.
    replace (m + n)%nat with (n + m)%nat by lia.
    rewrite -(simpl_lift T m 0 n 0); try lia.
    apply simpl_subst_k.
    destruct sp as [_ _ _ hsub].
    pose proof (h := subslet_length hsub). rewrite lift_context_length in h.
    rewrite h. symmetry. exact disc_predctx_len. }
  rewrite e2 in hb0.
  rewrite /cb' /case_branch_result e. exact hb0.
Qed.

Lemma disc_branches :
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci' q S mdecl idecl
    (case_predicate_term ci' mdecl idecl q) [br'].
Proof.
  destruct (irrelevant_case_facts d) as (wfp & wb & hcl & halpha & hclb).
  destruct disc_branch as (hty & hconv & _).
  constructor.
  - rewrite /wf_branches /idecl (ic_one_constructor d). constructor; [exact wb|constructor].
  - rewrite /idecl (ic_one_constructor d). constructor; [|constructor].
    split; [exact halpha|]. cbn zeta.
    refine (disc_wfcb, (_, hty)).
    eapply type_Cumul; [|exact hty|].
    + pose proof (h := weakening Σ Δ cb'.1 _ _ wfΣ disc_wfcb hb).
      rewrite disc_cb1_len in h. exact h.
    + rewrite -disc_cb1_len. now apply cumul_Sym.
Qed.

Definition disc_data : irrelevant_case_data Σ Δ ci' q c' [br'].
Proof.
  unshelve econstructor.
  - exact mdecl.
  - exact idecl.
  - exact cdecl.
  - exact idx'.
  - exact br'.
  - exact S.
  - exact (ic_declared d).
  - exact (ic_relevance d).
  - exact (ic_elimination d).
  - exact disc_scrutinee.
  - exact disc_irrelevant.
  - exact (ic_one_constructor d).
  - reflexivity.
  - exact (type_Case Σ Δ ci' q c' [br'] idx' S mdecl idecl (ic_declared d) disc_ret
             disc_scrutinee disc_side disc_branches).
  - exact disc_wfcb.
  - exact (weakening Σ Δ cb'.1 _ _ wfΣ disc_wfcb (fst disc_result)).
  - exact (fst disc_branch).
  - reflexivity.
Defined.

Lemma disc_spec_data : irrelevant_case_spec_data disc_data S.
Proof. constructor; [exact disc_ret|exact disc_side|exact disc_branches]. Qed.

Lemma disc_context : ic_context disc_data = Δ ,,, cb'.1.
Proof. reflexivity. Qed.

Lemma disc_sort : ic_sort disc_data = S.
Proof. reflexivity. Qed.

Lemma disc_left : ic_left disc_data = lift0 #|cb'.1| (case_result_type ci' mdecl idecl q idx' c').
Proof. reflexivity. Qed.

Lemma disc_right : ic_right disc_data = cb'.2.
Proof. reflexivity. Qed.

Lemma disc_reduct : ic_reduct disc_data = b.
Proof.
  destruct (irrelevant_case_facts d) as (wfp & wb & hcl & halpha & hclb).
  rewrite /ic_reduct /=. rewrite /iota_red skipn_0 List.rev_involutive.
  change (inst_case_branch_context q br') with (inst_case_branch_context q (ic_branch d)).
  rewrite -(case_branch_context_eq (p := q) halpha).
  assert (hassb : assumption_context cb'.1)
    by exact (branch_ctx_assumption (ci := ci') (p := q) hass hargs halpha).
  rewrite expand_lets_assumption_context; [exact hassb|].
  change (bbody br') with (lift0 m b).
  apply simpl_subst_k.
  rewrite make_projections_length.
  change (case_branch_context_gen ind mdecl pars' (puinst p) (forget_types (bcontext br)) cdecl)
    with cb'.1.
  rewrite (assumption_context_len hassb). symmetry. exact disc_cb1_len.
Qed.

Lemma disc_typing : typing Σ Δ disc_term T.
Proof.
  unfold disc_term.
  eapply type_Cumul; [exact (ic_case_typing disc_data)|exact hT|exact (fst (snd disc_result))].
Qed.

Lemma disc_conv : cumulSpec0 typing Σ Δ Conv disc_term b T.
Proof.
  unfold disc_term.
  destruct disc_result as (hres & hconv & _).
  destruct disc_branch as (hty & hconvb & _).
  assert (hg : irrelevant_case_guard disc_data).
  { unfold irrelevant_case_guard. rewrite disc_context disc_left disc_right disc_sort.
    eapply cumul_Trans; [exact (wf_local_closed_context disc_wfcb)| |apply cumul_Sym; exact hconvb].
    exact (weakening_cumulSpec0_0 (Γ' := cb'.1) disc_wfcb (wf_local_closed_context wfΞ) hconv). }
  pose proof (hc := hybrid_iota_irrel_spec_guard disc_data S disc_spec_data hg).
  rewrite disc_reduct in hc.
  eapply cumul_Cumul; [exact hc|exact hT|exact hconv].
Qed.

(** Two distinct normal forms of [T] make the match neutral. *)
Lemma disc_whne {nT nT'} :
  deep_type Σ Δ T nT S -> deep_type Σ Δ T nT' S ->
  normal_form_eqb Σ nT nT' = false ->
  whne Σ Δ disc_term.
Proof.
  unfold disc_term.
  intros hn hn' hne.
  destruct disc_result as (hres & hconv & hred).
  destruct disc_branch as (hty & hconvb & hredb).
  pose proof (wfcb := disc_wfcb).
  pose proof (hn1 := deep_type_lift (Ξ := cb'.1) wfcb hn).
  pose proof (hn1' := deep_type_lift (Ξ := cb'.1) wfcb hn').
  assert (hl : deep_type Σ (ic_context disc_data) (ic_left disc_data)
                 (rename_nf (lift_renaming #|cb'.1| 0) nT) (ic_sort disc_data)).
  { rewrite disc_context disc_left disc_sort.
    eapply deep_type_red_compose; [| | |exact hn1].
    - exact (weakening Σ Δ cb'.1 _ _ wfΣ wfcb hres).
    - exact (whred_lift (Ξ := cb'.1) wfcb hred).
    - exact (weakening_cumulSpec0_0 (Γ' := cb'.1) wfcb (wf_local_closed_context wfΞ) hconv). }
  assert (hr : deep_type Σ (ic_context disc_data) (ic_right disc_data)
                 (rename_nf (lift_renaming #|cb'.1| 0) nT') (ic_sort disc_data)).
  { rewrite disc_context disc_right disc_sort.
    eapply deep_type_red_compose; [exact hty|exact hredb|exact hconvb|exact hn1']. }
  eapply (dn_whne_case_irrel Σ Δ ci' q c' [br'] disc_data _ _ hl hr).
  rewrite rename_nf_eqb; [apply lift_renaming_injective|exact hne].
Qed.

End Discriminator.

(** ** Uniqueness of deep type normal forms

    In any extension of the context of an irrelevant singleton match, the
    deep type normal forms of a type are unique.  This is
    [PCUICNormalCaseConsistency.deep_type_unique_with_unit] with the match's
    own scrutinee in place of the [ProofUnit] constructor, and its irrelevant
    inductive type in place of [ProofUnit] itself. *)

Section Uniqueness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context {Γ : context} {ci : case_info} {p : predicate term} {c : term}
  {brs : list (branch term)}.
Context (d : irrelevant_case_data Σ Γ ci p c brs).
Context (hass : assumption_context (ind_params d.(ic_mdecl) ,,, ind_indices d.(ic_idecl)))
  (hargs : assumption_context (cstr_args d.(ic_cdecl))).
Context (Ξ : context) (wfΞ : wf_local Σ (Γ ,,, Ξ)).

Let Δ := Γ ,,, Ξ.

(** With an inhabitant of [A]: the constant motive [A -> Type₁] and the
    branch [fun _ => Prop], applied to the inhabitant.  Unequal forms of [A]
    make the application a neutral type, while iota and beta equate it to
    [Prop]; constructor injectivity forbids that. *)
Lemma deep_type_unique_inhabited_disc A a n n' s s' :
  typing Σ Δ a A -> deep_type Σ Δ A n s -> deep_type Σ Δ A n' s' ->
  normal_form_eqb Σ n n' = true.
Proof.
  intros ha hn hn'.
  destruct (normal_form_eqb Σ n n') eqn:en; [reflexivity|].
  exfalso.
  pose proof (deep_type_typing _ _ _ _ _ hn) as hA.
  pose (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort s |}).
  assert (hj : lift_typing typing Σ Δ (j_vass_s na A s)).
  { exact (tt, existT _ s (hA, conj eq_refl eq_refl)). }
  assert (hj' : lift_typing typing Σ Δ (j_vass na A)).
  { exact (tt, existT _ s (hA, conj I eq_refl)). }
  assert (wfA : wf_local Σ (Δ ,, vass na A)) by (constructor; assumption).
  pose (T := tProd na A (tSort (Sort.super sProp))).
  pose (S := Sort.sort_of_product s (Sort.super (Sort.super sProp))).
  assert (hs : typing Σ (Δ ,, vass na A) (tSort sProp) (tSort (Sort.super sProp)))
    by (apply type_Sort; [exact wfA|exact I]).
  assert (hss : typing Σ (Δ ,, vass na A)
      (tSort (Sort.super sProp)) (tSort (Sort.super (Sort.super sProp))))
    by (apply type_Sort; [exact wfA|now apply wf_sort_super]).
  assert (hT : typing Σ Δ T (tSort S)) by (exact (type_Prod Σ Δ na A _ _ _ hj hss)).
  pose (b := tLambda na A (tSort sProp)).
  assert (hb : typing Σ Δ b T) by (exact (type_Lambda Σ Δ na A _ _ hj' hs)).
  assert (ns : deep_type Σ (Δ ,, vass na A) (tSort (Sort.super sProp))
      (nfSort (Sort.super sProp)) (Sort.super (Sort.super sProp))).
  { eapply dn_type_red; [|now apply dn_type_sort].
    apply dn_red_type; [exact hss|apply dn_red_refl|apply dn_whnf_sort|now apply cumul_Refl]. }
  pose (nf := nfProd (relevance_of_sort s) n (nfSort (Sort.super sProp))).
  pose (nf' := nfProd (relevance_of_sort s) n' (nfSort (Sort.super sProp))).
  assert (r : normal_derivation Σ (nj_red_type Δ T T S)).
  { apply dn_red_type; [exact hT|apply dn_red_refl|apply dn_whnf_prod|now apply cumul_Refl]. }
  assert (nT : deep_type Σ Δ T nf S).
  { eapply dn_type_red; [exact r|]. eapply dn_type_prod; [exact hT|exact hn|exact ns]. }
  assert (nT' : deep_type Σ Δ T nf' S).
  { eapply dn_type_red; [exact r|]. eapply dn_type_prod; [exact hT|exact hn'|exact ns]. }
  assert (ne : normal_form_eqb Σ nf nf' = false).
  { unfold nf, nf'. cbn [normal_form_eqb]. rewrite en andb_false_r. reflexivity. }
  pose proof (wn := disc_whne d hass hargs Ξ wfΞ T S hT b hb nT nT' ne).
  pose proof (ht := disc_typing d hass hargs Ξ wfΞ T S hT b hb).
  pose proof (cs := disc_conv d hass hargs Ξ wfΞ T S hT b hb).
  set (tm := disc_term d Ξ T S b) in wn, ht, cs.
  assert (happ : typing Σ Δ (tApp tm a) (tSort (Sort.super sProp)))
    by (exact (type_App Σ Δ tm na A _ S a hT ht ha)).
  assert (wapp : whne Σ Δ (tApp tm a)) by (apply dn_whne_app; [exact wn|reflexivity]).
  assert (ce : cumulSpec0 typing Σ Δ Conv (tApp tm a) (tSort sProp)
      (tSort (Sort.super sProp))).
  { eapply cumul_Trans; [exact (typing_closed_context ha)| |].
    - exact (cumul_App typing Σ Δ Conv tm b a a na A _ S hT cs
        (cumul_Refl typing Σ Δ Conv _ _ ha)).
    - exact (cumul_beta typing Σ Δ Conv na A (tSort sProp) a
        (tSort (Sort.super sProp)) (Sort.super (Sort.super sProp)) hj' hs hss ha). }
  pose proof (hInj Δ Conv (tSort sProp) (tApp tm a)
    (Sort.super sProp) (Sort.super sProp) (Sort.super sProp)
    (dn_whnf_sort Σ Δ sProp) (dn_whnf_ne Σ Δ _ wapp)
    (type_Sort Σ Δ sProp wfΞ I) happ (cumul_Sym typing Σ Δ Conv _ _ _ ce)) as ag.
  dependent destruction ag.
  - destruct (mkApps_nisApp (eq_sym H) eq_refl) as [e _]. discriminate e.
  - now eapply deep_whne_not_sort.
Qed.

(** Any [A] embeds in the inhabited type [A -> s₀], where [s₀] is the sort
    of the scrutinee's irrelevant inductive type: that type, lifted, is an
    inhabitant.  The sort annotations of the two derivations may differ. *)
Lemma deep_type_unique_disc A n n' s s' :
  deep_type Σ Δ A n s -> deep_type Σ Δ A n' s' ->
  normal_form_eqb Σ n n' = true.
Proof.
  intros hn hn'.
  pose proof (deep_type_typing _ _ _ _ _ hn) as hA.
  destruct (disc_irrelevant d Ξ wfΞ) as [s0 [hI _]].
  set (I0 := mkApps _ _) in hI.
  pose (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort s |}).
  assert (hj : lift_typing typing Σ Δ (j_vass_s na A s)).
  { exact (tt, existT _ s (hA, conj eq_refl eq_refl)). }
  assert (hj' : lift_typing typing Σ Δ (j_vass na A)).
  { exact (tt, existT _ s (hA, conj I eq_refl)). }
  assert (wfA : wf_local Σ (Δ ,, vass na A)) by (constructor; assumption).
  pose (T := tProd na A (tSort s0)).
  pose (S := Sort.sort_of_product s (Sort.super s0)).
  assert (wfs0 : wf_sort Σ s0) by exact (typing_wf_sort wfΣ hI).
  assert (hs : typing Σ (Δ ,, vass na A) (tSort s0) (tSort (Sort.super s0)))
    by (apply type_Sort; [exact wfA|exact wfs0]).
  assert (hT : typing Σ Δ T (tSort S)) by (exact (type_Prod Σ Δ na A _ _ _ hj hs)).
  pose (b := tLambda na A (lift0 1 I0)).
  assert (hb : typing Σ Δ b T).
  { apply type_Lambda; [exact hj'|].
    exact (weakening Σ Δ [vass na A] _ _ wfΣ wfA hI). }
  assert (ns : deep_type Σ (Δ ,, vass na A) (tSort s0) (nfSort s0) (Sort.super s0)).
  { eapply dn_type_red; [|now apply dn_type_sort].
    apply dn_red_type; [exact hs|apply dn_red_refl|apply dn_whnf_sort|now apply cumul_Refl]. }
  pose (nf := nfProd (relevance_of_sort s) n (nfSort s0)).
  pose (nf' := nfProd (relevance_of_sort s) n' (nfSort s0)).
  assert (r : normal_derivation Σ (nj_red_type Δ T T S)).
  { apply dn_red_type; [exact hT|apply dn_red_refl|apply dn_whnf_prod|now apply cumul_Refl]. }
  assert (nT : deep_type Σ Δ T nf S).
  { eapply dn_type_red; [exact r|]. eapply dn_type_prod; [exact hT|exact hn|exact ns]. }
  assert (nT' : deep_type Σ Δ T nf' S).
  { eapply dn_type_red; [exact r|]. eapply dn_type_prod; [exact hT|exact hn'|exact ns]. }
  pose proof (deep_type_unique_inhabited_disc T b nf nf' S S hb nT nT') as e.
  unfold nf, nf' in e. cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e _]. now apply andb_true_iff in e as [_ e].
Qed.

End Uniqueness.

(** ** The consistency of the deep test

    Two derivations of the same irrelevant singleton match compare the same
    two types, since the indices are part of the syntax of the match; their
    deep normal forms are unique, so the tests agree.  The let-free
    telescopes are the standing restriction of the branch type's spine, and
    constructor injectivity is Property 1. *)
Theorem irrelevant_case_test_consistent_of {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ}
    (hIndLF : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
       assumption_context (ind_params mdecl ,,, ind_indices idecl))
    (hCtorLF : forall ind k mdecl idecl cdecl,
       declared_constructor Σ (ind, k) mdecl idecl cdecl ->
       assumption_context (cstr_args cdecl))
    (hInj : DeepTypeCtorInjStatement Σ) : IrrelevantCaseTestConsistent Σ.
Proof.
  intros Γ ci p c brs d d' nl nr nl' nr' hl hr hl' hr'.
  pose proof (ec := irrelevant_case_context_unique d d').
  pose proof (er := irrelevant_case_right_unique d d').
  pose proof (el := irrelevant_case_left_unique d d'
                      (eq_trans (eq_sym (ic_pindices d)) (ic_pindices d'))).
  rewrite -ec -el in hl'. rewrite -ec -er in hr'.
  pose proof (hass := hIndLF _ _ _ (ic_declared d)).
  pose proof (hargs := hCtorLF _ _ _ _ _ (disc_declc d)).
  apply normal_form_eqb_compat.
  - exact (deep_type_unique_disc hInj d hass hargs _ (ic_context_wf d) _ _ _ _ _ hl hl').
  - exact (deep_type_unique_disc hInj d hass hargs _ (ic_context_wf d) _ _ _ _ _ hr hr').
Qed.
