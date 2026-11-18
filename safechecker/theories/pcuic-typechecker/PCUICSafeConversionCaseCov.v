(* Distributed under the terms of the MIT license. *)
(** * Two stuck matches on a block with a variance: what the weak clause gives

    The agreement of two convertible stuck matches ([dna_case]) relates the
    parameters of a block with [ind_cov = Some v] only by [ind_args_chain],
    and the instances only by the variance (TO_REVIEW notes 198.1 and 201).
    The lemmas below read what the comparison view needs from the
    conversion of the two scrutinees and the typing of both matches:
    the chain of the two nodes, by unicity of typing, and, when the block
    has no [ind_var] variance, the old walk of the parameters and the
    equality of the instances. *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize PCUICPosition PCUICReflect PCUICEquality
  PCUICCtxInst PCUICContextSubst PCUICGlobalEnv PCUICConversionBoundary
  PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICConversionChain PCUICClosedTyp
  PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICOnFreeVars PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr
  PCUICContextConversionTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound PCUICNormalSoundVariance
  PCUICNormalInjectivity PCUICNormalValueInjectivity PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICDeepNormalDeterminism PCUICNormalComplete PCUICComputationalNormalCertification
  PCUICNormalComparisonEquivalence.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence PCUICConstructorComparison PCUICRecursiveEtaOrder.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains.
From MetaRocq.PCUIC Require PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal PCUICErasedMovable PCUICErasedRaise PCUICQuotReductRetyping.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From Stdlib Require Import Init.Wf Arith.Wf_nat Logic.Eqdep_dec.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module EC := PCUICSafeConversionElChains.

Section CaseCovNodes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥).

(** The two nodes of two convertible scrutinees are chain related. *)
Lemma case_nodes_chain_of_scrutinees {Γ c c' X Y}
    (hc' : ∥ typing Σ Γ c' Y ∥)
    (converted : ∥ convSpec0 typing Σ Γ c c' X ∥) :
  ∥ Chain Σ Γ X Y ∥.
Proof.
  destruct wfΣ as [w], hc' as [hc'], converted as [converted]. apply sq.
  destruct (conv_typing w _ _ _ _ converted) as [_ hL].
  exact (typing_unique w _ _ _ _ hL hc').
Qed.

(** A chain of the two nodes retypes the right scrutinee at the left node. *)
Lemma case_right_scrutinee_of_chain {Γ c' X Y}
    (chain : ∥ Chain Σ Γ X Y ∥) (hc' : ∥ typing Σ Γ c' Y ∥) :
  ∥ typing Σ Γ c' X ∥.
Proof.
  destruct wfΣ as [w], chain as [chain], hc' as [hc']. apply sq.
  exact (chain_retype w (chain_sym chain) hc').
Qed.

(** On a block without [ind_var] variance, chain related nodes have equal
    instances and convertible arguments: the comparison of the old clause. *)
Lemma case_nodes_chain_novar {Γ i u u' args args' md id s s'}
    (declared : declared_inductive Σ i md id)
    (novar : ind_var i md id = None)
    (hL : ∥ typing Σ Γ (tInd i u args) (tSort s) ∥)
    (hR : ∥ typing Σ Γ (tInd i u' args') (tSort s') ∥)
    (chain : ∥ Chain Σ Γ (tInd i u args) (tInd i u' args') ∥) :
  ∥ cmp_universe_instance (eq_universe Σ) u u' ×
    conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ t v A) Γ args args'
      (List.rev (ind_telescope md id u)) ∥.
Proof.
  destruct wfΣ as [w], hInj as [inj], hNorm as [norm], hL as [hL], hR as [hR], chain as [chain].
  apply sq.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree w norm inj hL hR chain)
    as [(md0 & id0 & hd0 & cu1 & cu2 & eu & cc)|(md0 & id0 & v & hd0 & hv & rest)].
  - destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := w) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := w) hd0)) as [e0 e1]. subst md0 id0.
    split; assumption.
  - destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := w) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := w) hd0)) as [e0 e1]. subst md0 id0.
    congruence.
Qed.

(** On a block with an [ind_var] variance, chain related nodes have
    instances related by the variance. *)
Lemma case_nodes_chain_var {Γ i u u' args args' md id v s s'}
    (declared : declared_inductive Σ i md id)
    (var : ind_var i md id = Some v)
    (hL : ∥ typing Σ Γ (tInd i u args) (tSort s) ∥)
    (hR : ∥ typing Σ Γ (tInd i u' args') (tSort s') ∥)
    (chain : ∥ Chain Σ Γ (tInd i u args) (tInd i u' args') ∥) :
  ∥ cmp_universe_instance_variance (eq_universe Σ) v u u' ∥.
Proof.
  destruct wfΣ as [w], hInj as [inj], hNorm as [norm], hL as [hL], hR as [hR], chain as [chain].
  apply sq.
  exact (EC.ind_nodes_goal w norm inj declared var hL hR chain).1.
Qed.

End CaseCovNodes.

(** ** The contexts of two matches on a block with a variance

    The predicate contexts and the branch contexts of the two matches
    are instances of the same declared contexts at parameters that are
    only chain related.  The conversion of the scrutinees gives the
    transports between them, both ways ([case_nodes_agree], then
    [pred_ctx_ids_cov] and [branch_ctx_ids_cov]). *)
Section CaseCovMoves.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥)
  (hNorm : ∥ C.DeepNormalizationIn Σ ∥)
  (hUp : ∥ PCUICUpInjectivityStatement.UpInjectivity Σ ∥).

Import PCUICCaseCovSound.

Definition body_flags (Φ : context) : list bool := map (fun d => match d.(decl_body) with Some _ => true | None => false end) Φ.

Lemma shape_of_body_flags (Γ Φ Φ' : context) :
  body_flags Φ = body_flags Φ' -> PCUICNormalSound.normal_ctx_shape (Γ ,,, Φ) (Γ ,,, Φ').
Proof.
  induction Φ as [|d Φ IH] in Φ' |- *; destruct Φ' as [|d' Φ']; cbn; intro e; try discriminate e.
  - apply PCUICNormalSound.normal_ctx_shape_refl.
  - injection e as e0 e. constructor; [|exact (IH _ e)].
    destruct (decl_body d), (decl_body d'); cbn in e0; try discriminate e0; split; congruence.
Qed.

Lemma body_flags_subst_context s k (Φ : context) : body_flags (subst_context s k Φ) = body_flags Φ.
Proof.
  induction Φ as [|d Φ IH]; [reflexivity|]. rewrite subst_context_snoc. cbn. f_equal; [|exact IH].
  destruct d as [na [b|] ty]; reflexivity.
Qed.

Lemma body_flags_subst_instance u (Φ : context) : body_flags (subst_instance u Φ) = body_flags Φ.
Proof.
  induction Φ as [|d Φ IH]; [reflexivity|]. cbn. f_equal; [|exact IH].
  destruct d as [na [b|] ty]; reflexivity.
Qed.

Lemma body_flags_alpha (Φ Φ' : context) : eq_context_upto_names Φ Φ' -> body_flags Φ = body_flags Φ'.
Proof.
  intro h. induction h as [|d d' Φ Φ' hd h IH]; [reflexivity|]. cbn. f_equal; [|exact IH].
  destruct hd; reflexivity.
Qed.

Lemma body_flags_inst_case pars u (Φ : context) : body_flags (inst_case_context pars u Φ) = body_flags Φ.
Proof. unfold inst_case_context. rewrite body_flags_subst_context, body_flags_subst_instance. reflexivity. Qed.

Lemma case_cov_nodes_over {Γ ci p p' c c' brs brs' md id v T T'}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (cov : ind_cov ci.(ci_ind) md id = Some v)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') T' ∥)
    (scrutinees : ∥ convSpec0 typing Σ Γ c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥) :
  ∥ nodes_over (Σ := Σ) Γ ci.(ci_ind) md id p.(puinst) p'.(puinst) p.(pparams) p'.(pparams)
    × nodes_over (Σ := Σ) Γ ci.(ci_ind) md id p'.(puinst) p.(puinst) p'.(pparams) p.(pparams) ∥.
Proof.
  destruct (case_node_data wfΣ declared ht) as [[hret [hc [hside hbr]]]].
  destruct (case_node_data wfΣ declared hu) as [[hret' [hc' [hside' hbr']]]].
  destruct wfΣ as [w], hInj as [inj], hNorm as [norm], hUp as [up], scrutinees as [scrutinees].
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hix hps].
  pose proof hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hix' hps'].
  destruct (case_nodes_agree w norm inj up declared cov
    (PCUICCases.wf_predicate_length_pars wpred) (PCUICCases.wf_predicate_length_pars wpred')
    hc hc' scrutinees) as [_ [_ [over over']]].
  exact (sq (over, over')).
Qed.

Lemma case_cov_predicate_ctx_moves {Γ ci p p' c c' brs brs' md id v T T'}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (cov : ind_cov ci.(ci_ind) md id = Some v)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') T' ∥)
    (scrutinees : ∥ convSpec0 typing Σ Γ c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥) :
  ∥ EC.ctx_moves (Σ := Σ) (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p') ∥.
Proof.
  destruct (case_cov_nodes_over declared cov ht hu scrutinees) as [[over over']].
  destruct (case_node_data wfΣ declared ht) as [[hret [hc [hside hbr]]]].
  destruct (case_node_data wfΣ declared hu) as [[hret' [hc' [hside' hbr']]]].
  destruct (case_predicate_cache wfΣ declared ht) as [alpha].
  destruct (case_predicate_cache wfΣ declared hu) as [alpha'].
  destruct (case_scrutinee_sorting wfΣ declared ht) as [sL].
  destruct (case_scrutinee_sorting wfΣ declared hu) as [sR].
  destruct wfΣ as [w], hInj as [inj], hNorm as [norm], hUp as [up].
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hix hps].
  pose proof hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hix' hps'].
  pose proof (typing_wf_local hret) as wfL. pose proof (typing_wf_local hret') as wfR.
  pose proof (pred_ctx_ids_cov w declared cov over wpred wpred' alpha alpha' wfL sL sR) as ids.
  pose proof (pred_ctx_ids_cov w declared cov over' wpred' wpred alpha' alpha wfR sR sL) as ids'.
  apply sq. refine ((ids_transport w ids', (ids_transport w ids, (wfL, _))), wfR).
  rewrite (case_predicate_context_eq (ci := ci.(ci_ind)) (mdecl := md) (idecl := id) (p := p) alpha).
  rewrite (case_predicate_context_eq (ci := ci.(ci_ind)) (mdecl := md) (idecl := id) (p := p') alpha').
  apply shape_of_body_flags. unfold PCUICCases.inst_case_predicate_context.
  rewrite !body_flags_inst_case.
  exact (eq_trans (body_flags_alpha _ _ alpha) (eq_sym (body_flags_alpha _ _ alpha'))).
Qed.


(** The move between the two branch contexts of one constructor, at a
    block with a variance. *)
Lemma case_cov_branch_ctx_moves {Γ} {ci : case_info}
    {md id v p p' c c' brs brs' T U i cdecl br br'}
    (hd : ∥ declared_constructor Σ (ci.(ci_ind), i) md id cdecl ∥)
    (cov : ind_cov ci.(ci_ind) md id = Some v)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
    (scrutinees : ∥ convSpec0 typing Σ Γ c c'
        (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (judgeL : ∥ branch_judgement (Σ := Σ) Γ ci md id p p.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
      i cdecl br ∥)
    (judgeR : ∥ branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
      i cdecl br' ∥) :
    ∥ EC.ctx_moves (Σ := Σ)
        (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cdecl).1)
        (Γ ,,, (case_branch_type ci.(ci_ind) md id p' br'
          (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i cdecl).1) ∥.
Proof.
  destruct hd as [hdc].
  destruct (case_cov_nodes_over (proj1 hdc) cov ht hu scrutinees) as [[over over']].
  destruct (case_node_data wfΣ (proj1 hdc) ht) as [[hret [hc [hside hbr]]]].
  destruct (case_node_data wfΣ (proj1 hdc) hu) as [[hret' [hc' [hside' hbr']]]].
  destruct (case_scrutinee_sorting wfΣ (proj1 hdc) ht) as [sL].
  destruct (case_scrutinee_sorting wfΣ (proj1 hdc) hu) as [sR].
  pose proof wfΣ as [w]. destruct hInj as [inj], hNorm as [norm].
  destruct judgeL as [[alphaL [wfL _]]].
  destruct judgeR as [[alphaR [wfR _]]]. apply sq.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hix hps].
  pose proof hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hix' hps'].
  pose proof (PCUICCases.wf_predicate_length_pars wpred) as hlp.
  pose proof (PCUICCases.wf_predicate_length_pars wpred') as hlp'.
  unfold case_branch_type, case_branch_type_gen in *. cbn [fst snd] in *.
  change (case_branch_context_gen ci md (pparams p) (puinst p) (forget_types (bcontext br)) cdecl)
    with (case_branch_context ci md p (forget_types (bcontext br)) cdecl) in *.
  change (case_branch_context_gen ci md (pparams p') (puinst p') (forget_types (bcontext br')) cdecl)
    with (case_branch_context ci md p' (forget_types (bcontext br')) cdecl) in *.
  rewrite (PCUICRenameTyp.case_branch_context_eq alphaL) in wfL |- *.
  rewrite (PCUICRenameTyp.case_branch_context_eq alphaR) in wfR |- *.
  pose proof (ids := branch_ctx_ids_cov w norm inj hdc cov over hlp hlp' sL sR alphaL alphaR wfL wfR).
  pose proof (ids' := branch_ctx_ids_cov w norm inj hdc cov over' hlp' hlp sR sL alphaR alphaL wfR wfL).
  refine ((ids_transport w ids', (ids_transport w ids, (wfL, _))), wfR).
  apply shape_of_body_flags. unfold inst_case_branch_context.
  rewrite !body_flags_inst_case.
  exact (eq_trans (body_flags_alpha _ _ alphaL) (eq_sym (body_flags_alpha _ _ alphaR))).
Qed.

(** The right branch's body, read at the LEFT branch's context and type,
    at a block with a variance (TO_REVIEW note 201.3): the body is moved
    along the transport of the two branch contexts and retyped along the
    chain of the two branch types. *)
Lemma branch_body_moved_cov {Γ} {ci : case_info}
    {md id v p p' c c' brs brs' T U i cdecl br br'}
    (hd : ∥ declared_constructor Σ (ci.(ci_ind), i) md id cdecl ∥)
    (cov : ind_cov ci.(ci_ind) md id = Some v)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
    (scrutinees : ∥ convSpec0 typing Σ Γ c c'
        (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (returns : ∥ convSpec0 typing Σ
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
        (tUp p.(psort) (Sort.sup p.(psort) p'.(psort)) p.(preturn))
        (tUp p'.(psort) (Sort.sup p.(psort) p'.(psort)) p'.(preturn))
        (tSort (Sort.sup p.(psort) p'.(psort))) ∥)
    (common : ∥ ∑ s, leq_sort (global_ext_constraints Σ) s p.(psort) ×
        leq_sort (global_ext_constraints Σ) s p'.(psort) ∥)
    (judgeL : ∥ branch_judgement (Σ := Σ) Γ ci md id p p.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
      i cdecl br ∥)
    (judgeR : ∥ branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
      i cdecl br' ∥)
    (h : ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p' br'
          (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
          i cdecl).1)
        br'.(bbody)
        (case_branch_type ci.(ci_ind) md id p' br'
          (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
          i cdecl).2 ∥) :
    ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
          i cdecl).1)
        br'.(bbody)
        (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
          i cdecl).2 ∥.
Proof.
  destruct hd as [hdc].
  destruct (case_cov_nodes_over (proj1 hdc) cov ht hu scrutinees) as [[over over']].
  destruct (case_node_data wfΣ (proj1 hdc) ht) as [[hret [hc [hside hbr]]]].
  destruct (case_node_data wfΣ (proj1 hdc) hu) as [[hret' [hc' [hside' hbr']]]].
  destruct (case_scrutinee_sorting wfΣ (proj1 hdc) ht) as [sL].
  destruct (case_scrutinee_sorting wfΣ (proj1 hdc) hu) as [sR].
  pose proof wfΣ as [w]. destruct hInj as [inj], hNorm as [norm], hUp as [up].
  destruct common as [[s0 [l0 l0']]].
  destruct (PCUICNormalSound.leq_sort_sup_of_common _ s0 _ _ l0 l0') as [hleL hleR].
  pose proof (hV := wf_sort_sup (typing_wf_sort w hret) (typing_wf_sort w hret')).
  destruct judgeL as [[alphaL [wfL [bodyL sortedL]]]].
  destruct judgeR as [[alphaR [wfR [bodyR sortedR]]]].
  destruct h as [hbody], returns as [returns]. apply sq.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hix hps].
  pose proof hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hix' hps'].
  pose proof (PCUICCases.wf_predicate_length_pars wpred) as hlp.
  pose proof (PCUICCases.wf_predicate_length_pars wpred') as hlp'.
  pose proof (chain := branch_types_chain w norm inj up hdc cov over over' hret hside hc
    hret' hside' hc' alphaL alphaR wfL wfR hV hleL hleR returns).
  cbn zeta in chain.
  refine (chain_retype w (chain_sym chain) _).
  clear chain.
  unfold case_branch_type, case_branch_type_gen in *. cbn [fst snd] in *.
  change (case_branch_context_gen ci md (pparams p) (puinst p) (forget_types (bcontext br)) cdecl)
    with (case_branch_context ci md p (forget_types (bcontext br)) cdecl) in *.
  change (case_branch_context_gen ci md (pparams p') (puinst p') (forget_types (bcontext br')) cdecl)
    with (case_branch_context ci md p' (forget_types (bcontext br')) cdecl) in *.
  rewrite (PCUICRenameTyp.case_branch_context_eq alphaL) in wfL |- *.
  rewrite (PCUICRenameTyp.case_branch_context_eq alphaR) in wfR, hbody.
  pose proof (ids := branch_ctx_ids_cov w norm inj hdc cov over' hlp' hlp sR sL alphaR alphaL wfR wfL).
  exact ((ids_transport w ids).2.1 [] _ _ hbody).
Qed.

(** Two stuck matches on a block with a variance, compared as the weak
    clause of [dna_case] asks (TO_REVIEW notes 198.1 and 201.3): the
    scrutinees convert at the left node, the returns convert once raised to
    the supremum of their sorts, the branches convert in the left
    contexts.  The parameters and the instances are not asked: their
    agreement follows from the conversion of the scrutinees
    ([case_nodes_agree]). *)
Lemma case_cov_raised_conversion {Γ ci p p' c c' brs brs' md id v T T'}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (cov : ind_cov ci.(ci_ind) md id = Some v)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') T' ∥)
    (scrutinees : ∥ convSpec0 typing Σ Γ c c'
        (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (returns : ∥ convSpec0 typing Σ
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
        (tUp p.(psort) (Sort.sup p.(psort) p'.(psort)) p.(preturn))
        (tUp p'.(psort) (Sort.sup p.(psort) p'.(psort)) p'.(preturn))
        (tSort (Sort.sup p.(psort) p'.(psort))) ∥)
    (common : ∥ ∑ s, leq_sort (global_ext_constraints Σ) s p.(psort) ×
        leq_sort (global_ext_constraints Σ) s p'.(psort) ∥)
    (branches : ∥ ∑ typs, conv_branches
        (fun Ξ x y B => convSpec0 typing Σ Ξ x y B) Γ p brs brs' typs ∥) :
    ∥ convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') T ∥.
Proof.
  destruct (case_node_data wfΣ hd ht) as [[hret [hc [hside hbr]]]].
  destruct (case_node_data wfΣ hd hu) as [[hret' [hc' [hside' hbr']]]].
  pose proof wfΣ as [w]. destruct hInj as [inj], hNorm as [norm], hUp as [up].
  destruct scrutinees as [scrutinees], returns as [returns], common as [[s0 [l0 l0']]].
  destruct branches as [[typs branches]], ht as [ht]. apply sq.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hix hps].
  pose proof hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hix' hps'].
  destruct (case_nodes_agree w norm inj up hd cov (PCUICCases.wf_predicate_length_pars wpred)
    (PCUICCases.wf_predicate_length_pars wpred') hc hc' scrutinees) as [hcmp [hidx [over over']]].
  destruct (PCUICNormalSound.leq_sort_sup_of_common _ s0 _ _ l0 l0') as [hleL hleR].
  pose proof (hV := wf_sort_sup (typing_wf_sort w hret) (typing_wf_sort w hret')).
  pose proof (hallowed := PCUICNormalSound.is_allowed_ind_elimination_sup _ _ _ hal hal').
  refine (conversion_retype w _ ht).
  exact (case_cov_conv w norm inj up hd cov over over' hcmp hret hside hbr hc hret' hside' hbr' hc'
    hidx scrutinees hV hleL hleR hallowed returns branches).
Qed.

End CaseCovMoves.
