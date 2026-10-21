(* Distributed under the terms of the MIT license. *)
(** * WP-V4 (part D): the singleton step ([vsingleton], plan §2.5)

    The value-level copy of [template_case_step]'s [Irrelevant] branch: an
    irrelevant case with one constructor and one branch eliminating into
    any sort reduces, when the guard accepts, to its branch at the field
    projections ([cumul_iota_irrel], [irrelevant_iota_step_comparison_sound]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst PCUICEquality
  PCUICSubslet PCUICCases PCUICIrrelevantIota PCUICIrrelevantFields PCUICCaseInstantiation PCUICBranchInstantiation
  PCUICSigmaCalculus PCUICClosed PCUICAnnotatedSpine PCUICProjectionConversion.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp.
From MetaRocq.PCUIC Require Import PCUICProofSubstitution PCUICAnnotatedBeta.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete PCUICDeepNormal
  PCUICContextSelfInstantiation PCUICConstructorObserver PCUICUnivSubstitutionConv PCUICInstConv.
From MetaRocq.PCUIC Require Import PCUICInstDef.
Local Open Scope sigma_scope.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionComparison TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionPositive TemplateConversionEnvironment TemplateConversionContexts
  TemplateConversionCase TemplateConversionCaseSimulation PCUICConstructorType TemplateCaseTyping
  PCUICCaseParameters TemplateCaseCompleteness.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundD (L : VALUE_ENGINE).
Module Import VD := ValueDriverSound L.

Section D.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation vctx_ok := (@vctx_ok cf Σ declarations).
Local Abbreviation holds := (@L.holds cf Σ declarations).
Local Abbreviation holds_clos := (@L.holds_clos cf Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf Σ declarations P).
Local Abbreviation origin := (@L.origin cf Σ declarations).

(** ** Frames congruence: a head converted under its frames *)
Lemma frames_congr {Γ x K t} (fr : frames_of Γ x K t) :
  forall y, (forall A, typing Σ Γ x A -> cumulSpec0 typing Σ Γ Conv x y A) ->
  ∑ t', frames_of Γ y K t' × (forall T, typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t t' T).
Proof.
  induction fr as [x|x vs args K t hvs fr ih|x p u pars s K t fr ih
    |x fixapp na sA sB A B f K t hf fr ih|x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fr ih];
    intros y hxy.
  - exists y. split; [constructor|exact hxy].
  - destruct (ih (mkApps y args) (ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ x y args hxy)) as [t' [fr' conv]].
    exists t'. split; [econstructor; [exact hvs|exact fr']|exact conv].
  - destruct (ih (tProj p u pars s y)
      (fun A h => ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ h hxy)) as [t' [fr' conv]].
    exists t'. split; [econstructor; exact fr'|exact conv].
  - destruct (ih (tApp na sA sB A B f y)
      (fun T h => ComputationalSoundness.app_argument_comparison_sound wfΣ h (hxy _ (annotated_app_argument h)))) as [t' [fr' conv]].
    exists t'. split; [econstructor; [exact hf|exact fr']|exact conv].
  - destruct (ih (tCase ci p y brs)
      (fun A h => ComputationalSoundness.case_scrutinee_comparison_sound wfΣ h hxy)) as [t' [fr' conv]].
    exists t'. split; [econstructor; [exact hd|exact hc|exact fr']|exact conv].
Qed.

(** ** The view of a held case head *)
Lemma case_view {Γ w t n0 ci u pars inv pn pred c brs K} :
  holds P Γ w t -> L.whnf n0 P w = Some w ->
  L.view P w = (HCase ci u pars (Some inv) pn pred c brs, K) ->
  ∥ ∑ p c0 brs0 mdecl idecl B, (u = p.(puinst)) × (pn = map decl_name p.(pcontext)) ×
    typing Σ Γ (tCase ci p c0 brs0) B × declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    @L.case_of cf Σ declarations P Γ ci p brs0 mdecl idecl pars inv pred brs × holds P Γ c c0 ×
    holds P Γ (L.head P w) (tCase ci p c0 brs0) × frames_of Γ (tCase ci p c0 brs0) K t ∥.
Proof.
  intros held fixed vw.
  destruct (L.view_holds env n0 P Γ w t _ _ held fixed vw) as [[vo] _].
  inversion vo as [x B h K' hv hh tx hx fr| |]; subst.
  inversion hh; subst.
  match goal with hd : declared_inductive _ _ _ _, X : L.case_of _ _ _ _ _ _ _ _ _ _ _, hc : L.holds _ _ _ _ c _ |- _ =>
    exact (sq (p; (c0; (brs0; (_; (_; (B; (eq_refl, (eq_refl, (tx, (hd, (X, (hc, (hx, fr)))))))))))))) end.
Qed.

(** ** Assumption telescopes: [ctx_inst] and [subslet] *)
Lemma ctx_inst_subslet_assum {Γ Δ args} :
  wf_local Σ (Γ ,,, Δ) -> assumption_context Δ ->
  ctx_inst (typing Σ) Γ args (List.rev Δ) -> subslet Σ Γ (List.rev args) Δ.
Proof.
  intros w a ci.
  pose proof (sl := ctx_inst_subslet (wfΣ := wfΣ) w ci).
  pose proof (len := ctx_inst_length ci).
  rw context_assumptions_rev (context_assumptions_context a) in len.
  pose proof (cs := ctx_inst_context_subst ci).
  pose proof (cs' := context_subst_assumption_context Δ args a (eq_sym len)).
  rw -(context_subst_fun cs cs'). exact sl.
Qed.

Lemma subslet_ctx_inst_assum {Γ Δ args} :
  wf_local Σ (Γ ,,, Δ) -> assumption_context Δ -> #|args| = #|Δ| ->
  subslet Σ Γ (List.rev args) Δ -> ctx_inst (typing Σ) Γ args (List.rev Δ).
Proof.
  intros w a len sl. apply (ctx_inst_of_smash (wfΣ := wfΣ) w).
  - now rw (context_assumptions_context a).
  - now rw (observer_smash_assumptions a []).
Qed.

Lemma assumption_context_lift_context n k Δ :
  assumption_context Δ -> assumption_context (lift_context n k Δ).
Proof.
  induction 1; rw ?lift_context_snoc; constructor; assumption.
Qed.

(** A walk of an assumption telescope, weakened at the end of the context. *)
Lemma ctx_inst_lift_end {Γ Δ Ξ args} :
  wf_local Σ (Γ ,,, Ξ) -> wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) ->
  assumption_context Ξ ->
  ctx_inst (typing Σ) Γ args (List.rev Ξ) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (map (lift0 #|Δ|) args) (List.rev (lift_context #|Δ| 0 Ξ)).
Proof.
  intros wΞ wΔ wΔΞ a ci.
  pose proof (sl := ctx_inst_subslet_assum wΞ a ci).
  pose proof (sl' := self_instantiation_subslet_lift (wfΣ := wfΣ) wΔ sl).
  pose proof (len := ctx_inst_length ci).
  rw context_assumptions_rev (context_assumptions_context a) in len.
  apply (subslet_ctx_inst_assum wΔΞ (assumption_context_lift_context _ _ _ a)).
  - now rw length_map lift_context_length.
  - now rw -map_rev.
Qed.

(** A declared telescope [params ,,, Ξ] walked by an instance of its
    parameters followed by the variables of the instantiated [Ξ]. *)
Lemma inst_self_walk {Γ params Ξ pars} :
  assumption_context params -> assumption_context Ξ ->
  wf_local Σ (params ,,, Ξ) ->
  wf_local Σ Γ ->
  ctx_inst (typing Σ) Γ pars (List.rev params) ->
  wf_local Σ (Γ ,,, subst_context (List.rev pars) 0 Ξ) ->
  ctx_inst (typing Σ) (Γ ,,, subst_context (List.rev pars) 0 Ξ)
    (map (lift0 #|Ξ|) pars ++ to_extended_list (subst_context (List.rev pars) 0 Ξ))
    (List.rev (params ,,, Ξ)).
Proof.
  intros hp hΞ wPΞ wΓ parameters wI.
  set (I := subst_context (List.rev pars) 0 Ξ).
  pose proof (closedPΞ := closed_wf_local wfΣ wPΞ).
  rw closedn_ctx_app in closedPΞ. move/andP: closedPΞ => [closedP closedΞ].
  pose proof (wP := (All_local_env_app_inv wPΞ).1).
  pose proof (len := ctx_inst_length parameters).
  rw context_assumptions_rev (context_assumptions_context hp) in len.
  assert (lenI : #|I| = #|Ξ|) by (unfold I; now rw subst_context_length).
  pose proof (wΓP := weaken_wf_local (wfΣ := wfΣ) Γ wΓ wP).
  pose proof (wIP := weaken_wf_local (wfΣ := wfΣ) (Γ ,,, I) wI wP).
  rw -(closed_ctx_lift #|I| 0 params closedP) in wIP.
  pose proof (c1 := ctx_inst_lift_end wΓP wI wIP hp parameters).
  rw (closed_ctx_lift #|I| 0 params closedP) in c1.
  rw /app_context rev_app_distr. rw lenI in c1.
  apply (ctx_inst_app c1).
  assert (sub : ctx_inst_sub c1 = List.rev (map (lift0 #|Ξ|) pars)).
  { pose proof (len' := ctx_inst_length c1).
    rw context_assumptions_rev (context_assumptions_context hp) in len'.
    exact (context_subst_fun (ctx_inst_context_subst c1)
      (context_subst_assumption_context params _ hp (eq_sym len'))). }
  rw sub subst_telescope_subst_context.
  pose proof (self := ctx_inst_self (wfΣ := wfΣ) wI).
  assert (tel : subst_context (List.rev (map (lift0 #|Ξ|) pars)) 0 Ξ = lift_context #|I| 0 I).
  { unfold I. rw distr_lift_subst_context map_rev lenI.
    rw (closed_ctx_lift _ _ Ξ); [|reflexivity].
    rw List.length_rev len Nat.add_0_r. exact closedΞ. }
  rw tel. exact self.
Qed.

(** ** De Bruijn facts on assumption telescopes *)
Lemma reln_assum l k Δ : assumption_context Δ ->
  reln l k Δ = List.rev (map tRel (seq k #|Δ|)) ++ l.
Proof.
  intro a. induction a as [|na s0 t0 Δ a ih] in l, k |- *; [reflexivity|].
  cbn [reln length seq map List.rev vass decl_body]. rw ih.
  rw Nat.add_1_r -app_assoc. reflexivity.
Qed.

Lemma to_extended_list_k_assum Δ k : assumption_context Δ ->
  to_extended_list_k Δ k = List.rev (map tRel (seq k #|Δ|)).
Proof. intro a. unfold to_extended_list_k. rw (reln_assum [] k Δ a). apply app_nil_r. Qed.

Lemma rev_to_extended_list_assum Δ : assumption_context Δ ->
  List.rev (to_extended_list Δ) = map tRel (seq 0 #|Δ|).
Proof. intro a. unfold to_extended_list. rw (to_extended_list_k_assum Δ 0 a). apply List.rev_involutive. Qed.

Lemma nth_error_seq_lt s l n : n < l -> nth_error (seq s l) n = Some (s + n)%nat.
Proof.
  induction l as [|l ih] in s, n |- *; [lia|]. intro h.
  destruct n; cbn; [f_equal; lia|]. rw ih; [lia|]. f_equal. lia.
Qed.

(** Substituting the parameters (lifted over [k] variables) and the
    variables themselves is substituting the parameters under [k] binders. *)
Lemma subst_params_vars pars k t :
  closedn (k + #|pars|) t ->
  subst0 (map tRel (seq 0 k) ++ List.rev (map (lift0 k) pars)) t = subst (List.rev pars) k t.
Proof.
  intro cl. rw subst0_inst subst_inst_aux.
  apply (inst_ext_closed _ _ (k + #|pars|)); [|exact cl].
  intros x hx. rw up_Upn.
  destruct (Nat.ltb x k) eqn:lt.
  - apply Nat.ltb_lt in lt.
    rw subst_consn_lt; [rw length_app length_map length_seq; lia|].
    unfold subst_fn. rw nth_error_app1; [rw length_map length_seq; lia|].
    rw nth_error_map (nth_error_seq_lt 0 k x lt). cbn.
    rw Upn_subst_consn_lt; [lia|].
    rw subst_consn_lt; [rw idsn_length; lia|].
    unfold subst_fn. rw (nth_error_idsn_Some k x lt). reflexivity.
  - apply Nat.ltb_ge in lt.
    rw subst_consn_lt; [rw length_app length_map length_seq List.length_rev length_map; lia|].
    unfold subst_fn. rw nth_error_app2; [rw length_map length_seq; lia|].
    rw length_map length_seq -map_rev nth_error_map.
    rw Upn_subst_consn_lt; [rw List.length_rev; lia|].
    rw subst_consn_ge; [rw idsn_length; lia|].
    rw idsn_length. unfold subst_compose. cbn.
    unfold subst_fn.
    destruct (nth_error (List.rev pars) (x - k)) as [a|] eqn:e; cbn.
    + now rw lift0_inst.
    + apply nth_error_None in e. rw List.length_rev in e. lia.
Qed.

Lemma assumption_context_app_ctx Γ Δ :
  assumption_context Γ -> assumption_context Δ -> assumption_context (Γ ,,, Δ).
Proof. intros aΓ aΔ. induction aΔ; cbn; [exact aΓ|now constructor]. Qed.

(** The indices of the canonical constructor node: its declared indices at
    the parameters and the fields' variables. *)
Lemma cstr_node_indices_canonical {ind k0 md id cd u pars}
  (hd : declared_constructor Σ (ind, k0) md id cd)
  (hpa : assumption_context md.(ind_params)) (haa : assumption_context cd.(cstr_args))
  (len : #|pars| = #|md.(ind_params)|) :
  cstr_node_indices ind md cd u (map (lift0 #|cd.(cstr_args)|) pars ++ to_extended_list cd.(cstr_args)) =
  map (subst (List.rev pars) #|cd.(cstr_args)|)
    (map (expand_lets_k (ind_params md)@[u] #|cd.(cstr_args)|) (map (subst_instance u) cd.(cstr_indices))).
Proof.
  pose proof (closed := declared_constructor_closed_indices (wfΣ := wfΣ) hd).
  unfold cstr_node_indices.
  change (subst_instance u cd.(cstr_indices)) with (map (subst_instance u) cd.(cstr_indices)).
  rw !map_map_compose. apply map_ext_in. intros t ht. unfold Basics.compose.
  assert (atel : assumption_context (cstr_telescope ind md cd u)).
  { apply assumption_context_app_ctx; apply projection_assumption_context_instance; assumption. }
  rw (expand_lets_assumption_context _ _ atel).
  rw (expand_lets_k_assumption_context _ _ _ (projection_assumption_context_instance u _ hpa)).
  rw rev_app_distr (rev_to_extended_list_assum _ haa).
  apply subst_params_vars.
  rw closedn_subst_instance.
  pose proof (ct := proj1 (forallb_forall _ _) closed t ht).
  rw len Nat.add_comm. exact ct.
Qed.

(** ** The generated matches of irrelevant iota, typed from the branch
    argument walk ([PCUICIrrelevantIota]'s section with the walk as a
    hypothesis in place of the branch type's sorting, which a generic
    predicate does not have). *)

Section WalkMatches.
Context {Γ : context} {ci : case_info} {md : mutual_inductive_body}
  {id : one_inductive_body} {cd : constructor_body} {p : predicate term}
  {ps : sort} {indices : list term} {c : term} {br : branch term}.
Context (hd : declared_inductive Σ ci.(ci_ind) md id).
Context (hcd : nth_error id.(ind_ctors) 0 = Some cd).
Context (hrel : id.(ind_relevance) = Irrelevant).
Context (helim : forall s, is_allowed_ind_elimination id.(ind_kelim) s).
Let predctx := case_predicate_context ci.(ci_ind) md id p.
Let motive := case_motive predctx p.
Let cbctx := (case_branch_type ci.(ci_ind) md id p br motive 0 cd).1.
Context (hc : Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)).
Context (hside : case_side_conditions (fun Σ Γ => wf_local Σ Γ)
  typing Σ Γ ci p ps md id indices predctx).
Context (ha : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)).
Context (hwcb : wf_local Σ (Γ ,,, cbctx)).

Let bctx := cstr_branch_context ci.(ci_ind) md cd.
Let canonctx := inst_case_context p.(pparams) p.(puinst) bctx.
Let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant.
Definition w_projection_predicate X sx :=
  mk_predicate p.(pparams) p.(pindices) sx p.(puinst) p.(pcontext)
    (lift0 #|predctx| X).

Lemma w_projection_side_conditions X :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci_br
    (w_projection_predicate X sSProp) sSProp md id indices predctx.
Proof using All.
  destruct hside. constructor; try assumption; [apply helim|reflexivity|reflexivity].
Qed.

Lemma w_canonical_branch_alpha : eq_context_upto_names cbctx canonctx.
Proof using All.
  unfold cbctx. rw case_branch_type_fst (case_branch_context_eq ha).
  apply inst_case_context_alpha. exact ha.
Qed.

Lemma w_canonical_branch_wf : wf_local Σ (Γ ,,, canonctx).
Proof using All.
  eapply wf_local_alpha_context; [|exact hwcb].
  apply All2_app; [exact w_canonical_branch_alpha|reflexivity].
Qed.

Lemma w_canonical_branch_length : #|canonctx| = #|cd.(cstr_args)|.
Proof using Type. unfold canonctx, bctx. now len. Qed.

Definition w_projection_branch_args :=
  map (subst (List.rev p.(pparams)) #|cd.(cstr_args)|)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) #|cd.(cstr_args)|)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))) ++
  [tConstruct ci.(ci_ind) 0 p.(puinst)
    (map (lift0 #|cd.(cstr_args)|) p.(pparams) ++ to_extended_list cd.(cstr_args))].

Context (hwalk : ctx_inst (typing Σ) (Γ ,,, canonctx) w_projection_branch_args
    (List.rev (lift_context #|cd.(cstr_args)| 0 predctx))).

Lemma w_projection_branch_context X sx body :
  (case_branch_type ci.(ci_ind) md id (w_projection_predicate X sx)
    (mk_branch bctx body) (case_motive predctx (w_projection_predicate X sx)) 0 cd).1 = canonctx.
Proof using Type.
  rw case_branch_type_fst.
  assert (hh : eq_context_upto_names (mk_branch bctx body).(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd)) by reflexivity.
  rw (case_branch_context_eq hh).
  reflexivity.
Qed.

Lemma w_projection_branch_constant X sx body :
  Σ ;;; Γ |- X : tSort sx ->
  let bt := (case_branch_type ci.(ci_ind) md id (w_projection_predicate X sx)
    (mk_branch bctx body) (case_motive predctx (w_projection_predicate X sx)) 0 cd).2 in
  (Σ ;;; Γ ,,, canonctx |- bt : tSort sx) ×
  cumulSpec0 typing Σ (Γ ,,, canonctx) Conv bt
    (lift0 #|canonctx| X) (tSort sx).
Proof using All.
  intros hX bt.
  assert (hw : wf_local Σ (Γ ,,, canonctx ,,, lift_context #|cd.(cstr_args)| 0 predctx)).
  { rw -w_canonical_branch_length. apply weakening_wf_local; [|exact w_canonical_branch_wf].
    destruct hside; assumption. }
  pose proof (hx := weakening Σ Γ canonctx X (tSort sx) wfΣ w_canonical_branch_wf hX).
  pose proof (hh := annotated_constant_application hw hwalk hx).
  unfold bt, case_branch_type, case_branch_type_gen, case_motive, w_projection_predicate.
  cbn -[predctx lift_context app_spine].
  rw lift_it_mkLambda_or_LetIn. cbn -[predctx lift_context app_spine].
  rw lift_context_length in hh.
  assert (he : lift #|cd.(cstr_args)| (#|predctx| + 0) (lift0 #|predctx| X) =
    lift0 #|predctx| (lift0 #|canonctx| X)).
  { rw w_canonical_branch_length Nat.add_0_r. rw !simpl_lift; try lia.
    f_equal. lia. }
  rw he. exact hh.
Qed.

Lemma w_projection_wf_branch body : wf_branch cd (mk_branch bctx body).
Proof using Type.
  try clear hwalk.
  change (Forall2 (fun na d => eq_binder_annot na d.(decl_name))
    (forget_types bctx) cd.(cstr_args)).
  rw /bctx /cstr_branch_context /expand_lets_ctx /expand_lets_k_ctx /subst_context /lift_context
    !forget_types_fold_context_k /forget_types.
  induction (cstr_args cd); cbn; constructor; [reflexivity|assumption].
Qed.

Lemma w_projection_field_typing pre rest na A s :
  cbctx = pre ++ vass na sSProp A :: rest ->
  assumptions_prop rest -> subslet Σ Γ s rest ->
  Σ ;;; Γ ,,, rest |- A : tSort sSProp ->
  Σ ;;; Γ |- tCase ci_br (w_projection_predicate (subst0 s A) sSProp) c
    [mk_branch bctx (tRel #|pre|)] : subst0 s A.
Proof using All.
  intros he hp hs hA.
  set (X := subst0 s A).
  assert (hX : Σ ;;; Γ |- X : tSort sSProp)
    by exact (substitution (Δ := []) hs hA).
  pose proof (hv := proof_context_variable he hp hs hwcb hA).
  assert (halpha : eq_context_upto_names (Γ ,,, cbctx) (Γ ,,, canonctx)).
  { apply All2_app; [exact w_canonical_branch_alpha|reflexivity]. }
  pose proof (hv' := typing_alpha_context halpha w_canonical_branch_wf hv).
  rw (All2_length w_canonical_branch_alpha) in hv'.
  destruct (w_projection_branch_constant X sSProp (tRel #|pre|) hX) as [hbt hbeta].
  pose proof (hside' := w_projection_side_conditions X).
  assert (hm : Σ ;;; Γ ,,, predctx |- lift0 #|predctx| X : tSort sSProp).
  { exact (weakening Σ Γ predctx X (tSort sSProp) wfΣ
      ltac:(destruct hside; assumption) hX). }
  assert (hb : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci_br
    (w_projection_predicate X sSProp) sSProp md id
    (case_motive predctx (w_projection_predicate X sSProp)) [mk_branch bctx (tRel #|pre|)]).
  { constructor.
    - unfold wf_branches. rw (irrelevant_ind_singleton hd hrel helim hcd).
      constructor; [apply w_projection_wf_branch|constructor].
    - rw (irrelevant_ind_singleton hd hrel helim hcd).
      constructor; [|constructor]. split; [reflexivity|].
      cbn zeta. rw w_projection_branch_context. split; [exact w_canonical_branch_wf|].
      split; [|exact hbt].
      eapply type_Cumul; [exact hv'|exact hbt|]. apply cumul_Sym. exact hbeta. }
  pose proof (hi := case_predicate_ctx_inst (ci := ci_br) (p := w_projection_predicate X sSProp)
    (typing_wf_local hc) hd hside' hc).
  pose proof (hw := typing_wf_local hm).
  destruct (annotated_constant_application hw hi hX) as [hct hcst].
  assert (ht : Σ ;;; Γ |- tCase ci_br (w_projection_predicate X sSProp) c
    [mk_branch bctx (tRel #|pre|)] :
    case_type predctx (w_projection_predicate X sSProp) indices c).
  { exact (type_Case Σ Γ ci_br (w_projection_predicate X sSProp) c _ indices sSProp
      md id hd hm hc hside' hb hct). }
  eapply type_Cumul; [exact ht|exact hX|exact hcst].
Qed.

Let projections Δ := make_projections ci_br c p.(pparams) p.(pindices) p.(puinst)
  p.(pcontext) bctx cbctx Δ.

Lemma w_projections_subslet (Δ : context) :
  forall pre, cbctx = pre ++ Δ ->
  ∑ s, context_subst Δ (List.rev (projections Δ)) s × subslet Σ Γ s Δ.
Proof using All.
  induction Δ as [|[na [b|] A sd] rest ih]; intros pre he.
  - exists []. split; constructor.
  - destruct (ih (pre ++ [vdef na sd b A]) ltac:(rw he -app_assoc; reflexivity))
      as [s [hcs hs]].
    assert (hjd : lift_typing typing Σ (Γ ,,, rest) (j_decl_s (vdef na sd b A) (Some sd))).
    { pose proof (hw := hwcb). rw he /app_context -app_assoc in hw.
      exact (All_local_env_tip (All_local_env_app_inv hw).1).2. }
    exists (subst0 s b :: s). split.
    + exact (context_subst_def _ _ _ na sd b A hcs).
    + eapply cons_let_def; [exact hs|].
      exact (substitution (Δ := []) hs (unlift_TermTyp hjd)).
  - destruct (ih (pre ++ [vass na sd A]) ltac:(rw he -app_assoc; reflexivity))
      as [s [hcs hs]].
    pose proof (hp := irrelevant_branch_fields (p := p) hd hrel helim hcd ha).
    change (assumptions_prop cbctx) in hp. rw he in hp.
    apply Forall_app in hp as [_ hp].
    pose proof (Forall_inv hp) as hdprop. pose proof (Forall_inv_tail hp) as hp0.
    assert (esd : sd = sSProp) by exact (hdprop eq_refl). subst sd.
    assert (hjd : lift_typing typing Σ (Γ ,,, rest) (j_decl_s (vass na sSProp A) (Some sSProp))).
    { pose proof (hw := hwcb). rw he /app_context -app_assoc in hw.
      exact (All_local_env_tip (All_local_env_app_inv hw).1).2. }
    eexists. split.
    + exact (context_subst_ass _ _ _ na sSProp A _ hcs).
    + eapply cons_let_ass; [exact hs|].
      cbn [projections make_projections].
      pose proof (ex := context_subst_subst_expand_lets _ _ _ A 0 hcs).
      rw List.rev_involutive in ex. rw -ex.
      rw -(case_predicate_context_length (ci := ci) (mdecl := md) (idecl := id) (p := p) ltac:(destruct hside; assumption)).
      replace (#|cbctx| - S #|rest|) with #|pre| by (rw he length_app /=; lia).
      exact (w_projection_field_typing pre rest na A s he hp0 hs (unlift_TypUniv hjd)).
Qed.

End WalkMatches.

Lemma assumption_context_alpha {Γ Δ} : eq_context_upto_names Γ Δ -> assumption_context Δ -> assumption_context Γ.
Proof.
  intro e. induction e as [|d d' Γ Δ hd e ih]; intro a; [constructor|].
  inversion a as [|na s0 t0 Δ0 a']; subst.
  pose proof (eb := eq_decl_upto_names_body hd). cbn in eb.
  destruct d as [na' [b|] t' s']; cbn in eb; [discriminate|].
  constructor. exact (ih a').
Qed.

(** ** The generic case: parameters, indices and scrutinee as variables

    The projections are injected closed by the values of the scrutinee,
    the indices and the parameters, so their open forms are typed in the
    context [gΘ] of those variables: the inductive's instantiated
    telescope and the scrutinee's binder. *)
Section Generic.
Context {ci : case_info} {md : mutual_inductive_body} {id : one_inductive_body}
  {cd : constructor_body} {u : Instance.t}
  (hd : declared_constructor Σ (ci.(ci_ind), 0) md id cd)
  (hu : consistent_instance_ext Σ md.(ind_universes) u)
  (hpa : assumption_context md.(ind_params)) (hia : assumption_context id.(ind_indices))
  (haa : assumption_context cd.(cstr_args)).

Definition gtel := ind_telescope md id u.
Definition gself := vass (mkBindAnn nAnon id.(ind_relevance)) (id.(ind_sort)@[u])
  (tInd ci.(ci_ind) u (to_extended_list gtel)).
Definition gΘ := gtel ,, gself.
Definition gE := map (lift0 1) (to_extended_list gtel).
Definition gpp := firstn (context_assumptions md.(ind_params)) gE.
Definition gpi := skipn (context_assumptions md.(ind_params)) gE.

Lemma g_tel_assum : assumption_context gtel.
Proof.
  unfold gtel, ind_telescope. apply projection_assumption_context_instance.
  induction hia; cbn; [exact hpa|now constructor].
Qed.

Lemma g_wf_tel : wf_local Σ gtel.
Proof.
  pose proof (w := (conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil (proj1 hd) hu).1).
  now rw app_context_nil_l in w.
Qed.

Lemma g_wf : wf_local Σ gΘ.
Proof.
  apply All_local_env_snoc; [exact g_wf_tel|].
  pose proof (ht := inductive_telescope_variables wfΣ (proj1 hd) hu).
  repeat split. exists (id.(ind_sort)@[u]). cbn. split; [exact ht|]. split; [reflexivity|]. cbn.
  change (relevance_of_sort (subst_instance_sort u (ind_sort id)) = ind_relevance id). rw relevance_subst_eq.
  exact (ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) (proj1 hd)).2).
Qed.

Lemma g_ind_inst : ctx_inst (typing Σ) gΘ (gpp ++ gpi) (List.rev gtel).
Proof.
  unfold gpp, gpi. rw firstn_skipn.
  pose proof (closedT := closed_wf_local wfΣ g_wf_tel).
  pose proof (self := ctx_inst_closed_self (wfΣ := wfΣ) (Γ := []) g_wf_tel localenv_nil).
  rw app_context_nil_l in self.
  pose proof (wTT := weaken_wf_local (wfΣ := wfΣ) gtel g_wf_tel g_wf_tel).
  pose proof (wΘT := weaken_wf_local (wfΣ := wfΣ) gΘ g_wf g_wf_tel).
  assert (wΘT' : wf_local Σ (gtel ,,, [gself] ,,, lift_context #|[gself]| 0 gtel)).
  { rw (closed_ctx_lift 1 0 gtel closedT). exact wΘT. }
  pose proof (l := ctx_inst_lift_end (Δ := [gself]) wTT g_wf wΘT' g_tel_assum self).
  rw (closed_ctx_lift 1 0 gtel closedT) in l. exact l.
Qed.

Lemma g_params : ctx_inst (typing Σ) gΘ gpp (List.rev md.(ind_params)@[u]).
Proof.
  pose proof (ii := g_ind_inst).
  unfold gtel, ind_telescope in ii.
  rw subst_instance_app_ctx /app_context rev_app_distr in ii.
  destruct (ctx_inst_app_inv ii) as [dom _].
  assert (len : #|gpp| = context_assumptions (List.rev md.(ind_params)@[u])).
  { rw context_assumptions_rev context_assumptions_subst_instance.
    unfold gpp. rw length_firstn. unfold gE. rw length_map /to_extended_list to_extended_list_k_length.
    unfold gtel, ind_telescope. rw context_assumptions_subst_instance context_assumptions_app. lia. }
  rw -len firstn_app firstn_all Nat.sub_diag in dom. cbn [firstn] in dom. rw app_nil_r in dom.
  exact dom.
Qed.

Definition gk := #|cd.(cstr_args)|.
Definition gcanon := inst_case_context gpp u (cstr_branch_context ci.(ci_ind) md cd).
Definition gcidx := map (subst (List.rev gpp) gk)
  (map (expand_lets_k (ind_params md)@[u] gk) (map (subst_instance u) cd.(cstr_indices))).
Definition gcstr := tConstruct ci.(ci_ind) 0 u (map (lift0 gk) gpp ++ to_extended_list cd.(cstr_args)).

Lemma g_canon_length : #|gcanon| = gk.
Proof. unfold gcanon, gk. now rw inst_case_context_length cstr_branch_context_length. Qed.

Lemma g_cstr_tel_wf : wf_local Σ (gΘ ,,, (ind_params md)@[u] ,,, (cstr_args cd)@[u]).
Proof.
  pose proof (w := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil hd hu).
  rw app_context_nil_l in w.
  pose proof (w' := weaken_wf_local (wfΣ := wfΣ) gΘ g_wf w).
  unfold cstr_telescope in w'. now rw app_context_assoc in w'.
Qed.

Lemma g_canon_wf : wf_local Σ (gΘ ,,, gcanon).
Proof. exact (recovered_declaration_context_wf wfΣ g_params g_cstr_tel_wf). Qed.

Lemma g_gpp_length : #|gpp| = #|md.(ind_params)|.
Proof.
  unfold gpp. rw length_firstn. unfold gE. rw length_map /to_extended_list to_extended_list_k_length.
  unfold gtel, ind_telescope. rw context_assumptions_subst_instance context_assumptions_app.
  rw (context_assumptions_context hpa). lia.
Qed.

Lemma g_cstr_typing : typing Σ (gΘ ,,, gcanon) gcstr
  (tInd ci.(ci_ind) u (map (lift0 gk) gpp ++ gcidx)).
Proof.
  pose proof (wtel := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil hd hu).
  rw app_context_nil_l in wtel. unfold cstr_telescope in wtel.
  pose proof (walk := inst_self_walk (projection_assumption_context_instance u _ hpa)
    (projection_assumption_context_instance u _ haa) wtel g_wf g_params).
  assert (canon : gcanon = subst_context (List.rev gpp) 0 (cd.(cstr_args))@[u]).
  { unfold gcanon, inst_case_context, cstr_branch_context.
    now rw (expand_lets_ctx_assumption_context _ _ hpa). }
  pose proof (wI := g_canon_wf). rw canon in wI.
  specialize (walk wI).
  rw subst_instance_length /to_extended_list to_extended_list_k_subst
    PCUICLiftSubst.map_subst_instance_to_extended_list_k in walk.
  pose proof (ty := type_Construct Σ _ ci.(ci_ind) 0 u _ md id cd wI hd hu walk).
  rw -canon in ty. unfold gcstr, gk.
  rw (ComputationalSoundness.cstr_node_type_aligned _ _ _ _ _ _) in ty.
  { rw length_map (context_assumptions_context hpa).
    exact g_gpp_length. }
  rw (cstr_node_indices_canonical hd hpa haa g_gpp_length) in ty.
  exact ty.
Qed.

Lemma g_conclusion : typing Σ (gΘ ,,, gcanon)
  (tInd ci.(ci_ind) u (map (lift0 gk) gpp ++ gcidx)) (tSort id.(ind_sort)@[u]).
Proof. exact (recovered_branch_conclusion wfΣ g_wf hd hu g_params). Qed.

Section GenericPredicate.
Context (pctx : list context_decl)
  (hpctx : eq_context_upto_names pctx (ind_predicate_context ci.(ci_ind) md id))
  (hnames : Forall2 (fun na decl => eq_binder_annot na decl.(decl_name))
     (forget_types pctx) (idecl_binder id :: id.(ind_indices)))
  (ps : sort) (hnpars : md.(ind_npars) = ci.(ci_npar))
  (helimps : is_allowed_ind_elimination id.(ind_kelim) ps)
  (hrelps : isSortRel ps ci.(ci_relevance))
  (hcofin : isCoFinite md.(ind_finite) = false) (hnoeta : eta_record id = false).

Definition gp : predicate term :=
  {| pparams := gpp; pindices := gpi; psort := ps; puinst := u; pcontext := pctx; preturn := tRel 0 |}.

Lemma g_npars : #|gpp| = md.(ind_npars).
Proof.
  rw -(onNpars (on_declared_inductive (wfΣ := wfΣ) (proj1 hd)).1).
  unfold gpp. rw length_firstn. unfold gE. rw length_map /to_extended_list to_extended_list_k_length.
  unfold gtel, ind_telescope. rw context_assumptions_subst_instance context_assumptions_app. lia.
Qed.

Lemma g_shape : wf_predicate md id gp.
Proof. split; [exact g_npars|exact hnames]. Qed.

Lemma g_head : typing Σ (gΘ ,,, inst_case_context gpp u (expand_lets_ctx md.(ind_params) id.(ind_indices)))
  (tInd ci.(ci_ind) u (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) gpp ++
    to_extended_list (expand_lets_ctx md.(ind_params) id.(ind_indices))))
  (tSort id.(ind_sort)@[u]).
Proof.
  pose proof (wI := recovered_index_context_wf wfΣ g_wf (proj1 hd) hu g_params).
  rw (expand_lets_ctx_assumption_context _ _ hpa) in wI |- *.
  eapply (type_Ind Σ _ _ u _ md id); [exact wI|exact (proj1 hd)|exact hu|].
  pose proof (wtel := g_wf_tel). unfold gtel, ind_telescope in wtel.
  rw subst_instance_app_ctx in wtel.
  pose proof (walk := inst_self_walk (projection_assumption_context_instance u _ hpa)
    (projection_assumption_context_instance u _ hia) wtel g_wf g_params wI).
  unfold ind_telescope. rw subst_instance_app_ctx.
  rw subst_instance_length /to_extended_list to_extended_list_k_subst PCUICLiftSubst.map_subst_instance_to_extended_list_k in walk.
  exact walk.
Qed.

Lemma g_pctx_wf : wf_local Σ (gΘ ,,, case_predicate_context ci.(ci_ind) md id gp).
Proof.
  exact (recovered_cached_predicate_context_wf wfΣ
    (recovered_predicate_context_wf wfΣ g_wf (proj1 hd) hu g_params g_head) hpctx).
Qed.

Lemma g_side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ gΘ ci gp ps md id gpi
  (case_predicate_context ci.(ci_ind) md id gp).
Proof.
  constructor; try assumption; try reflexivity.
  - exact g_shape.
  - exact g_pctx_wf.
  - exact g_ind_inst.
Qed.

Lemma g_walk : ctx_inst (typing Σ) (gΘ ,,, gcanon) (gcidx ++ [gcstr])
  (List.rev (lift_context gk 0 (case_predicate_context ci.(ci_ind) md id gp))).
Proof.
  pose proof (concl := g_conclusion). pose proof (cstr := g_cstr_typing).
  rw -g_canon_length in concl, cstr |- *.
  exact (reconstructed_branch_spine wfΣ (Γ := gΘ) (p := gp) (Δ := gcanon)
    (proj1 hd) g_shape hu hpctx g_pctx_wf g_canon_wf concl cstr).
Qed.

Context (br : branch term)
  (hbr : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (hrel : id.(ind_relevance) = Irrelevant)
  (helim : forall s, is_allowed_ind_elimination id.(ind_kelim) s).

Definition gcb := (case_branch_type ci.(ci_ind) md id gp br
  (case_motive (case_predicate_context ci.(ci_ind) md id gp) gp) 0 cd).1.
Definition gprojs := make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
  (tRel 0) gpp gpi u pctx (cstr_branch_context ci.(ci_ind) md cd) gcb gcb.

Lemma g_scrutinee : typing Σ gΘ (tRel 0) (tInd ci.(ci_ind) u (gpp ++ gpi)).
Proof.
  pose proof (h := type_Rel Σ gΘ 0 gself g_wf eq_refl).
  unfold gpp, gpi. rw firstn_skipn. exact h.
Qed.

Lemma g_cb_wf : wf_local Σ (gΘ ,,, gcb).
Proof. exact (recovered_constructor_context_wf wfΣ (p := gp) g_wf hd hu g_params hbr). Qed.

Lemma g_cb_assum : assumption_context gcb.
Proof.
  unfold gcb. rw case_branch_type_fst (case_branch_context_eq hbr).
  unfold inst_case_branch_context, inst_case_context.
  apply assumption_context_subst_ctx. apply projection_assumption_context_instance.
  apply (assumption_context_alpha hbr). unfold cstr_branch_context.
  rw (expand_lets_ctx_assumption_context _ _ hpa). exact haa.
Qed.

Lemma g_projs_subslet : subslet Σ gΘ gprojs gcb.
Proof.
  destruct (w_projections_subslet (p := gp) (proj1 hd) (proj2 hd) hrel helim g_scrutinee g_side hbr g_cb_wf
    g_walk gcb [] eq_refl) as [σ [cs sl]].
  assert (len : #|gcb| = #|List.rev gprojs|).
  { unfold gprojs. rw List.length_rev make_projections_length. exact (eq_sym (context_assumptions_context g_cb_assum)). }
  pose proof (cs' := context_subst_assumption_context gcb (List.rev gprojs) g_cb_assum len).
  rw List.rev_involutive in cs'.
  rw -(context_subst_fun cs cs'). exact sl.
Qed.

End GenericPredicate.

End Generic.

End D.
End ValueDriverSoundD.
