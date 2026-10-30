(* Distributed under the terms of the MIT license. *)
(** * W2 lane 2b: the typed ι and singleton rows of the case configuration ([case_k]'s
    [ck_iota], [ck_iota_let], [ck_sing0], [ck_guard]; W-PLAN §3, packet W2).

    Each row starts from a case configuration ([ValueTypedRowsCase.ccase]: the case node's code and
    its instance under the environment, the forced scrutinee typed) and gives the continuation's
    configuration ([ceval] of the selected branch) with the step [rs] from the stuck match's term.

    Coherence of the readings with the codes (the instance discharges them from the front end's
    tables, W3), named as hypotheses of the rows, in the style of [ctor_shape_ok]/[proj_ok]:
    - [sing_ok]: a firing singleton rule ([sing_fires]) reads a declared irrelevant inductive with
      one field-less constructor, all eliminations allowed, and [nidx] its number of indices
      ([LazyFrontGrulesFacts.front_sing_fires_declared]). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICCases
  PCUICGlobalEnv PCUICEquality PCUICClosed PCUICSubslet PCUICCaseInstantiation PCUICContextSubst
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICCtxInst PCUICRenameTyp PCUICBranchInstantiation
  PCUICFixTyping PCUICWfUniverses PCUICUnivSubst PCUICAnnotatedProjection PCUICAnnotatedBeta
  PCUICConversionBoundary PCUICIrrelevantIota PCUICWeakeningEnvTyp PCUICSubstCongr PCUICAnnotatedSmash
  PCUICProjectionConversion.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv PCUICNormalFormEquality PCUICNormalSound
  PCUICQuotReductRetyping.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICDeepNormal.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Import GIdx IL ILRed ILDecode ILMachine ILLazyMachine ILLazyDecode ILLazyInv Thunk.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst ValueTyped ValueTypedReadback ValueTypedIota
  ValueTypedRowsEval ValueTypedRowsCase.
From MetaRocq.Lazy Require LazyFront LazyReflect Red1aK Red1aKNoIdx.
From IL2 Require ILLazyTyped.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICWeakeningTyp PCUICProofSubstitution PCUICAlphaCase.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations ComputationalSoundness.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** *** Codes of branches *)

Lemma nth_error_combine_snd {A B} (l1 : list A) (l2 : list B) k x :
  nth_error (combine l1 l2) k = Some x -> nth_error l2 k = Some (snd x).
Proof.
  revert l2 k; induction l1 as [|a l1 IH]; intros [|b l2] [|k] e; cbn in e; try discriminate e.
  - injection e as <-. reflexivity.
  - exact (IH _ _ e).
Qed.

Section Codes3.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).
Local Abbreviation code_at := (code_at decls tbd Ld).

(** A branch of a case code is the code of the term's branch, under its binders. *)
Lemma code_case_branch {Γ d ci pars pr c brs ci0 p0 c0 brs0 k ctx b} :
  code_at Γ d (Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) -> nth_error brs k = Some (ctx, b) ->
  ∑ br0, (nth_error brs0 k = Some br0) × code_at Γ (#|bcontext br0| + d) b (bbody br0).
Proof.
  intros [e [L N]] hk. unfold ValueTyped.tsd in e. cbn [strip trans] in e. rewrite LazyReflect.tr_case in e.
  injection e as _ _ _ _ eb.
  apply (f_equal (fun l => nth_error l k)) in eb. rewrite nth_error_map, hk in eb. cbn [option_map] in eb.
  symmetry in eb. apply nth_error_combine_snd in eb. cbn [snd] in eb.
  rewrite nth_error_map, nth_error_map in eb.
  destruct (nth_error brs0 k) as [br0|] eqn:hb; [|discriminate eb]. cbn [option_map] in eb.
  injection eb as eb. exists br0. split; [reflexivity|split; [|split; [|exact (nmh_case_branch _ _ _ _ _ _ _ _ N hk)]]].
  - unfold ValueTyped.tsd. rewrite <- eb. cbn. rewrite length_map. reflexivity.
  - cbn [trans] in L. rewrite LazyReflect.lv_case in L.
    apply Forall_inv_tail, Forall_inv_tail in L.
    do 4 (apply Stdlib.Lists.List.Forall_app in L as [_ L]). apply Stdlib.Lists.List.Forall_app in L as [L _].
    rewrite Stdlib.Lists.List.map_map in L. apply Stdlib.Lists.List.Forall_concat in L. rewrite Stdlib.Lists.List.Forall_map in L.
    apply nth_error_In in hb. pose proof (proj1 (Forall_forall _ _) L _ hb) as h. cbn in h.
    rewrite length_map in h. exact h.
Qed.

End Codes3.

(** *** Branch contexts under a substitution, and the fields of a matched constructor *)

Module IotaPcuic.
From Stdlib Require Import ssreflect ssrbool.

Lemma subst_subst_closed s P k t : closedn (#|P| + k) t ->
  subst s k (subst P k t) = subst (map (subst s 0) P) k t.
Proof.
  intros cl. pose proof (e := distr_subst_rec t P s 0 k). rw !Nat.add_0_r in e. rw e. f_equal.
  apply subst_closedn. now rw Nat.add_comm.
Qed.

Lemma subst_context_distr_closed s P X : closedn_ctx #|P| X ->
  subst_context s 0 (subst_context P 0 X) = subst_context (map (subst s 0) P) 0 X.
Proof.
  induction X as [|d X IH]; [reflexivity|].
  rewrite closedn_ctx_cons => /andP [cX cd].
  rw !subst_context_snoc IH //. f_equal.
  rw !subst_context_length Nat.add_0_r.
  destruct d as [na [b|] ty]; cbn in cd |- *; unfold subst_decl, map_decl; cbn.
  - move/andP: cd => [cb cty]. rw !subst_subst_closed //.
  - rw subst_subst_closed //.
Qed.

Lemma subst_inst_case_branch_context s p br : closedn_ctx #|pparams p| (bcontext br) ->
  inst_case_branch_context (map_predicate_k id (subst s) 0 p) (map_branch_k (subst s) id 0 br)
  = subst_context s 0 (inst_case_branch_context p br).
Proof.
  intros cl. unfold inst_case_branch_context, inst_case_context, map_branch_k; cbn.
  rw subst_context_distr_closed; [rw List.length_rev closedn_subst_instance_context; exact cl|].
  now rw map_rev.
Qed.

Lemma closedn_ctx_upto_names {k Γ Γ'} : eq_context_upto_names Γ Γ' -> closedn_ctx k Γ' -> closedn_ctx k Γ.
Proof.
  intros h. induction h as [|d d' Γ Γ' hd h IH]; [easy|].
  rw !closedn_ctx_cons (All2_length h). move/andP=> [c1 c2]. rw IH //=.
  destruct hd; subst; exact c2.
Qed.

Lemma assumptions_assumption_context Γ : context_assumptions Γ = #|Γ| -> assumption_context Γ.
Proof.
  induction Γ as [|[na [b|] ty] Γ IH]; cbn; intros e.
  - constructor.
  - pose proof (context_assumptions_length_bound Γ). lia.
  - constructor. apply IH. lia.
Qed.


Section IotaFields.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** The fields of a constructor matched by a typed case instantiate the branch's context. *)
Lemma iota_fields_subslet {Γ ci k u args p brs br T} :
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  nth_error brs k = Some br ->
  ∑ sb, context_subst (inst_case_branch_context p br) (List.skipn ci.(ci_npar) args) sb ×
        subslet Σ Γ sb (inst_case_branch_context p br).
Proof.
  intros ht hbr.
  destruct (annotated_case_parts ht) as [ps [mdecl [idecl [hd [hp [hc [hs hb]]]]]]].
  destruct (inversion_tConstruct_decl hc) as (md0 & id0 & cdecl & hdc & cu0).
  assert (md0 = mdecl /\ id0 = idecl) as [-> ->].
  { pose proof (proj1 hdc) as hg'. pose proof hd as hg.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  set (n := context_assumptions mdecl.(ind_params)).
  destruct (typing_principal hc) as [A [hhead [hA ch]]].
  assert (eA : A = cstr_node_type ci.(ci_ind) mdecl cdecl u args)
    by exact (head_type_unique wfΣ hhead
      (head_Construct Σ Γ ci.(ci_ind) k u args mdecl idecl cdecl hdc)).
  rw eA in hA. rw eA in ch.
  pose proof (annotated_typing_boundary hA) as [rA hAs].
  pose proof (annotated_typing_boundary hc) as [rI hI].
  pose proof (chain_comparison_at_sort wfΣ ch hAs) as ccmp.
  assert (eC : cstr_node_type ci.(ci_ind) mdecl cdecl u args
    = tInd ci.(ci_ind) u (List.firstn n args
        ++ cstr_node_indices ci.(ci_ind) mdecl cdecl u args)) by reflexivity.
  rw eC in hAs. rw eC in ccmp.
  destruct (property1_ind_injective hInj Γ ci.(ci_ind) u p.(puinst)
    (List.firstn n args ++ cstr_node_indices ci.(ci_ind) mdecl cdecl u args)
    (p.(pparams) ++ p.(pindices)) rA rI rA hAs hI ccmp)
    as [md1 [id1 [hd1 [cu1 [cu2 [ce cw]]]]]].
  pose proof (cumul_ctx_inst_All2_retypable wfΣ cw) as ha0.
  assert (hnp : #|p.(pparams)| = n).
  { destruct hs as [enpars wfpr _ _ _ _ _ _ _ _ _ _].
    pose proof (on_declared_inductive hd) as [oi _].
    rw /n (onNpars oi). exact (proj1 wfpr). }
  assert (hnargs : n <= #|args|).
  { pose proof hs as hs0. destruct hs0 as [enpars _ _ _ _ _ _ _ _ _ _ _].
    pose proof (on_declared_inductive hd) as [oi _].
    destruct (inversion_tConstruct hc) as (mdx & idx & cdx & _ & hdcx & _ & hix).
    assert (mdx = mdecl) as ->.
    { pose proof (proj1 hdcx) as hg'. pose proof hd as hg.
      unshelve eapply declared_inductive_to_gen in hg; tea.
      unshelve eapply declared_inductive_to_gen in hg'; tea.
      pose proof (declared_inductive_inj hg' hg). intuition congruence. }
    pose proof (ctx_inst_length hix) as hl.
    rw context_assumptions_rev /cstr_telescope context_assumptions_app !context_assumptions_subst_instance in hl.
    rw /n hl. lia. }
  assert (hfn : #|List.firstn n args| = n) by (rw length_firstn; lia).
  assert (heqp : #|List.firstn n args| = #|p.(pparams)|)
    by (rw hfn hnp; reflexivity).
  destruct (All2_app_inv _ _ _ _ _ _ _ heqp ha0) as [hapar haidx].
  assert (cup : consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst))
    by (destruct hs; assumption).
  pose proof (All2_app _ _ _ _ _ _ _ hapar
    (All2_retypable_refl (Σ := Σ) (Γ := Γ) (List.skipn n args))) as ha'.
  rw firstn_skipn in ha'.
  pose proof (cumul_ctx_inst_of_All2
    (constructor_telescope_typing wfΣ hdc hc) ha') as hcw.
  assert (hal : cumulSpec0 typing Σ Γ Conv (tConstruct ci.(ci_ind) k u args)
      (tConstruct ci.(ci_ind) k p.(puinst) (p.(pparams) ++ List.skipn n args))
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))).
  { eapply conversion_retype; [exact wfΣ| |exact hc].
    eapply cumul_Construct;
      [exact (typing_wf_local hc)|exact hdc|exact cu0|exact cup|exact ce
      |exact hcw]. }
  pose proof (cumul_typing wfΣ _ _ _ _ _ hal).2 as hc'.
  destruct (inversion_tConstruct hc') as (md2 & id2 & cd2 & _ & hdc2 & _ & hi).
  assert (md2 = mdecl /\ cd2 = cdecl) as [-> ->].
  { pose proof hdc2 as hg'. pose proof hdc as hg.
    unshelve eapply declared_constructor_to_gen in hg; tea.
    unshelve eapply declared_constructor_to_gen in hg'; tea.
    pose proof (declared_constructor_inj hg' hg). intuition congruence. }
  assert (encp : ci.(ci_npar) = n).
  { pose proof hs as hs0. destruct hs0 as [enpars _ _ _ _ _ _ _ _ _ _ _].
    pose proof (on_declared_inductive hd) as [oi _].
    rw /n (onNpars oi). exact (eq_sym enpars). }
  destruct hb as [wfbrs hb].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hb hbr) as [cd' [hcd' hbranch]].
  rw (proj2 hdc) in hcd'. injection hcd' as <-.
  destruct hbranch as [halpha [hwbr _]].
  destruct (case_branch_substitution hnp halpha hi
    (cstr_node_type_aligned ci.(ci_ind) mdecl cdecl p.(puinst) p.(pparams) (List.skipn n args) hnp) hwbr)
    as [sb [sp [_ [_ [hbs hsub]]]]].
  assert (esk : List.skipn n (p.(pparams) ++ List.skipn n args) = List.skipn n args).
  { rw List.skipn_app (List.skipn_all2 _ (Nat.eq_le_incl _ _ hnp)) hnp Nat.sub_diag. reflexivity. }
  change (context_assumptions mdecl.(ind_params)) with n in hbs.
  rw esk (case_branch_context_eq halpha) in hbs.
  rw (case_branch_context_eq halpha) in hsub. rw encp.
  exists sb. split; [exact hbs|exact hsub].
Qed.
End IotaFields.
End IotaPcuic.
Import IotaPcuic.


Section Rows3.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).
Context (F : flags) (gr : grules) (mr : mreadings).

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).
Local Abbreviation vargs := (vargs Σ decls tbd Ld).
Local Abbreviation code_at := (code_at decls tbd Ld).
Local Abbreviation ceval := (ceval (Σ := Σ) decls tbd Ld).
Local Abbreviation ccase := (ValueTypedRowsCase.ccase (Σ := Σ) decls tbd Ld).
Local Abbreviation capply := (ValueTypedRowsEval.capply (Σ := Σ) decls tbd Ld).
Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Abbreviation rs := (rs (Σ := Σ)).
Local Abbreviation rs_typing := (@ValueTypedRowsEval.rs_typing _ _ gcc Σ wfΣ).
Local Abbreviation mkApps_rs := (@ValueTypedReadback.mkApps_rs _ _ gcc Σ wfΣ).

(** [sing_ok]: a firing singleton rule reads, through the case's code, a declared irrelevant
    inductive with one field-less constructor, all eliminations allowed, and [nidx] its number
    of indices.  The instance discharges it from [LazyFrontGrulesFacts.front_sing_fires_declared]
    (the code's [cinfo] is [cinfo_of] of the term's [case_info]). *)
Definition sing_ok : Type := forall Γ d ci pars pr c brs ci0 p0 c0 brs0 nidx b md id,
  code_at Γ d (Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) ->
  sing_fires F gr ci brs = Some (nidx, b) -> declared_inductive Σ ci0.(ci_ind) md id ->
  (id.(ind_relevance) = Irrelevant) × (∑ cd, (id.(ind_ctors) = [cd]) × (cd.(cstr_args) = [])) ×
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) × (nidx = #|id.(ind_indices)|).

Lemma sing_fires_brs {ci brs nidx b} : sing_fires F gr ci brs = Some (nidx, b) -> brs = [([], b)].
Proof.
  unfold sing_fires. destruct (f_iota F); [|discriminate]. destruct (ci_rel_i ci); [|discriminate].
  destruct (gr_sing gr (ci_ind_i ci)); [|discriminate].
  destruct brs as [|[[|] b'] [|]]; try discriminate. intros e; injection e as _ <-. reflexivity.
Qed.

Lemma case_parts_one {P : nat -> constructor_body -> branch term -> Type} {cd brs} :
  All2i P 0 [cd] brs -> ∑ br, (brs = [br]) × P 0 cd br.
Proof.
  intros h. destruct brs as [|br [|br' brs]].
  - apply All2i_length in h. discriminate h.
  - exists br. split; [reflexivity|].
    destruct (All2i_nth_error_r _ _ _ 0 _ _ h eq_refl) as [c [hc hp]]. injection hc as <-. exact hp.
  - apply All2i_length in h. discriminate h.
Qed.

(** The singleton case's data on a typed case whose constructor and branch are field-less. *)
Lemma sing_data {Γ ci p c brs U md id cd} : Σ ;;; Γ |- tCase ci p c brs : U ->
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Irrelevant ->
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) -> id.(ind_ctors) = [cd] ->
  ∑ br (d : irrelevant_case_data Σ Γ ci p c brs), (brs = [br]) × (d.(ic_branch) = br) × (d.(ic_cdecl) = cd)
    × (d.(ic_idecl) = id).
Proof.
  intros hU hd0 hrel helim hctors.
  destruct (annotated_case_parts hU) as [ps [md' [id' [hd [hp [hc [hs hb]]]]]]].
  assert (md' = md /\ id' = id) as [-> ->].
  { pose proof hd as hg'. pose proof hd0 as hg.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    destruct (declared_inductive_inj hg' hg) as [e1 e2]. split; [exact (eq_sym e1)|exact (eq_sym e2)]. }
  pose proof hs as hs0. destruct hs0 as [hnpars wfpred cons _ cache helimps hrelps _ hcofin hnoeta _ esort].
  subst ps.
  destruct hb as [_ hb]. rewrite hctors in hb.
  destruct (case_parts_one hb) as (br & -> & [alpha _]).
  pose (ncc := {| ncc_npars := hnpars; ncc_predicate := wfpred;
      ncc_instance := cons; ncc_context := cache;
      ncc_elimination := helimps; ncc_relevance := hrelps;
      ncc_not_cofinite := hcofin; ncc_no_eta := hnoeta;
      ncc_sort := eq_refl |} : normal_case_constraints Σ ci p p.(psort) md id).
  exists br, {| ic_mdecl := md; ic_idecl := id; ic_cdecl := cd; ic_branch := br; ic_declared := hd;
      ic_relevance := hrel; ic_elimination := helim; ic_one_constructor := hctors;
      ic_one_branch := eq_refl; ic_constraints := ncc; ic_branch_context := alpha |}.
  split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

(** The branch of a typed case at position [k], typed in the branch context (here: empty). *)
Lemma case_branch_nil_typed {Γ ci p c brs U k br} : Σ ;;; Γ |- tCase ci p c brs : U ->
  nth_error brs k = Some br -> br.(bcontext) = [] -> ∑ B, Σ ;;; Γ |- br.(bbody) : B.
Proof.
  intros hU hk hbc.
  destruct (annotated_case_parts hU) as [ps [md [id [hd [hp [hc [hs [_ hb]]]]]]]].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hb hk) as [cd [_ [alpha [_ [hbody _]]]]].
  rewrite case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq alpha) in hbody.
  assert (e : inst_case_branch_context p br = []).
  { apply length_zero_iff_nil. rewrite inst_case_branch_context_length, hbc. reflexivity. }
  rewrite e in hbody. eexists; exact hbody.
Qed.

(** The singleton row, generic in where the guard comes from: [hg] gives it for the instance of
    the case at [Γ] (its data [d] field-less, [nidx] its indices). *)
Lemma ck_sing_gen (hok : sing_ok) {Γ ci pars pr c brs env sc args T R nidx b} :
  ccase Γ ci pars pr c brs env sc args T R -> sing_fires F gr ci brs = Some (nidx, b) ->
  (forall Δ s ci0 p0 c0 brs0 tv Tv U, vtys Γ env s Δ -> code_at Γ #|Δ| (Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) ->
     vty Γ sc tv Tv ->
     Σ ;;; Γ |- tCase ci0 (map_predicate_k id (subst s) 0 p0) tv (map_branches_k (subst s) id 0 brs0) : U ->
     forall d : irrelevant_case_data Σ Γ ci0 (map_predicate_k id (subst s) 0 p0) tv (map_branches_k (subst s) id 0 brs0),
     d.(ic_cdecl).(cstr_args) = [] -> #|d.(ic_idecl).(ind_indices)| = nidx -> Red1aK.rk_guard Σ d) ->
  ∑ T', ceval Γ b env args T' R × rs Γ T T'.
Proof.
  intros (Δ & s & ci0 & p0 & c0 & brs0 & B & tv & Tv & sp & hs & hc & ht & hv & hsp & -> & hT) hf hguard.
  pose proof (sing_fires_brs hf) as ebrs. subst brs.
  destruct (code_case_branch decls tbd Ld (k := 0) hc eq_refl) as (br0 & hb0 & hcb).
  destruct (annotated_mkApps_head hT) as [U hU].
  destruct (annotated_case_parts hU) as [ps [md1 [id1 [hd _]]]].
  destruct (hok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hf hd) as (hrel & (cd & hctors & hargs) & helim & hidx).
  destruct (sing_data hU hd hrel helim hctors) as (br & dd & ebr & edb & edc & edi).
  pose proof (hg := hguard _ _ _ _ _ _ _ _ _ hs hc hv hU dd).
  destruct brs0 as [|br0' brs0]; [discriminate hb0|]. injection hb0 as ->.
  cbn [map] in ebr. injection ebr as ebr erest.
  assert (ea : dd.(ic_cdecl).(cstr_args) = []) by (rewrite edc; exact hargs).
  specialize (hg ea ltac:(rewrite edi; symmetry; exact hidx)).
  pose proof (Red1aK.ic_bcontext_nil Σ dd ea) as hbc. rewrite edb, <- ebr in hbc. change (br0.(bcontext) = []) in hbc.
  assert (step : rs Γ (tCase ci0 (map_predicate_k id (subst s) 0 p0) tv (map_branches_k (subst s) id 0 (br0 :: brs0)))
                   (subst0 s br0.(bbody))).
  { intros A hA. pose proof (irrelevant_iota_step_comparison_sound wfΣ dd (Red1aK.ic_nil_fields_are_proofs Σ dd ea)
      (snd hg) hA) as h.
    rewrite (Red1aK.ic_reduct_nil Σ dd ea), edb, <- ebr in h. unfold map_branch_k in h. cbn [bbody] in h.
    rewrite hbc in h. exact h. }
  pose proof (rr := mkApps_rs step (ValueTypedRowsEval.spine_rel_refl Γ sp)).
  exists (mkApps (subst0 s br0.(bbody)) sp). split; [|exact rr].
  destruct (case_branch_nil_typed (k := 0) ht eq_refl hbc) as [B' hB'].
  eapply ce_spine; [exact hs| |exact hB'|exact hsp|exact (snd (rs_typing rr hT))].
  rewrite hbc in hcb. exact hcb.
Qed.

(** [ck_sing0]: an index-free singleton case steps to its branch body (the guard holds by typing,
    [Red1aKNoIdx.rk_guard_noidx]). *)
Lemma ck_sing0 (hok : sing_ok) {Γ ci pars pr c brs env sc args T R b} :
  ccase Γ ci pars pr c brs env sc args T R -> sing_fires F gr ci brs = Some (0, b) ->
  ∑ T', ceval Γ b env args T' R × rs Γ T T'.
Proof.
  intros h hf. apply (ck_sing_gen hok h hf).
  intros Δ s ci0 p0 c0 brs0 tv Tv U _ _ _ hU d ea ei.
  exact (Red1aKNoIdx.rk_guard_noidx Σ wfΣ Γ _ _ _ _ d U ea (proj1 (length_zero_iff_nil _) ei) hU).
Qed.

(** [guard_ok hk n G]: the guard hook's [Some true] is the singleton's guard on the instance: the
    case's indices, read in the scrutinee's type, convertible to the constructor's ([rk_guard]).
    This is the hook's soundness; the wiring discharges it (with [gtyped G]: the hook evaluates
    under [G]). *)
Definition guard_ok (hk : hooks) (n : nat) (G : gtab) : Type :=
  forall Γ Δ s ci pars pr c brs env sc ci0 p0 c0 brs0 tv Tv,
  vtys Γ env s Δ -> code_at Γ #|Δ| (Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) -> vty Γ sc tv Tv ->
  hk_guard hk n G ci pars pr sc brs env = Some true ->
  forall d : irrelevant_case_data Σ Γ ci0 (map_predicate_k id (subst s) 0 p0) tv (map_branches_k (subst s) id 0 brs0),
  d.(ic_cdecl).(cstr_args) = [] -> Red1aK.rk_guard Σ d.

(** [ck_guard]: a singleton case with indices whose guard hook answers [true] steps to its branch. *)
Lemma ck_guard (hok : sing_ok) {hk n G} (hgk : guard_ok hk n G) {Γ ci pars pr c brs env sc args T R k b} :
  ccase Γ ci pars pr c brs env sc args T R -> sing_fires F gr ci brs = Some (S k, b) ->
  hk_guard hk n G ci pars pr sc brs env = Some true ->
  ∑ T', ceval Γ b env args T' R × rs Γ T T'.
Proof.
  intros h hf hk1. apply (ck_sing_gen hok h hf).
  intros Δ s ci0 p0 c0 brs0 tv Tv U hs hc hv _ d ea _.
  exact (hgk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hc hv hk1 d ea).
Qed.

Lemma vtys_app_ass {Γ env s Δ Ξ rfs rts} : vtys Γ env s Δ -> context_assumptions Ξ = #|Ξ| ->
  All2 (fun v a => ∑ A, vty Γ v a A) rfs rts -> subslet Σ Γ rts (subst_context s 0 Ξ) ->
  vtys Γ (rfs ++ env) (rts ++ s) (Δ ,,, Ξ).
Proof.
  intros hs. induction Ξ as [|[na [b|] ty sd] Ξ IH] in rfs, rts |- *; intros ea hf hsl.
  - cbn in hsl. depelim hsl. depelim hf. exact hs.
  - cbn in ea. pose proof (context_assumptions_length_bound Ξ). lia.
  - cbn in ea. rewrite subst_context_snoc in hsl. cbn in hsl. unfold subst_decl, map_decl in hsl. cbn in hsl.
    depelim hsl. depelim hf. match goal with h : ∑ A, _ |- _ => destruct h as [A hA] end.
    change ((vass na sd ty :: Ξ) ++ Δ) with ((Δ ,,, Ξ) ,, vass na sd ty).
    rewrite <- !app_comm_cons.
    eapply vtys_ass; [exact (IH _ _ ltac:(lia) hf hsl)|].
    eapply (ValueTypedRowsEval.vty_retype wfΣ hInj decls tbd Ld hA).
    rewrite (subst_app_simpl' _ _ 0 _ #|Ξ| (eq_sym (eq_trans (subslet_length hsl) (subst_context_length _ _ _)))).
    rewrite Nat.add_comm. assumption.
Qed.

(** ** ι *)

(** The lane's instance of W1's family at [Γ], indices [(T, R)]: [tf_eval] is [ceval], [tf_apply]
    [capply], [tf_val (t, A) v] a value typed at a term convertible to [t] at [A] (the thunk
    clause of [vty_thunk]).  The ι rows only read [tf_eval]/[tf_val] (through [tk_ok]). *)
Definition ltf (Γ : context) : ILLazyTyped.tfam (term × term) :=
  ILLazyTyped.Build_tfam (term × term)
    (fun c e a x => ceval Γ c e a x.1 x.2)
    (fun v a x => capply Γ v a x.1 x.2)
    (fun x v => ∑ t', vty Γ v t' x.2 × conv Γ x.1 t' x.2)
    (fun _ _ _ _ _ _ _ => unit)
    (fun _ _ => unit).

Lemma vargs_All2 {Γ vs ts} : vargs Γ vs ts -> All2 (fun v a => ∑ A, vty Γ v a A) vs ts.
Proof. intros h. induction h; constructor; [eexists; eassumption|assumption]. Qed.

(** The thunks [mkthunks ps e] of a block's parameters are typed at the parameters' terms. *)
Lemma mk_ok_vty {Γ e s0 Δ ps ps0 ths} : ILLazyTyped.mk_ok (ltf Γ) ps e ths -> vtys Γ e s0 Δ ->
  All2 (fun p p0 => code_at Γ #|Δ| p p0 × ∑ T, Σ ;;; Γ ,,, Δ |- p0 : T) ps ps0 ->
  All2 (fun v a => ∑ A, vty Γ v a A) ths (map (subst0 s0) ps0).
Proof.
  intros hm hs hp. induction hp as [|p p0 ps ps0 [hc [T hT]] _ IH] in ths, hm |- *.
  - depelim hm. constructor.
  - depelim hm. destruct s as [th [-> htk]]. constructor; [|exact (IH _ hm)].
    exists (subst0 s0 T). eapply vty_thunk; [exact hs|exact hc|exact hT|].
    destruct (htk (subst0 s0 p0, subst0 s0 T) (ceval_sub0' wfΣ hInj decls tbd Ld hs hc hT)) as [hb|[[t' [hv cv]] hnt]].
    + left. exact hb.
    + right. exists t'. cbn in hv, cv. split; [exact hv|split; [exact hnt|exact cv]].
Qed.

Lemma iassum_no_let {ctx : list (aname * option il)} : has_let ctx = false -> iassum ctx = #|ctx|.
Proof.
  induction ctx as [|[na [bd|]] ctx IH]; cbn; [reflexivity|discriminate|].
  intros h. rewrite (IH h). reflexivity.
Qed.

(** [tblock_ok sc]: a block's ghost parameters are [np] codes (W2w-B moves this into [vty_block]:
    [tblock_pars_eq] and H_ctor_block's spine length). *)
Definition tblock_ok (v : tvalue) : Prop :=
  match v with Tblock _ np bt _ _ => #|tblock_pars np bt| = np | _ => True end.

(** The scrutinee of a firing ι: a constructor application with [tctor_n sc] arguments, whose
    arguments after [npar] are typed by the case's fields ([case_ok]). *)
Lemma iota_scr {Γ sc tv Tv npar fields} : vty Γ sc tv Tv -> tis_ctor sc = true -> tblock_ok sc ->
  ILLazyTyped.case_ok (ltf Γ) mr npar sc fields ->
  ∑ ind k u targs, (tv = tConstruct ind k u targs) × code_at Γ 0 (Ictor (tctor_r sc)) (tConstruct ind k u [])
    × (#|targs| = tctor_n sc) × All2 (fun v a => ∑ A, vty Γ v a A) fields (skipn npar targs).
Proof.
  intros hv htc hbo hco. destruct sc as [| | | |r np bt prho fs| |a cargs|]; try discriminate htc; [|destruct a; try discriminate htc].
  - destruct (vty_block_full decls tbd Ld hv) as (ps0 & fts & s0 & Δ0 & ind & k & u & -> & hcr & hs0 & hps & hfs).
    cbn in hbo. pose proof (All2_length hps) as lps. rewrite hbo in lps.
    pose proof (vargs_All2 hfs) as afs.
    exists ind, k, u, (map (subst0 s0) ps0 ++ fts). split; [reflexivity|split; [exact hcr|split]].
    + cbn. rewrite length_app, length_map, (All2_length afs), <- lps. reflexivity.
    + cbn in hco. rewrite List.skipn_app, length_map, <- lps.
      destruct (Nat.leb np npar) eqn:hle; [apply Nat.leb_le in hle|apply Nat.leb_gt in hle].
      * subst fields. rewrite (List.skipn_all2 (map _ _)) by (rewrite length_map; lia). cbn.
        exact (All2_skipn _ _ _ _ _ _ afs).
      * destruct hco as [ths [hm ->]]. replace (npar - np) with 0 by lia. cbn [skipn].
        apply All2_app; [|exact afs]. rewrite <- map_skipn.
        exact (mk_ok_vty hm hs0 (All2_skipn _ _ _ _ _ _ hps)).
  - destruct (vty_actor_view decls tbd Ld hv) as (ind & k & u & ts & -> & hcr & hts).
    pose proof (vargs_All2 hts) as ats.
    exists ind, k, u, ts. split; [reflexivity|split; [exact hcr|split]].
    + cbn. exact (eq_sym (All2_length ats)).
    + cbn in hco. subst fields. exact (All2_skipn _ _ _ _ _ _ ats).
Qed.

(** A branch of a typed case: its body typed in the instantiated branch context, its context closed
    over the parameters. *)
Lemma case_branch_facts {Γ ci p c brs U k br} : Σ ;;; Γ |- tCase ci p c brs : U ->
  nth_error brs k = Some br ->
  (∑ B, Σ ;;; Γ ,,, inst_case_branch_context p br |- br.(bbody) : B) × closedn_ctx #|p.(pparams)| br.(bcontext).
Proof.
  intros hU hk.
  destruct (annotated_case_parts hU) as [ps [md [id [hd [hp [hc [hs [_ hb]]]]]]]].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hb hk) as [cd [hcd [alpha [_ [hbody _]]]]].
  rewrite case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq alpha) in hbody.
  split; [eexists; exact hbody|].
  apply (closedn_ctx_upto_names alpha).
  assert (e : #|p.(pparams)| = context_assumptions md.(ind_params)).
  { destruct hs as [_ wfpr _ _ _ _ _ _ _ _ _ _].
    pose proof (on_declared_inductive hd) as [oi _].
    rewrite (onNpars oi). exact (proj1 wfpr). }
  rewrite e. exact (closed_cstr_branch_context (wfΣ := wfΣ) (ind := ci.(ci_ind)) (i := k) (conj hd hcd)).
Qed.

(** [ctx_rd Γ n ni ctx B]: the IL branch context [ctx] reads the instantiated PCUIC branch context
    [B] (= [bcontext@[puinst]], its let bodies over the parameters): entry for entry the same
    let/assumption shape, and each IL let body is the code, over the [n] parameter-and-index slots,
    of the PCUIC body lifted over the [ni] indices (the front end's [ctx_trans] of
    [lz_fields_context … (lz_param_rels #pparams #indices)]). *)
Fixpoint ctx_rd (Γ : context) (n ni : nat) (ctx : list (aname * option il)) (B : context) : Prop :=
  match ctx, B with
  | [], [] => True
  | (_, None) :: c, d :: B' => decl_body d = None /\ ctx_rd Γ n ni c B'
  | (_, Some bd) :: c, d :: B' =>
      match decl_body d with
      | Some X => code_at Γ (#|B'| + n) bd (lift ni #|B'| X)
      | None => False
      end /\ ctx_rd Γ n ni c B'
  | _, _ => False
  end.

(** [iota_ok]: a firing ι reads, through the case's code and the constructor's, the case's
    inductive and parameter count, the constructor's index, a relevant inductive (the machine does
    not test relevance: a frozen, irrelevant case's [cinfo] carries another [gidx]), a branch
    context of the term's length, and, for a branch binding lets of a well-typed case, its
    reading [ctx_rd] (typing is needed: the translation drops the branch context's let bodies,
    the front end reads them from the declaration, and only typing ties the two).  The instance discharges it from the front end's tables
    ([cinfo_of], [case_ctxs], the constructor readings). *)
Definition iota_ok : Type := forall Γ d ci pars pr c brs ci0 p0 c0 brs0 r ind k u ctx b,
  code_at Γ d (Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) ->
  code_at Γ 0 (Ictor r) (tConstruct ind k u []) ->
  gidx_eqb (cr_ind (mr_rd mr) r) (ci_ind_i ci) = true ->
  nth_error brs (cr_c (mr_rd mr) r) = Some (ctx, b) ->
  (ind = ci0.(ci_ind)) × (cr_c (mr_rd mr) r = k) × (ci_npar_i ci = ci0.(ci_npar)) ×
  (forall md id, declared_inductive Σ ind md id -> id.(ind_relevance) = Relevant) ×
  (forall br0, nth_error brs0 k = Some br0 -> #|ctx| = #|br0.(bcontext)|) ×
  (forall Γ' U, Σ ;;; Γ' |- tCase ci0 p0 c0 brs0 : U ->
     has_let ctx = true -> forall br0, nth_error brs0 k = Some br0 ->
     ctx_rd Γ (#|p0.(pparams)| + #|p0.(pindices)|) #|p0.(pindices)| ctx (br0.(bcontext))@[p0.(puinst)]).

(** [ck_iota]: a case on a constructor whose branch binds no let steps to the branch body, the
    fields bound in front of the environment. *)
Lemma ck_iota (hok : iota_ok) {Γ ci pars pr c brs env sc args T R ctx b fields} :
  ccase Γ ci pars pr c brs env sc args T R -> tblock_ok sc ->
  iota_br F mr ci brs sc = Some (ctx, b) -> has_let ctx = false ->
  ILLazyTyped.case_ok (ltf Γ) mr (ci_npar_i ci) sc fields ->
  ∑ T', ceval Γ b (List.rev_append fields env) args T' R × rs Γ T T'.
Proof.
  intros (Δ & s & ci0 & p0 & c0 & brs0 & B & tv & Tv & sp & hs & hc & ht & hv & hsp & -> & hT) hbo hib hnl hco.
  rewrite iota_br_eq in hib. unfold ILLazyMachine.trd in hib.
  destruct (f_iota F && tis_ctor sc && gidx_eqb (cr_ind (mr_rd mr) (tctor_r sc)) (ci_ind_i ci)) eqn:et;
    [|discriminate hib].
  apply andb_prop in et as [et hg]. apply andb_prop in et as [_ htc].
  destruct (nth_error brs (cr_c (mr_rd mr) (tctor_r sc))) as [[ctx' b']|] eqn:hk; [|discriminate hib].
  cbn [fst] in hib.
  destruct (Nat.eqb_spec (tctor_n sc) (ci_npar_i ci + iassum ctx')) as [hn|]; [|discriminate hib].
  injection hib as -> ->.
  rewrite (iassum_no_let hnl) in hn.
  destruct (iota_scr hv htc hbo hco) as (ind & k & u & targs & -> & hcr & hlen & hfl).
  destruct (hok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hcr hg hk) as (-> & ek & enp & hrel & hctxl & _).
  rewrite ek in hk.
  destruct (code_case_branch decls tbd Ld hc hk) as (br0 & hb0 & hcb).
  specialize (hctxl _ hb0).
  destruct (case_branch_facts ht hb0) as [[B' hB'] hcl].
  destruct (annotated_mkApps_head hT) as [U hU].
  set (br' := map_branch_k (subst s) id 0 br0).
  assert (hb' : nth_error (map_branches_k (subst s) id 0 brs0) k = Some br').
  { rewrite List.nth_error_map, hb0. reflexivity. }
  destruct (iota_fields_subslet wfΣ hInj hU hb') as (sb & hcs & hsl).
  unfold br' in hcs, hsl. rewrite (subst_inst_case_branch_context s p0 br0 hcl) in hcs, hsl.
  set (Ξ := inst_case_branch_context p0 br0) in *.
  assert (lΞ : #|Ξ| = #|br0.(bcontext)|) by apply inst_case_branch_context_length.
  pose proof (context_subst_length2 hcs) as hca.
  rewrite length_skipn, hlen, hn, context_assumptions_subst_context in hca.
  assert (eca : context_assumptions Ξ = #|Ξ|) by lia.
  assert (hac : assumption_context (subst_context s 0 Ξ)).
  { apply assumptions_assumption_context. rewrite context_assumptions_subst_context, subst_context_length. exact eca. }
  assert (hl2 : #|subst_context s 0 Ξ| = #|skipn (ci_npar ci0) targs|)
    by (rewrite subst_context_length, length_skipn; lia).
  pose proof (context_subst_fun hcs (context_subst_assumption_context _ _ hac hl2)) as ->.
  rewrite enp in hfl.
  pose proof (hse := vtys_app_ass hs eca (All2_rev _ _ _ _ _ hfl) hsl).
  assert (step : rs Γ (tCase ci0 (map_predicate_k id (subst s) 0 p0) (tConstruct (ci_ind ci0) k u targs)
                         (map_branches_k (subst s) id 0 brs0))
                   (subst0 (List.rev (skipn (ci_npar ci0) targs) ++ s) br0.(bbody))).
  { intros A hA.
    destruct (annotated_case_parts hU) as [ps [md [id [hd _]]]].
    assert (eca0 : context_assumptions br0.(bcontext) = #|br0.(bcontext)|).
    { unfold Ξ in eca. rewrite inst_case_branch_context_length in eca.
      unfold inst_case_branch_context, inst_case_context in eca.
      rewrite context_assumptions_subst_context, context_assumptions_subst_instance in eca. exact eca. }
    assert (hlt : #|targs| = (ci_npar ci0 + context_assumptions br'.(bcontext))%nat).
    { change (br'.(bcontext)) with br0.(bcontext). lia. }
    pose proof (OriginTyped.iota_sound wfΣ hInj Γ ci0 md id k u targs _ _ br' hd (hrel _ _ hd) hb'
      hlt A hA) as h.
    unfold iota_red in h. unfold br' in h.
    rewrite (subst_inst_case_branch_context s p0 br0 hcl), (PCUICSigmaCalculus.expand_lets_assumption_context _ _ hac) in h.
    cbn [bbody bcontext map_branch_k] in h.
    rewrite (subst_app_simpl' _ _ 0 _ #|br0.(bcontext)|); [|rewrite List.length_rev, length_skipn; lia].
    rewrite Nat.add_0_r in h. exact h. }
  pose proof (rr := mkApps_rs step (ValueTypedRowsEval.spine_rel_refl Γ sp)).
  exists (mkApps (subst0 (List.rev (skipn (ci_npar ci0) targs) ++ s) br0.(bbody)) sp). split; [|exact rr].
  rewrite List.rev_append_rev.
  eapply ce_spine; [exact hse| |rewrite <- app_context_assoc in hB'; exact hB'|exact hsp|exact (snd (rs_typing rr hT))].
  rewrite app_context_length, lΞ. exact hcb.
Qed.

(** ** ι with let-bound fields ([ck_iota_let]) *)

Lemma let_slot_lift (S P I : list term) X :
  subst0 (S ++ List.rev (P ++ I)) (lift #|I| #|S| X) = subst0 (S ++ List.rev P) X.
Proof.
  rewrite List.rev_app_distr, !subst_app_simpl. cbn. f_equal. rewrite List.length_rev.
  rewrite <- commut_lift_subst_rec by lia.
  apply simpl_subst_k. now rewrite List.length_rev.
Qed.

(** The let slot read in the case's environment [s], at the body instantiated by the term's
    parameters, is the body read over the substituted parameters. *)
Lemma let_slot_env (S s pp : list term) X : closedn (#|pp| + #|S|) X ->
  subst0 (S ++ s) (subst (List.rev pp) #|S| X) = subst0 (S ++ List.rev (map (subst0 s) pp)) X.
Proof.
  intros cl. rewrite !subst_app_simpl. cbn. f_equal.
  rewrite IotaPcuic.subst_subst_closed; [now rewrite map_rev|now rewrite List.length_rev].
Qed.

Lemma subslet_tail {Γ a s Δ d} : subslet Σ Γ (a :: s) (Δ ,, d) -> subslet Σ Γ s Δ.
Proof. intros h. inversion h; assumption. Qed.

Lemma subslet_ass_inv {Γ a s Δ na sT T} : subslet Σ Γ (a :: s) (Δ ,, vass na sT T) -> Σ ;;; Γ |- a : subst0 s T.
Proof. intros h. inversion h; subst; assumption. Qed.

(** [ctx_ok] types its slots twice: (i) the let thunks' environment [bound ++ rev parv] over the
    smashed parameter-and-index telescope [Ps ,,, Ξi], (ii) the branch environment [bound ++ env]
    over [Δ ,,, inst_case_branch_context]; both exactly (no conversion). *)
Lemma ctx_ok_vtys {Γ parv Ps Ξi P' I' env s Δ pp0} :
  wf_local Σ (Γ ,,, Ps ,,, Ξi) ->
  vtys Γ (List.rev parv) (List.rev (P' ++ I')) (Ps ,,, Ξi) ->
  #|Ps| = #|pp0| -> P' = map (subst0 s) pp0 ->
  vtys Γ env s Δ ->
  forall ctx rf bound, ILLazyTyped.ctx_ok (ltf Γ) parv ctx rf bound ->
  forall B rts, ctx_rd Γ (#|Ps| + #|Ξi|) #|Ξi| ctx B -> closedn_ctx #|pp0| B -> wf_local Σ (Γ ,,, Ps ,,, B) ->
  All2 (fun v a => ∑ A, vty Γ v a A) rf rts ->
  subslet Σ Γ (bctx_subst P' B rts) (subst_context (List.rev P') 0 B) ->
  vtys Γ (bound ++ List.rev parv) (bctx_subst P' B rts ++ List.rev (P' ++ I')) (Ps ,,, Ξi ,,, lift_context #|Ξi| 0 B)
  × vtys Γ (bound ++ env) (bctx_subst P' B rts ++ s) (Δ ,,, subst_context (List.rev pp0) 0 B).
Proof.
  intros wfΘ hb hlP eP hs ctx rf bound hok.
  pose proof (vtys_length hb) as [_ lb].
  rewrite List.length_rev, length_app, app_context_length in lb.
  assert (hlI : #|Ξi| = #|I'|) by (subst P'; rewrite length_map in lb; lia).
  induction hok as [rf|na bd cx rf sb th hcx IH htk|na cx a rf sb hcx IH];
    intros B rts hrd hcl hwf hrf hsl.
  - destruct B; [|destruct hrd]. cbn. split; [exact hb|exact hs].
  - destruct B as [|[na' [X|] T sd] B']; cbn in hrd; [destruct hrd| |destruct hrd as [[] _]].
    destruct hrd as [hc hrd].
    rewrite closedn_ctx_cons in hcl. apply andb_prop in hcl as [hcl hcd].
    cbn in hcd. apply andb_prop in hcd as [hcX hcT].
    pose proof (All_local_env_tip hwf) as [hwf' hj].
    pose proof (hX := unlift_TermTyp hj). cbn in hX.
    cbn [bctx_subst decl_body] in hsl |- *. set (S' := bctx_subst P' B' rts) in *.
    rewrite subst_context_snoc in hsl.
    destruct (IH B' rts hrd hcl hwf' hrf (subslet_tail hsl)) as [hi hii].
    pose proof (vtys_length hi) as [_ li].
    rewrite length_app, List.length_rev, length_app, !app_context_length, lift_context_length in li.
    assert (hlS : #|S'| = #|B'|) by (unfold S'; lia).
    assert (e1 : forall Y, subst0 (S' ++ List.rev (P' ++ I')) (lift #|Ξi| #|B'| Y) = subst0 (S' ++ List.rev P') Y).
    { intros Y. rewrite hlI, <- hlS. apply let_slot_lift. }
    assert (e2 : forall Y, closedn (#|pp0| + #|B'|) Y ->
              subst0 (S' ++ s) (subst (List.rev pp0) #|B'| Y) = subst0 (S' ++ List.rev P') Y).
    { intros Y hY. rewrite <- hlS, eP. apply let_slot_env. rewrite hlS. exact hY. }
    pose proof (hT0 := PCUICWeakeningTyp.weakening_typing (Γ := Γ ,,, Ps) (Γ' := B') (Γ'' := Ξi) wfΘ hX).
    assert (hT0' : Σ ;;; Γ ,,, (Ps ,,, Ξi ,,, lift_context #|Ξi| 0 B') |- lift #|Ξi| #|B'| X : lift #|Ξi| #|B'| T)
      by (rewrite !app_context_assoc; exact hT0).
    clear hT0. rename hT0' into hT0.
    assert (hc' : code_at Γ #|Ps ,,, Ξi ,,, lift_context #|Ξi| 0 B'| bd (lift #|Ξi| #|B'| X)).
    { replace #|Ps ,,, Ξi ,,, lift_context #|Ξi| 0 B'| with (#|B'| + (#|Ps| + #|Ξi|))%nat
        by (rewrite !app_context_length, lift_context_length; lia). exact hc. }
    assert (hv : vty Γ (Tthunk (None, bd, sb ++ List.rev parv) th)
                  (subst0 (S' ++ List.rev (P' ++ I')) (lift #|Ξi| #|B'| X))
                  (subst0 (S' ++ List.rev (P' ++ I')) (lift #|Ξi| #|B'| T))).
    { eapply vty_thunk; [exact hi|exact hc'|exact hT0|].
      destruct (htk (_, _) (ceval_sub0' wfΣ hInj decls tbd Ld hi hc' hT0)) as [hbot|[[t' [hv' cv]] hnt]].
      + left. exact hbot.
      + right. exists t'. cbn in hv', cv. split; [exact hv'|split; [exact hnt|exact cv]]. }
    pose proof (cr := conv_refl (vty_typing wfΣ hInj hv)).
    split.
    + rewrite lift_context_snoc0, Nat.add_0_r, <- (e1 X).
      eapply vtys_def; [exact hi|exact hv|exact cr].
    + rewrite (subst_context_snoc (List.rev pp0) 0 B'), Nat.add_0_r. rewrite <- (e1 X).
      assert (hv2 : vty Γ (Tthunk (None, bd, sb ++ List.rev parv) th) (subst0 (S' ++ List.rev (P' ++ I')) (lift #|Ξi| #|B'| X))
                      (subst0 (S' ++ s) (subst (List.rev pp0) #|B'| T)))
        by (rewrite (e2 T hcT), <- (e1 T); exact hv).
      assert (cr2 : conv Γ (subst0 (S' ++ s) (subst (List.rev pp0) #|B'| X)) (subst0 (S' ++ List.rev (P' ++ I')) (lift #|Ξi| #|B'| X))
                      (subst0 (S' ++ s) (subst (List.rev pp0) #|B'| T)))
        by (rewrite (e2 T hcT), (e2 X hcX), <- (e1 T), <- (e1 X); exact cr).
      eapply vtys_def; [exact hii|exact hv2|exact cr2].
  - destruct B as [|[na' [X|] T sd] B']; cbn in hrd; [destruct hrd|destruct hrd as [[=] _]|].
    destruct hrd as [_ hrd].
    rewrite closedn_ctx_cons in hcl. apply andb_prop in hcl as [hcl hcd].
    cbn in hcd. rename hcd into hcT.
    pose proof (All_local_env_tip hwf) as [hwf' _].
    depelim hrf. destruct s0 as [A ha]. rename y into a', l' into rts'.
    cbn [bctx_subst decl_body] in hsl |- *. set (S' := bctx_subst P' B' rts') in *.
    rewrite subst_context_snoc in hsl. pose proof (hta := subslet_ass_inv hsl). cbn in hta.
    destruct (IH B' rts' hrd hcl hwf' hrf (subslet_tail hsl)) as [hi hii].
    pose proof (vtys_length hi) as [_ li].
    rewrite length_app, List.length_rev, length_app, !app_context_length, lift_context_length in li.
    assert (hlS : #|S'| = #|B'|) by (unfold S'; lia).
    assert (e1 : subst0 (S' ++ List.rev (P' ++ I')) (lift #|Ξi| #|B'| T) = subst0 S' (subst (List.rev P') (#|B'| + 0) T)).
    { rewrite hlI, <- hlS, let_slot_lift, subst_app_simpl, Nat.add_0_r. reflexivity. }
    assert (e2 : subst0 (S' ++ s) (subst (List.rev pp0) (#|B'| + 0) T) = subst0 S' (subst (List.rev P') (#|B'| + 0) T)).
    { rewrite Nat.add_0_r, <- hlS, eP, let_slot_env, subst_app_simpl; [reflexivity|]. rewrite hlS. exact hcT. }
    pose proof (hv := vty_retype wfΣ hInj decls tbd Ld ha hta).
    split.
    + assert (hv1 : vty Γ a a' (subst0 (S' ++ List.rev (P' ++ I')) (lift #|Ξi| (#|B'| + 0) T)))
        by (rewrite Nat.add_0_r, e1; exact hv).
      rewrite lift_context_snoc0. eapply vtys_ass; [exact hi|exact hv1].
    + assert (hv2 : vty Γ a a' (subst0 (S' ++ s) (subst (List.rev pp0) (#|B'| + 0) T)))
        by (rewrite e2; exact hv).
      rewrite (subst_context_snoc (List.rev pp0) 0 B'). eapply vtys_ass; [exact hii|exact hv2].
Qed.

Lemma alpha_subst_instance u {Γ Δ} : eq_context_upto_names Γ Δ -> eq_context_upto_names Γ@[u] Δ@[u].
Proof.
  intros h. apply All2_map. eapply All2_impl; [exact h|].
  intros d d' r. destruct r; constructor; cbn; subst; auto.
Qed.

(** The smashed parameter-and-index telescope [Ps ,,, Ξi] of a typed case, inhabited by its
    parameters and indices, and the branch context well-formed over [Ps]. *)
Lemma case_let_frame {Γ ci p c brs U k br} : Σ ;;; Γ |- tCase ci p c brs : U -> nth_error brs k = Some br ->
  ∑ Ps Ξi, wf_local Σ (Γ ,,, Ps ,,, (bcontext br)@[puinst p]) × wf_local Σ (Γ ,,, Ps ,,, Ξi) ×
    subslet Σ Γ (List.rev (pparams p ++ pindices p)) (Ps ,,, Ξi) × (#|Ps| = #|pparams p|) ×
    (context_assumptions (Ps ,,, Ξi) = #|Ps ,,, Ξi|).
Proof.
  intros hU hk. pose proof (wfΓ := typing_wf_local hU).
  destruct (annotated_case_parts hU) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct hb as [_ hb].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hb hk) as [cd [hcd [alpha _]]].
  destruct hs as [_ wfpr hcons _ _ _ _ hinst _ _ _ _].
  set (u := puinst p) in *.
  exists (smash_context [] (ind_params md)@[u]), (expand_lets_ctx (ind_params md)@[u] (smash_context [] (ind_indices id)@[u])).
  assert (eΘ : smash_context [] (ind_telescope md id u) =
    smash_context [] (ind_params md)@[u] ,,, expand_lets_ctx (ind_params md)@[u] (smash_context [] (ind_indices id)@[u])).
  { unfold ind_telescope. rewrite subst_instance_app_ctx. apply annotated_smash_app. }
  pose proof (wΘ := annotated_wf_smash (conv_boundary_ind_telescope wfΓ hd hcons).1).
  rewrite eΘ, app_context_assoc in wΘ.
  split; [|split; [exact wΘ|split; [|split]]].
  - pose proof (hw := conv_boundary_cstr_telescope wfΓ (conj hd hcd) hcons).
    unfold cstr_telescope in hw. rewrite app_context_assoc in hw.
    destruct (All_local_env_app_inv hw) as [hwP hwA].
    pose proof (hs := annotated_wf_smash_gen hwP hwA).
    rewrite PCUICSigmaCalculus.smash_context_acc in hs.
    pose proof (hall := All_local_env_app wfΓ hs).
    change (subst_context _ _ _ ++ _) with (smash_context [] (ind_params md)@[u] ,,, expand_lets_ctx (ind_params md)@[u] (cstr_args cd)@[u]) in hall.
    rewrite <- subst_instance_expand_lets_ctx in hall.
    rewrite app_context_assoc in hall.
    eapply PCUICProofSubstitution.wf_local_alpha_context; [|exact hall].
    apply All2_app; [apply alpha_subst_instance, PCUICAlphaCase.eq_context_upto_names_sym, alpha|reflexivity].
  - rewrite <- eΘ.
    exact (annotated_subslet_smash (ctx_inst_context_subst hinst)
      (ctx_inst_subslet (conv_boundary_ind_telescope wfΓ hd hcons).1 hinst)).
  - rewrite smash_context_length, context_assumptions_subst_instance. cbn.
    pose proof (on_declared_inductive hd) as [oi _].
    rewrite (onNpars oi). exact (eq_sym (proj1 wfpr)).
  - rewrite <- eΘ, smash_context_length, context_assumptions_smash_context. cbn. reflexivity.
Qed.


(** A case's IL parameters [pars] (= [case_pars]: the parameters, then the inverted indices) are the
    codes of the term's parameters and indices. *)
Lemma code_case_pars {Γ d ci pars pr c brs ci0 p0 c0 brs0} :
  code_at Γ d (Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) ->
  All2 (code_at Γ d) pars (pparams p0 ++ pindices p0).
Proof.
  intros [e [L N]]. cbn [nmh] in N.
  apply andb_prop in N as [N _]. apply andb_prop in N as [N _]. apply andb_prop in N as [N _].
  unfold ValueTyped.tsd in e. cbn [strip trans] in e. rewrite LazyReflect.tr_case in e.
  apply (f_equal (fun c => match c with Icase _ ps _ _ _ => ps | _ => [] end)) in e as ep. cbv beta iota in ep.
  unfold LazyReflect.case_pars in ep. cbn [LazyFront.T.pparams LazyFront.T.pinvert] in ep.
  rewrite !map_map, <- map_app in ep.
  cbn [trans] in L. rewrite LazyReflect.lv_case in L.
  apply Forall_inv_tail, Forall_inv_tail in L.
  apply Stdlib.Lists.List.Forall_app in L as [L1 L]. apply Stdlib.Lists.List.Forall_app in L as [L2 _].
  pose proof (L12 := proj2 (Stdlib.Lists.List.Forall_app _ _ _) (conj L1 L2)).
  rewrite <- concat_app, <- map_app in L12. clear L1 L2. rename L12 into L1.
  apply Stdlib.Lists.List.Forall_concat in L1. rewrite Stdlib.Lists.List.Forall_map in L1.
  cbn [LazyReflect.T.pparams] in L1. rewrite <- map_app, Stdlib.Lists.List.Forall_map in L1.
  clear e. revert pars ep L1 N. generalize (pparams p0 ++ pindices p0) as ts.
  induction ts as [|t ts IH]; intros [|q pars] ep L1 N; cbn in ep; try discriminate; [constructor|].
  injection ep as e1 e2. cbn [forallb] in N. apply andb_prop in N as [N1 N2].
  constructor; [split; [exact e1|split; [exact (Forall_inv L1)|exact N1]]|exact (IH _ e2 (Forall_inv_tail L1) N2)].
Qed.

Lemma ctx_inst_typed {Γ args Δ} : ctx_inst (typing Σ) Γ args Δ -> All (fun a => ∑ T, Σ ;;; Γ |- a : T) args.
Proof. induction 1; [constructor|constructor; [eexists; eassumption|assumption]|assumption]. Qed.

Lemma All2_All_r_prod {A B} {P : A -> B -> Prop} {Q : B -> Type} {l l'} :
  All2 P l l' -> All Q l' -> All2 (fun a b => P a b × Q b) l l'.
Proof. induction 1; intros h; depelim h; constructor; auto. Qed.

(** [ck_iota_let]: a case on a constructor whose branch binds lets steps to the branch body, the
    slots [bound] ([ctx_ok]: the fields, and the let thunks over [bound ++ rev parv]) in front of
    the environment.  The let thunks are typed exactly (no conversion) in the smashed parameter and
    index telescope of the scrutinee's type, which [parv] inhabits ([ctx_ok_vtys]). *)
Lemma ck_iota_let (hok : iota_ok) {Γ ci pars pr c brs env sc args T R ctx b fields parv bound} :
  ccase Γ ci pars pr c brs env sc args T R -> tblock_ok sc ->
  iota_br F mr ci brs sc = Some (ctx, b) -> has_let ctx = true ->
  ILLazyTyped.case_ok (ltf Γ) mr (ci_npar_i ci) sc fields ->
  ILLazyTyped.mk_ok (ltf Γ) pars env parv ->
  ILLazyTyped.ctx_ok (ltf Γ) parv ctx (List.rev fields) bound ->
  ∑ T', ceval Γ b (bound ++ env) args T' R × rs Γ T T'.
Proof.
  intros (Δ & s & ci0 & p0 & c0 & brs0 & B & tv & Tv & sp & hs & hc & ht & hv & hsp & -> & hT) hbo hib hhl hco hmk hbc.
  rewrite iota_br_eq in hib. unfold ILLazyMachine.trd in hib.
  destruct (f_iota F && tis_ctor sc && gidx_eqb (cr_ind (mr_rd mr) (tctor_r sc)) (ci_ind_i ci)) eqn:et;
    [|discriminate hib].
  apply andb_prop in et as [et hg]. apply andb_prop in et as [_ htc].
  destruct (nth_error brs (cr_c (mr_rd mr) (tctor_r sc))) as [[ctx' b']|] eqn:hk; [|discriminate hib].
  cbn [fst] in hib.
  destruct (Nat.eqb_spec (tctor_n sc) (ci_npar_i ci + iassum ctx')) as [hn|]; [|discriminate hib].
  injection hib as -> ->.
  destruct (iota_scr hv htc hbo hco) as (ind & k & u & targs & -> & hcr & hlen & hfl).
  destruct (hok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hcr hg hk) as (-> & ek & enp & hrel & _ & hrd).
  rewrite ek in hk.
  destruct (code_case_branch decls tbd Ld hc hk) as (br0 & hb0 & hcb).
  specialize (hrd _ _ ht hhl _ hb0).
  destruct (case_branch_facts ht hb0) as [[B' hB'] hcl].
  destruct (annotated_mkApps_head hT) as [U hU].
  set (br' := map_branch_k (subst s) id 0 br0).
  assert (hb' : nth_error (map_branches_k (subst s) id 0 brs0) k = Some br').
  { rewrite List.nth_error_map, hb0. reflexivity. }
  destruct (case_let_frame hU hb') as (Ps & Ξi & wB & wΘ & hslΘ & lPs & caΘ).
  destruct (iota_fields_subslet wfΣ hInj hU hb') as (sb & hcs & hsl).
  set (P' := map (subst0 s) (pparams p0)) in *. set (I' := map (subst0 s) (pindices p0)) in *.
  set (Bu := (bcontext br0)@[puinst p0]) in *.
  change (inst_case_branch_context _ br') with (subst_context (List.rev P') 0 Bu) in hcs, hsl.
  change (pparams (map_predicate_k id (subst s) 0 p0) ++ pindices (map_predicate_k id (subst s) 0 p0))
    with (P' ++ I') in hslΘ.
  change (#|pparams (map_predicate_k id (subst s) 0 p0)|) with #|P'| in lPs.
  change (bcontext br') with (bcontext br0) in wB. change (puinst (map_predicate_k id (subst s) 0 p0)) with (puinst p0) in wB.
  fold Bu in wB.
  rewrite enp in hfl.
  pose proof (hca := context_subst_length2 hcs).
  rewrite context_assumptions_subst_context, length_skipn in hca.
  set (rts := List.rev (skipn (ci_npar ci0) targs)).
  assert (hca' : context_assumptions Bu = #|rts|) by (unfold rts; rewrite List.length_rev, length_skipn; lia).
  pose proof (bctx_subst_context_subst P' Bu rts hca') as hcs'.
  unfold rts in hcs'. rewrite List.rev_involutive in hcs'.
  pose proof (context_subst_fun hcs hcs') as ->. clear hcs hcs'.
  destruct (annotated_case_parts ht) as [ps [md1 [id1 [hd1 [_ [_ [hside _]]]]]]].
  destruct hside as [_ _ _ _ _ _ _ hinst _ _ _ _].
  pose proof (hpars := mk_ok_vty hmk hs (All2_All_r_prod (code_case_pars hc) (ctx_inst_typed hinst))).
  rewrite map_app in hpars. fold P' I' in hpars.
  assert (h0 : vtys Γ [] [] []) by constructor.
  assert (hsl0 : subslet Σ Γ (List.rev (P' ++ I')) (subst_context [] 0 (Ps ,,, Ξi)))
    by (rewrite subst0_context; exact hslΘ).
  pose proof (hbase := vtys_app_ass h0 caΘ (All2_rev _ _ _ _ _ hpars) hsl0).
  rewrite !app_nil_r, app_context_nil_l in hbase.
  pose proof (subslet_length hslΘ) as lΘ. rewrite List.length_rev, length_app, app_context_length in lΘ.
  assert (lPs' : #|Ps| = #|pparams p0|) by (rewrite lPs; unfold P'; apply length_map).
  assert (lΞ : #|Ξi| = #|pindices p0|) by (unfold I', P' in lΘ; rewrite !length_map in lΘ; lia).
  assert (hrd' : ctx_rd Γ (#|Ps| + #|Ξi|) #|Ξi| ctx Bu) by (rewrite lPs', lΞ; exact hrd).
  assert (hclB : closedn_ctx #|pparams p0| Bu) by (unfold Bu; rewrite closedn_subst_instance_context; exact hcl).
  destruct (ctx_ok_vtys wΘ hbase lPs' eq_refl hs ctx _ _ hbc Bu rts hrd' hclB wB (All2_rev _ _ _ _ _ hfl) hsl)
    as [_ hse].
  assert (eBu : context_assumptions Bu = context_assumptions (bcontext br0))
    by (unfold Bu; apply context_assumptions_subst_instance).
  assert (step : rs Γ (tCase ci0 (map_predicate_k id (subst s) 0 p0) (tConstruct ci0 k u targs)
                         (map_branches_k (subst s) id 0 brs0))
                   (subst0 (bctx_subst P' Bu rts ++ s) br0.(bbody))).
  { intros A hA.
    destruct (annotated_case_parts hU) as [ps' [md' [id' [hd' _]]]].
    assert (hlt : #|targs| = (ci_npar ci0 + context_assumptions br'.(bcontext))%nat).
    { change (br'.(bcontext)) with br0.(bcontext). lia. }
    pose proof (OriginTyped.iota_sound wfΣ hInj Γ ci0 md' id' k u targs _ _ br' hd' (hrel _ _ hd') hb'
      hlt A hA) as h.
    unfold iota_red in h.
    change (inst_case_branch_context _ br') with (subst_context (List.rev P') 0 Bu) in h.
    change (bbody br') with (subst s (#|bcontext br0| + 0) (bbody br0)) in h. rewrite Nat.add_0_r in h.
    fold rts in h. rewrite <- (iota_branch_subst P' Bu rts _ hca') in h.
    rewrite (subst_app_simpl' _ _ 0 _ #|br0.(bcontext)|);
      [|rewrite (bctx_subst_length _ _ _ hca'); unfold Bu; symmetry; apply subst_instance_length].
    exact h. }
  pose proof (rr := mkApps_rs step (ValueTypedRowsEval.spine_rel_refl Γ sp)).
  exists (mkApps (subst0 (bctx_subst P' Bu rts ++ s) br0.(bbody)) sp). split; [|exact rr].
  eapply ce_spine; [exact hse| |rewrite <- app_context_assoc in hB'; exact hB'|exact hsp|exact (snd (rs_typing rr hT))].
  rewrite app_context_length, subst_context_length. unfold Bu. rewrite subst_instance_length. exact hcb.
Qed.

End Rows3.
