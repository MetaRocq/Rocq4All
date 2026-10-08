(* Distributed under the terms of the MIT license. *)
(** Constructor observers, their declared contexts, and field computation. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
  PCUICCases PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWeakeningTyp PCUICWfUniverses PCUICClosedTyp
  PCUICCaseInstantiation PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICIrrelevantIota
  PCUICRenameTyp PCUICCtxInst PCUICSigmaCalculus PCUICBranchInstantiation
  PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICSubstitution PCUICContextSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalValueInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition constant_observer_predicate (predctx : context) (p : predicate term) X sx :=
  mk_predicate p.(pparams) p.(pindices) sx p.(puinst) p.(pcontext)
    (lift0 #|predctx| X).

Definition constant_observer_branch (br : branch term) value :=
  mk_branch br.(bcontext) (lift0 #|br.(bcontext)| value).

Definition constant_observer_branches (brs : list (branch term)) values :=
  mapi (fun i br => constant_observer_branch br (values i)) brs.

Definition observer_tag_name : aname :=
  {| binder_name := nAnon; binder_relevance := Relevant |}.

Definition observer_tag_sort := Sort.super Sort.type0.

Definition observer_tag_payload (hit : bool) : term :=
  if hit then tSort Sort.type0 else
    tProd observer_tag_name observer_tag_sort observer_tag_sort (tSort Sort.type0) (tSort Sort.type0).

Lemma observer_expand_lets_lift Δ value :
  expand_lets Δ (lift0 #|Δ| value) = lift0 (context_assumptions Δ) value.
Proof.
  unfold expand_lets, expand_lets_k.
  rw Nat.add_0_l simpl_lift; try lia.
  rw (Nat.add_comm (context_assumptions Δ) #|Δ|).
  apply simpl_subst'; [symmetry; apply extended_subst_length|lia].
Qed.

Lemma constant_observer_branch_iota npar p args br value :
  #|args| = (npar + context_assumptions br.(bcontext))%nat ->
  iota_red npar p args (constant_observer_branch br value) = value.
Proof.
  intro arity.
  change (subst (List.rev (List.skipn npar args)) 0
    (expand_lets (inst_case_branch_context p br) (lift0 #|br.(bcontext)| value)) = value).
  rw -(inst_case_branch_context_length p br) observer_expand_lets_lift.
  apply simpl_subst_k.
  rw List.length_rev List.length_skipn /inst_case_branch_context inst_case_context_assumptions.
  lia.
Qed.

(** [to_extended_list] indexes the assumptions of a branch, skipping lets.
    A branch variable selected this way computes to the corresponding field
    in the constructor's forward argument list. *)
Lemma observer_branch_field_iota npar p args br m n field :
  #|args| = (npar + context_assumptions br.(bcontext))%nat ->
  nth_error (to_extended_list br.(bcontext)) m = Some (tRel n) ->
  br.(bbody) = tRel n ->
  nth_error (List.skipn npar args) m = Some field ->
  iota_red npar p args br = field.
Proof.
  intros arity variable body selected.
  set (Δ := inst_case_branch_context p br).
  assert (count : context_assumptions Δ = #|List.skipn npar args|).
  { unfold Δ, inst_case_branch_context.
    rw inst_case_context_assumptions List.length_skipn. lia. }
  pose proof (mk_ctx_subst_spec count) as substitution.
  assert (variables : to_extended_list Δ = to_extended_list br.(bcontext)).
  { unfold Δ, inst_case_branch_context, inst_case_context, to_extended_list.
    rw to_extended_list_k_subst map_subst_instance_to_extended_list_k. reflexivity. }
  pose proof (f_equal (fun l => nth_error l m)
    (context_subst_subst_to_extended_list_k substitution)) as fieldSubstitution.
  fold (to_extended_list Δ) in fieldSubstitution.
  rw nth_error_map variables variable selected in fieldSubstitution.
  cbn in fieldSubstitution. injection fieldSubstitution as fieldSubstitution.
  unfold iota_red. rw body.
  change (subst (List.rev (List.skipn npar args)) 0 (expand_lets Δ (tRel n)) = field).
  rw -(context_subst_subst_expand_lets _ _ _ _ 0 substitution).
  exact fieldSubstitution.
Qed.

Example observer_field_before_let p parameter field next :
  let context := [vass observer_tag_name observer_tag_sort (tSort Sort.type0);
    vdef observer_tag_name observer_tag_sort (tRel 0) (tSort Sort.type0);
    vass observer_tag_name observer_tag_sort (tSort Sort.type0)] in
  iota_red 1 p [parameter; field; next] (mk_branch context (tRel 2)) = field.
Proof.
  cbn zeta. eapply observer_branch_field_iota with (m := 0); reflexivity.
Qed.

Example observer_field_after_let p parameter previous field :
  let context := [vass observer_tag_name observer_tag_sort (tSort Sort.type0);
    vdef observer_tag_name observer_tag_sort (tRel 0) (tSort Sort.type0);
    vass observer_tag_name observer_tag_sort (tSort Sort.type0)] in
  iota_red 1 p [parameter; previous; field] (mk_branch context (tRel 0)) = field.
Proof.
  cbn zeta. eapply observer_branch_field_iota with (m := 1); reflexivity.
Qed.

Lemma observer_mapi_identity {A} (l : list A) : mapi (fun _ x => x) l = l.
Proof.
  unfold mapi. generalize 0. induction l; intros n; cbn; [reflexivity|now rw IHl].
Qed.

Lemma observer_Forall2_mapi_right {A B} (P : A -> B -> Prop) f l r :
  Forall2 P l r -> (forall i x y, P x y -> P x (f i y)) ->
  Forall2 P l (mapi f r).
Proof.
  intros paired stable. unfold mapi. generalize 0.
  induction paired; intros n; cbn; constructor; auto.
Qed.

Section ObserverTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Branch contexts come from the declaration and its parameter instance;
    their well-formedness does not require an existing case expression. *)
Lemma declared_observer_branch_context {Γ ind k md id cd u pars} :
  wf_local Σ Γ ->
  declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd)).
Proof.
  intros wfΓ declared consistent parameters.
  pose proof (conv_boundary_cstr_telescope wfΓ declared consistent) as wfConstructor.
  unfold cstr_telescope in wfConstructor.
  rw app_context_assoc in wfConstructor.
  pose proof (All_local_env_app_inv wfConstructor).1 as wfParameters.
  pose proof (ctx_inst_subslet wfParameters parameters) as substitution.
  pose proof (substitution_wf_local substitution wfConstructor) as wfBranch.
  pose proof (ctx_inst_context_subst parameters) as parameterSubstitution.
  assert (arity : #|pars| = context_assumptions md.(ind_params)@[u]).
  { pose proof (ctx_inst_length parameters) as lengthParameters.
    now rw context_assumptions_rev in lengthParameters. }
  assert (instantiated : subst_context (ctx_inst_sub parameters) 0 cd.(cstr_args)@[u] =
      inst_case_context pars u (cstr_branch_context ind md cd)).
  { unfold inst_case_context, cstr_branch_context.
    rw (context_subst_subst_extended_subst _ _ _ parameterSubstitution).
    rw (subst_context_map_subst_expand_lets _ _ _).
    - rw List.length_rev. symmetry. exact arity.
    - now rw subst_instance_expand_lets_ctx. }
  now rw instantiated in wfBranch.
Qed.

Lemma constructor_observer_parameters {Γ ind k md id cd u args T} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  ctx_inst (typing Σ) Γ (firstn md.(ind_npars) args)
    (List.rev md.(ind_params)@[u]).
Proof.
  intros declared typed.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as arguments.
  unfold cstr_telescope in arguments. rw /app_context rev_app_distr in arguments.
  destruct (ctx_inst_app_inv arguments) as [parameters fields].
  clear fields.
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive (proj1 declared)).1) in parameters.
  exact parameters.
Qed.


(** All branches of the family use the same parameter spine, even when
    the scrutinee is built with a different constructor. *)
Lemma constructor_observer_branch_contexts {Γ ind k md id cd u args T} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
  wf_local Σ (Γ ,,, inst_case_context (firstn md.(ind_npars) args) u
    (cstr_branch_context ind md branchDecl)).
Proof.
  intros declared typed j branchDecl selected.
  apply (declared_observer_branch_context (k := j) (id := id));
    [exact (typing_wf_local typed)|exact (conj (proj1 declared) selected)
    |exact (constructor_instance_consistent declared typed)
    |exact (constructor_observer_parameters declared typed)].
Qed.

(** The index portion of the predicate context is likewise obtained from
    the declared arity by substituting the typed parameter spine. *)
Lemma declared_observer_index_context {Γ ind md id u pars} :
  wf_local Σ Γ ->
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u
    (expand_lets_ctx md.(ind_params) id.(ind_indices))).
Proof.
  intros wfΓ declared consistent parameters.
  pose proof (conv_boundary_ind_telescope wfΓ declared consistent).1 as wfArity.
  unfold ind_telescope in wfArity. rw subst_instance_app_ctx app_context_assoc in wfArity.
  pose proof (All_local_env_app_inv wfArity).1 as wfParameters.
  pose proof (ctx_inst_subslet wfParameters parameters) as substitution.
  pose proof (substitution_wf_local substitution wfArity) as wfIndices.
  pose proof (ctx_inst_context_subst parameters) as parameterSubstitution.
  assert (arity : context_assumptions md.(ind_params)@[u] = #|List.rev pars|).
  { pose proof (ctx_inst_length parameters) as lengthParameters.
    rw context_assumptions_rev in lengthParameters.
    now rw List.length_rev. }
  unfold inst_case_context.
  rw (context_subst_subst_extended_subst _ _ _ parameterSubstitution)
    (subst_context_map_subst_expand_lets _ _ _ arity)
    -subst_instance_expand_lets_ctx in wfIndices.
  exact wfIndices.
Qed.

Lemma observer_tag_payload_typed {Γ} : wf_local Σ Γ -> forall hit,
  typing Σ Γ (observer_tag_payload hit) (tSort observer_tag_sort).
Proof.
  intros wfΓ hit.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typed0.
  destruct hit; [exact typed0|].
  assert (judge : lift_typing typing Σ Γ
      (j_vass_s observer_tag_name (tSort Sort.type0) observer_tag_sort)).
  { split; [exact tt|]. exists observer_tag_sort. split; [exact typed0|]. now split. }
  pose proof (type_Sort Σ (Γ ,, vass observer_tag_name observer_tag_sort (tSort Sort.type0))
    Sort.type0 (localenv_cons_abs wfΓ judge) (wf_sort_type0 Σ)) as codomain.
  pose proof (type_Prod Σ Γ observer_tag_name (tSort Sort.type0) (tSort Sort.type0)
    observer_tag_sort observer_tag_sort judge codomain) as product.
  rw sort_of_product_idem in product. exact product.
Qed.

Lemma constant_observer_branch_type
    {Γ ci p ps md id cd br k indices X sx} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let oldtype := case_branch_type ci.(ci_ind) md id p br (case_motive predctx p) k cd in
  let q := constant_observer_predicate predctx p X sx in
  let newtype := case_branch_type ci.(ci_ind) md id q
    (constant_observer_branch br (tRel 0)) (case_motive predctx q) k cd in
  declared_inductive Σ ci.(ci_ind) md id ->
  nth_error id.(ind_ctors) k = Some cd ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices predctx ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
  wf_local Σ (Γ ,,, oldtype.1) ->
  typing Σ (Γ ,,, oldtype.1) oldtype.2 (tSort ps) ->
  typing Σ Γ X (tSort sx) ->
  typing Σ (Γ ,,, newtype.1) newtype.2 (tSort sx) ×
  cumulSpec0 typing Σ (Γ ,,, newtype.1) Conv newtype.2
    (lift0 #|br.(bcontext)| X) (tSort sx).
Proof.
  intros predctx oldtype q newtype declared selected side alpha wfBranch sorted typedX.
  set (n := #|cd.(cstr_args)|).
  set (args := map (subst (List.rev p.(pparams)) n)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) n)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))) ++
    [tConstruct ci.(ci_ind) k p.(puinst)
      (map (lift0 n) p.(pparams) ++ to_extended_list cd.(cstr_args))]).
  assert (lengthBranch : #|oldtype.1| = n).
  { unfold oldtype. rw case_branch_type_fst (case_branch_context_eq alpha).
    unfold inst_case_branch_context. rw inst_case_context_length.
    pose proof (All2_length alpha) as lengths. rw cstr_branch_context_length in lengths.
    exact lengths. }
  assert (lengthCache : #|br.(bcontext)| = n).
  { pose proof (All2_length alpha) as lengths. now rw cstr_branch_context_length in lengths. }
  assert (arity : #|args| = context_assumptions (lift_context n 0 predctx)).
  { unfold args. rw length_app !length_map /=
      (declared_constructor_indices_length (conj declared selected))
      context_assumptions_lift_context.
    destruct side as [_ _ _ _ cache _ _ _ _ _ _ _].
    unfold predctx. rw (case_predicate_context_eq cache).
    rw /inst_case_predicate_context inst_case_context_assumptions
      (eq_context_upto_names_context_assumptions _ _ cache).
    rw /ind_predicate_context /= /expand_lets_ctx /expand_lets_k_ctx
      !context_assumptions_subst_context context_assumptions_lift_context. lia. }
  assert (walk : ctx_inst (typing Σ) (Γ ,,, oldtype.1) args
      (List.rev (lift_context n 0 predctx))).
  { eapply ctx_inst_of_app_spine; [exact arity|exact sorted]. }
  assert (wfExtended : wf_local Σ (Γ ,,, oldtype.1 ,,, lift_context n 0 predctx)).
  { rw -lengthBranch. apply weakening_wf_local; [|exact wfBranch].
    destruct side; assumption. }
  pose proof (weakening Σ Γ oldtype.1 X (tSort sx) wfΣ wfBranch typedX) as typedLift.
  pose proof (annotated_constant_application wfExtended walk typedLift) as result.
  unfold newtype, case_branch_type, case_branch_type_gen, case_motive,
    q, constant_observer_predicate, constant_observer_branch.
  cbn -[predctx lift_context app_spine].
  rw lift_it_mkLambda_or_LetIn. cbn -[predctx lift_context app_spine].
  rw lift_context_length in result.
  assert (body : lift n (#|predctx| + 0) (lift0 #|predctx| X) =
    lift0 #|predctx| (lift0 #|oldtype.1| X)).
  { rw lengthBranch Nat.add_0_r. rw !simpl_lift; try lia. f_equal. lia. }
  rw body. rw lengthBranch in result |- *. rw lengthCache. exact result.
Qed.

Theorem constant_case_observer_typing
    {Γ ci p c brs oldT md id X sx} (values : nat -> term) :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let q := constant_observer_predicate predctx p X sx in
  let ci' := mk_case_info ci.(ci_ind) ci.(ci_npar) (relevance_of_sort sx) in
  declared_inductive Σ ci.(ci_ind) md id ->
  typing Σ Γ (tCase ci p c brs) oldT ->
  is_allowed_elimination id.(ind_kelim) sx ->
  typing Σ Γ X (tSort sx) ->
  (forall i, typing Σ Γ (values i) X) ->
  typing Σ Γ (tCase ci' q c (constant_observer_branches brs values)) X.
Proof.
  intros predctx q ci' declared typed allowed typedX typedValues.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed)
    as (ps & md0 & id0 & declaration & motive & scrutinee & side & branches).
  assert (md0 = md /\ id0 = id) as [-> ->].
  { pose proof declaration as dg. pose proof declared as dg'.
    unshelve eapply declared_inductive_to_gen in dg; tea.
    unshelve eapply declared_inductive_to_gen in dg'; tea.
    destruct (declared_inductive_inj dg dg') as [sameMd sameId].
    now split. }
  assert (newSide : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
      Σ Γ ci' q sx md id p.(pindices) predctx).
  { destruct side. constructor; try assumption; reflexivity. }
  assert (newMotive : typing Σ (Γ ,,, predctx) q.(preturn) (tSort sx)).
  { unfold q, constant_observer_predicate; cbn.
    exact (weakening Σ Γ predctx X (tSort sx) wfΣ
      (typing_wf_local motive) typedX). }
  assert (newBranches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing
      Σ Γ ci' q sx md id (case_motive predctx q)
      (constant_observer_branches brs values)).
  { destruct branches as [wellformed paired]. constructor.
    - unfold constant_observer_branches, wf_branches.
      eapply observer_Forall2_mapi_right; [exact wellformed|].
      intros i cd br valid. exact valid.
    - unfold constant_observer_branches.
      rw -(observer_mapi_identity id.(ind_ctors)).
      apply All2i_mapi.
      eapply All2i_impl; [exact (All2i_nth_hyp _ _ _ paired)|].
      intros i cd br [selected [alpha [wfBranch [bodyOld sortedOld]]]].
      split; [exact alpha|].
      split; [exact wfBranch|].
      destruct (constant_observer_branch_type declared selected side alpha
        wfBranch sortedOld typedX) as [sortedNew convertedType].
      split; [|exact sortedNew].
      eapply type_Cumul; [|exact sortedNew|now apply cumul_Sym].
      unfold constant_observer_branch; cbn.
      pose proof (All2_length alpha) as lengths.
      rw cstr_branch_context_length in lengths.
      assert (len : #|(case_branch_type ci.(ci_ind) md id q
          (constant_observer_branch br (values i)) (case_motive predctx q) i cd).1|
        = #|br.(bcontext)|).
      { rw case_branch_type_fst (case_branch_context_eq alpha).
        unfold inst_case_branch_context. now rw inst_case_context_length. }
      rw -len. exact (weakening Σ Γ _ _ _ wfΣ wfBranch (typedValues i)). }
  pose proof (case_predicate_ctx_inst (ci := ci') (p := q)
    (typing_wf_local scrutinee) declared
    newSide scrutinee) as walk.
  assert (wfPredicate : wf_local Σ (Γ ,,, predctx)) by (destruct side; assumption).
  destruct (annotated_constant_application wfPredicate walk typedX)
    as [sortedResult resultConversion].
  eapply type_Cumul; [|exact typedX|exact resultConversion].
  exact (type_Case Σ Γ ci' q c (constant_observer_branches brs values)
    p.(pindices) sx md id declared newMotive scrutinee newSide newBranches sortedResult).
Qed.

Lemma constructor_case_branch_data {Γ ci p k u args brs T} :
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  ∑ br, nth_error brs k = Some br ×
    (#|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat).
Proof.
  intro typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed)
    as (ps & md & id & declared & motive & scrutinee & side & branches).
  destruct (inversion_tConstruct_decl scrutinee)
    as (md0 & id0 & cd & declaredCtor & consistent).
  assert (md0 = md /\ id0 = id) as [-> ->].
  { pose proof (proj1 declaredCtor) as dg. pose proof declared as dg'.
    unshelve eapply declared_inductive_to_gen in dg; tea.
    unshelve eapply declared_inductive_to_gen in dg'; tea.
    destruct (declared_inductive_inj dg dg') as [sameMd sameId]. now split. }
  destruct branches as [wellformed paired].
  destruct (All2i_nth_error_l _ _ _ k cd 0 paired (proj2 declaredCtor))
    as (br & selected & alpha & wfBranch & body & sorted).
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declaredCtor scrutinee) as walk.
  pose proof (ctx_inst_length walk) as arity.
  rw context_assumptions_rev /cstr_telescope context_assumptions_app
    !context_assumptions_subst_instance in arity.
  pose proof (eq_context_upto_names_context_assumptions _ _ alpha) as assumptions.
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx in assumptions.
  rw context_assumptions_subst_context context_assumptions_lift_context in assumptions.
  rw (onNpars (on_declared_inductive declared).1) in arity.
  destruct side as [parameters _ _ _ _ _ _ _ _ _ _ _].
  exists br. split; [exact selected|]. lia.
Qed.

(** The selected branch can return a field even when earlier declarations
    are lets. Typing supplies the argument counts on both sides. *)
Theorem constructor_case_fields_convert (injective : Property1 Σ)
    {Γ ci p k u u' args args' brs br oldT md id U m n field field'} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k u' args') U ->
  nth_error brs k = Some br ->
  nth_error (to_extended_list br.(bcontext)) m = Some (tRel n) ->
  br.(bbody) = tRel n ->
  nth_error (List.skipn ci.(ci_npar) args) m = Some field ->
  nth_error (List.skipn ci.(ci_npar) args') m = Some field' ->
  cumulSpec0 typing Σ Γ Conv field field' oldT.
Proof.
  intros declared relevant typed converted selected variable body fieldAt fieldAt'.
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (tCase ci p (tConstruct ci.(ci_ind) k u' args') brs) oldT).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ typed).
    intros A atA. exact (PCUICNormalSound.conversion_retype wfΣ converted atA). }
  destruct (constructor_case_branch_data typed) as (br0 & selected0 & arity).
  destruct (constructor_case_branch_data (cumul_typing wfΣ _ _ _ _ _ matches).2)
    as (br1 & selected1 & arity').
  assert (br0 = br) by congruence. subst br0.
  assert (br1 = br) by congruence. subst br1.
  pose proof (converted_constructor_case_results wfΣ injective declared relevant
    selected selected arity arity' typed converted) as results.
  rw (observer_branch_field_iota _ _ _ _ _ _ _ arity variable body fieldAt)
    (observer_branch_field_iota _ _ _ _ _ _ _ arity' variable body fieldAt') in results.
  exact results.
Qed.

Lemma constructor_observer_reduction (injective : Property1 Σ)
    {Γ ci p k u args brs oldT md id X sx} (values : nat -> term) :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let q := constant_observer_predicate predctx p X sx in
  let ci' := mk_case_info ci.(ci_ind) ci.(ci_npar) (relevance_of_sort sx) in
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  is_allowed_elimination id.(ind_kelim) sx ->
  typing Σ Γ X (tSort sx) -> (forall i, typing Σ Γ (values i) X) ->
  cumulSpec0 typing Σ Γ Conv
    (tCase ci' q (tConstruct ci.(ci_ind) k u args) (constant_observer_branches brs values))
    (values k) X.
Proof.
  intros predctx q ci' declared relevant typed allowed typedX typedValues.
  destruct (constructor_case_branch_data typed) as (br & selected & arity).
  pose proof (constant_case_observer_typing values declared typed allowed typedX typedValues)
    as observed.
  assert (selectedNew : nth_error (constant_observer_branches brs values) k =
      Some (constant_observer_branch br (values k))).
  { unfold constant_observer_branches. now rw nth_error_mapi selected. }
  pose proof (constructor_case_iota wfΣ injective (ci := ci') (p := q)
    declared relevant selectedNew arity observed) as reduced.
  now rw (constant_observer_branch_iota _ _ _ _ _ arity) in reduced.
Qed.

Theorem constructor_observer_values_convert (injective : Property1 Σ)
    {Γ ci p k k' u u' args args' brs oldT md id X sx U}
    (values : nat -> term) :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  is_allowed_elimination id.(ind_kelim) sx ->
  typing Σ Γ X (tSort sx) -> (forall i, typing Σ Γ (values i) X) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k' u' args') U ->
  cumulSpec0 typing Σ Γ Conv (values k) (values k') X.
Proof.
  intros declared relevant typed allowed typedX typedValues converted.
  assert (oldMatches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (tCase ci p (tConstruct ci.(ci_ind) k' u' args') brs) oldT).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ typed).
    intros A atA. exact (PCUICNormalSound.conversion_retype wfΣ converted atA). }
  destruct (constructor_case_branch_data typed) as (br & selected & arity).
  destruct (constructor_case_branch_data (cumul_typing wfΣ _ _ _ _ _ oldMatches).2)
    as (br' & selected' & arity').
  set (predctx := case_predicate_context ci.(ci_ind) md id p).
  set (q := constant_observer_predicate predctx p X sx).
  set (ci' := mk_case_info ci.(ci_ind) ci.(ci_npar) (relevance_of_sort sx)).
  pose proof (constant_case_observer_typing values declared typed allowed typedX typedValues)
    as observed.
  assert (selectedNew : nth_error (constant_observer_branches brs values) k =
      Some (constant_observer_branch br (values k))).
  { unfold constant_observer_branches. now rw nth_error_mapi selected. }
  assert (selectedNew' : nth_error (constant_observer_branches brs values) k' =
      Some (constant_observer_branch br' (values k'))).
  { unfold constant_observer_branches. now rw nth_error_mapi selected'. }
  pose proof (converted_constructor_case_results wfΣ injective
    (ci := ci') (p := q) declared relevant selectedNew selectedNew'
    arity arity' observed converted) as results.
  rw (constant_observer_branch_iota _ _ _ _ _ arity)
    (constant_observer_branch_iota _ _ _ _ _ arity') in results.
  exact results.
Qed.

Theorem constructor_tags_equal_from_case (injective : Property1 Σ)
    {Γ ci p k k' u u' args args' brs oldT md id U} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  is_allowed_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k' u' args') U ->
  k = k'.
Proof.
  intros declared relevant typed allowed converted.
  destruct (Nat.eq_dec k k') as [same|different]; [exact same|exfalso].
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ (wf_sort_super (wf_sort_type0 Σ))) as typedResult.
  pose proof (constructor_observer_values_convert injective
    (fun i => observer_tag_payload (Nat.eqb i k)) declared relevant typed allowed
    typedResult (fun i => observer_tag_payload_typed wfΓ (Nat.eqb i k)) converted) as results.
  assert (differentTag : Nat.eqb k' k = false) by (apply Nat.eqb_neq; lia).
  rw Nat.eqb_refl differentTag in results.
  cbn [observer_tag_payload] in results.
  destruct (cumul_typing wfΣ _ _ _ _ _ results) as [sorted sorted'].
  pose proof (injective Γ Conv _ _ observer_tag_sort observer_tag_sort observer_tag_sort
    (dn_whnf_sort Σ Γ Sort.type0)
    (dn_whnf_prod Σ Γ observer_tag_name observer_tag_sort observer_tag_sort (tSort Sort.type0) (tSort Sort.type0))
    sorted sorted' results) as agreement.
  dependent destruction agreement. now eapply deep_whne_not_sort.
Qed.

Theorem constructor_neutral_distinct_from_case (injective : Property1 Σ)
    {Γ ci p k u args brs oldT md id U neutral} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  is_allowed_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ci.(ci_ind) k u args) neutral U ->
  whne Σ Γ neutral -> False.
Proof.
  intros declared relevant typed allowed converted neutralHead.
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ
    (wf_sort_super (wf_sort_type0 Σ))) as typedResult.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typedValue.
  set (values := fun _ : nat => tSort Sort.type0).
  set (predctx := case_predicate_context ci.(ci_ind) md id p).
  set (q := constant_observer_predicate predctx p (tSort observer_tag_sort)
    (Sort.super observer_tag_sort)).
  set (ci' := mk_case_info ci.(ci_ind) ci.(ci_npar) Relevant).
  pose proof (constant_case_observer_typing values declared typed allowed
    typedResult (fun _ => typedValue)) as observed.
  pose proof (constructor_observer_reduction injective values declared relevant
    typed allowed typedResult (fun _ => typedValue)) as reduced.
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci' q (tConstruct ci.(ci_ind) k u args) (constant_observer_branches brs values))
    (tCase ci' q neutral (constant_observer_branches brs values)) (tSort observer_tag_sort)).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ observed).
    intros A atA. exact (PCUICNormalSound.conversion_retype wfΣ converted atA). }
  assert (results : cumulSpec0 typing Σ Γ Conv (tSort Sort.type0)
    (tCase ci' q neutral (constant_observer_branches brs values)) (tSort observer_tag_sort)).
  { eapply cumul_Trans;
      [exact (typing_closed_context typed)|now apply cumul_Sym|exact matches]. }
  assert (stuck : whne Σ Γ (tCase ci' q neutral (constant_observer_branches brs values))).
  { eapply dn_whne_case;
      [exact declared|exact relevant|exact (cumul_typing wfΣ _ _ _ _ _ converted).2
      |exact neutralHead]. }
  destruct (cumul_typing wfΣ _ _ _ _ _ results) as [sorted sorted'].
  pose proof (injective Γ Conv _ _ observer_tag_sort observer_tag_sort observer_tag_sort
    (dn_whnf_sort Σ Γ Sort.type0) (dn_whnf_ne Σ Γ _ stuck) sorted sorted' results) as agreement.
  dependent destruction agreement. now eapply deep_whne_not_sort.
Qed.

End ObserverTyping.
