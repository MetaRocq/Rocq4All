(* Distributed under the terms of the MIT license. *)
(** Correctness of the dependent eliminators generated for syntactic positivity.

    The proof proceeds from generation success to structural well-formedness,
    type correctness, body correctness, and constructor computation. The final
    section assembles these results into [EliminatorSpecification].

    Generic annotated-term operations are proved in [PCUICAnnotatedTerm].
    Properties of parameter identities and the uniform-prefix computation live
    in [PCUICSyntacticPositivityUniformParametersLemmas].

    Uniform parameter conversion follows from the lift check in syntactic
    positivity. Guard acceptance is supplied through [GuardAcceptsEliminators]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICOnFreeVars PCUICSigmaCalculus PCUICAnnotationSkeleton PCUICUnivSubstitutionTyp
  PCUICSubstitution PCUICInstTyp PCUICWeakeningEnvTyp PCUICConversionBoundary PCUICWeakeningTyp
  PCUICAnnotatedTypingBoundary PCUICRenameTyp PCUICRenameDef PCUICRenameConv
  PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICTelescopeWf PCUICSubstCongr
  PCUICContextConversionTyp PCUICClosed PCUICClosedTyp PCUICInstDef PCUICInstConv PCUICSubslet
  PCUICFixTyping PCUICAnnotatedTypingUnique PCUICConversionChain PCUICCumulativitySpec
  PCUICProofSubstitution PCUICGlobalEnv PCUICUnivSubstitutionConv PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICAnnotatedSpine PCUICContextSubst PCUICCtxInst
  PCUICCaseInstantiation PCUICLiftSubst PCUICAnnotatedBeta PCUICEquality PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require PCUICOnFreeVarsConv.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivity PCUICSyntacticPositivityCorrect.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICEliminatorsSpecification.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityEliminators.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICNormalSound
  PCUICAlphaCase PCUICWeakeningConv PCUICConstructorObserver.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction PCUICErasureNormalDeterminism PCUICChainCollapse
  PCUICNormalCertificateRename PCUICErasedMovable.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Export PCUICAnnotatedTerm.
Import PCUICEnvironment.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.

From MetaRocq.PCUIC.SyntacticPositivity Require Export
  PCUICSyntacticPositivityUniformParametersLemmas.

Module P := PCUICSyntacticPositivityEliminators.

(** * 1. Shared generation properties *)

(** The recursive conclusion records only its component and argument count.
    Substitution can alter its arguments, but cannot alter these two data. *)
Fixpoint recursive_signature (t : term) : option (inductive * nat) :=
  match t with
  | tProd _ _ _ _ body | tLetIn _ _ _ _ body _ => recursive_signature body
  | tUp _ _ body => recursive_signature body
  | tInd ind _ args => Some (ind, #|args|)
  | _ => None
  end.

(** Typing determines the argument count of a recursive telescope head,
    independently of positivity and of the generated eliminator. *)
Lemma typed_recursive_signature {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t T ind count :
  typing Σ Γ t T ->
  recursive_signature t = Some (ind, count) ->
  ∑ mib component, declared_inductive Σ ind mib component ×
    (count = (context_assumptions mib.(ind_params) +
      context_assumptions component.(ind_indices))%nat).
Proof.
  induction t using term_forall_list_ind in Γ, T |- *;
    cbn [recursive_signature]; intros typed signature; try discriminate.
  - eapply IHt2; [exact (inversion_tProd typed).2|exact signature].
  - destruct (inversion_tLetIn typed) as [s [_ [_ body]]].
    eapply IHt3; [exact body|exact signature].
  - injection signature as <- <-. exact (typing_inductive_argument_count typed).
  - eapply IHt; [exact (inversion_tUp typed).1|exact signature].
Qed.

(** Lifting preserves the recursive component and its argument count. *)
Lemma recursive_signature_lift t n k :
  recursive_signature (lift n k t) = recursive_signature t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; try reflexivity.
  - apply IHt2.
  - apply IHt3.
  - now rw length_map.
  - apply IHt.
Qed.

(** Universe instantiation preserves the recursive signature. *)
Lemma recursive_signature_instance t u :
  recursive_signature (subst_instance u t) = recursive_signature t.
Proof.
  induction t using term_forall_list_ind; cbn; try reflexivity.
  - exact IHt2.
  - exact IHt3.
  - now rw length_map.
  - apply IHt.
Qed.

(** Require every recursive head found by [recursive_signature] to select a
    component of the block and supply its declared number of arguments. *)
Definition recursive_arity_valid kn (mib : mutual_inductive_body) t :=
  forall ind count, recursive_signature t = Some (ind, count) ->
    ind.(inductive_mind) = kn ->
    exists body, nth_error mib.(ind_bodies) ind.(inductive_ind) = Some body /\
      count = ind_realargs body.


Section InductiveRealArguments.
Context {pc : PositivityCriterion}.

(** Recover the component arity from inductive formation. *)
Lemma local_inductive_realargs {cf : checker_flags} {gc : GuardChecker}
    Σ kn mib (wellformed : on_inductive (lift_typing typing) Σ kn mib)
    i body (selected : nth_error mib.(ind_bodies) i = Some body) :
  ind_realargs body = mib.(ind_npars) + context_assumptions body.(ind_indices).
Proof.
  pose proof (component := nth_error_alli selected
    (onInductives wellformed)).
  cbn in component. unfold ind_realargs. rw (ind_arity_eq component).
  rw !destArity_it_mkProd_or_LetIn. cbn [destArity].
  rw smash_context_length !context_assumptions_app.
  rw (onNpars wellformed). cbn. lia.
Qed.

End InductiveRealArguments.

(** Expose one traversal step through the shared IH insertion interface. *)
Lemma make_args_and_rec_calls_cons kn mib s nup offset base arg args ctx positions :
  P.make_args_and_rec_calls kn mib s nup offset base (arg :: args) ctx positions =
  let arg := map_decl (P.relocate_fields positions #|ctx|) arg in
  let positions := 0 :: map S positions in
  let next := match arg.(decl_body) with
    | Some _ => Some None
    | None => P.make_rec_call_hyp kn mib s nup (arg :: ctx ++ base)
        (offset + S #|ctx|) 0 (lift0 1 arg.(decl_type)) arg.(decl_sort)
    end in
  match next with
  | None => None
  | Some None => P.make_args_and_rec_calls kn mib s nup offset base args
      (arg :: ctx) positions
  | Some (Some hyp) => P.make_args_and_rec_calls kn mib s nup offset base args
      (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 :: arg :: ctx)
      (map S positions)
  end.
Proof.
  unfold P.make_args_and_rec_calls at 1.
  cbn [map P.interleave_induction_hypotheses].
  rw Nat.sub_0_r.
  destruct (decl_body arg); cbn [map_decl decl_body option_map]; [reflexivity|].
  destruct (P.make_rec_call_hyp _ _ _ _ _ _ _ _ _) as [[hyp|]|]; reflexivity.
Qed.

(** * Contexts and properties of successful generation *)

(** Indexed view of a context lift, with the outer cutoff written first. *)
Lemma lift_context_indexed n k ctx :
  PCUICEnvironment.lift_context n k ctx =
  mapi (fun i d => map_decl (lift n (k + #|ctx| - S i)) d) ctx.
Proof.
  rw lift_context_alt.
  apply map_ext_size. intros i d bound.
  unfold lift_decl. f_equal. f_equal. lia.
Qed.

(** An assumption context has one assumption per declaration. *)
Lemma assumption_context_length ctx :
  is_assumption_context ctx = true -> context_assumptions ctx = #|ctx|.
Proof.
  intro assumptions. apply context_assumptions_context.
  now apply assumption_context_of_boolean.
Qed.

(** Reversing a telescope does not introduce lets. *)
Lemma assumption_context_rev ctx :
  is_assumption_context (List.rev ctx) = is_assumption_context ctx.
Proof.
  induction ctx as [|[na [value|] A sd] ctx ih]; cbn; auto;
    rw assumption_context_app ih; cbn; now destruct (is_assumption_context ctx).
Qed.

(** Universe instantiation changes terms and sorts, not declaration kinds. *)
Lemma assumption_context_instance u ctx :
  is_assumption_context (subst_instance u ctx) = is_assumption_context ctx.
Proof.
  induction ctx as [|[na [value|] A sd] ctx ih]; cbn; auto.
Qed.

(** Smashing a telescope without lets leaves its declarations unchanged. *)
Lemma smash_assumption_context ctx acc :
  is_assumption_context ctx = true -> smash_context acc ctx = acc ++ ctx.
Proof.
  intro assumptions. apply observer_smash_assumptions.
  now apply assumption_context_of_boolean.
Qed.

(** Parameter restrictions are unchanged by universe instantiation, including
    when the context is read in declaration order. *)
Lemma parameters_without_lets_instance n u ctx :
  parameters_without_lets n (List.rev (subst_instance u ctx)) =
  parameters_without_lets n (List.rev ctx).
Proof.
  assert (preserved : forall n ctx,
    parameters_without_lets n (subst_instance u ctx) = parameters_without_lets n ctx).
  { intros k ds. induction ds as [|[na [value|] A sd] ds ih] in k |- *;
      destruct k; cbn; auto. }
  unfold subst_instance, subst_instance_context, map_context_su.
  rw -map_rev. apply preserved.
Qed.

(** Splitting off uniform assumptions leaves exactly the remaining assumption
    count. The parameter restriction ensures this suffix has no lets. *)
Lemma split_parameter_prefix_shape n ctx prefix suffix :
  parameters_without_lets n ctx = true ->
  split_parameter_prefix n ctx = (prefix, suffix) ->
  is_assumption_context suffix = true /\
  #|suffix| = context_assumptions ctx - n.
Proof.
  induction ctx as [|[na [value|] A sd] ctx ih] in n, prefix, suffix |- *.
  - destruct n; cbn; intros _ h; injection h as <- <-; cbn; auto.
  - destruct n as [|n]; cbn; [discriminate|].
    destruct (split_parameter_prefix (S n) ctx) as [pre suf] eqn:split.
    intros allowed h. injection h as <- <-. now apply (ih (S n) pre suf).
  - destruct n as [|n]; cbn.
    + intros allowed h. injection h as <- <-. cbn.
      assert (assumptions : is_assumption_context ctx = true).
      { clear ih. induction ctx as [|[na' [value'|] A' sd'] ctx ih]; cbn in *;
          try discriminate; auto. }
      split; [exact assumptions|]. rw (assumption_context_length _ assumptions). lia.
    + destruct (split_parameter_prefix n ctx) as [pre suf] eqn:split.
      intros allowed h. injection h as <- <-. now apply (ih n pre suf).
Qed.

(** The non-uniform parameter telescope has precisely the length used in the
    generated fixpoint's recursive-argument annotation. *)
Lemma get_params_sep_shape n mib u uniform nonuniform :
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  parameters_without_lets n (List.rev mib.(ind_params)) = true ->
  get_params_sep n mib u = (uniform, nonuniform) ->
  is_assumption_context nonuniform = true /\
  #|nonuniform| = mib.(ind_npars) - n.
Proof.
  intros count allowed. unfold get_params_sep.
  destruct (split_parameter_prefix n (List.rev (subst_instance u mib.(ind_params))))
    as [pre suf] eqn:split.
  intros h. injection h as <- <-.
  assert (restriction : parameters_without_lets n
      (List.rev (subst_instance u mib.(ind_params))) = true).
  { now rw parameters_without_lets_instance. }
  destruct (split_parameter_prefix_shape _ _ _ _ restriction split) as [assumptions size].
  split; [now rw assumption_context_rev|].
  rw List.length_rev size context_assumptions_rev context_assumptions_subst_instance count.
  reflexivity.
Qed.

(** Every component inherits the block's restriction on index lets. *)
Lemma indices_without_lets_component mib component {i} :
  indices_without_lets mib = true -> nth_error mib.(ind_bodies) i = Some component ->
  is_assumption_context component.(ind_indices) = true.
Proof.
  unfold indices_without_lets. intros allowed selected.
  pose proof (All_nth_error _ _ _ _ _ (forallb_All _ _ allowed) selected) as nolets.
  cbn beta in nolets.
  induction (ind_indices component) as [|[na [value|] A sd] ctx ih]; cbn in *;
    try discriminate; auto.
Qed.

(** Motives always receive the scrutinee, so their applications cannot hide
    additional products or lets at the end of a generated return type. *)
Lemma make_pred_isApp ctx position params indices value out :
  P.make_pred ctx position params indices value = Some out ->
  isApp out.(annotated_value) = true.
Proof.
  unfold P.make_pred, apply_rel.
  destruct (nth_error ctx position) as [d|]; [|discriminate].
  destruct (decompose_prod_decls _ _) as [[decls result] result_sort].
  intros success. eapply apply_telescope_isApp; [exact success|].
  right. intro empty. apply app_eq_nil in empty as [_ empty].
  apply app_eq_nil in empty as [_ empty]. discriminate.
Qed.

(** Product decomposition recovers exactly the telescope closed over an
    application, without inspecting or reducing that application. *)
Lemma decompose_closed_application ctx acc s t :
  isApp t = true ->
  decompose_prod_assum acc (it_mkProd_or_LetIn ctx s t) = (ctx ++ acc, t).
Proof.
  revert acc s t. induction ctx using rev_ind; intros acc s t.
  - destruct t; cbn; intros h; try discriminate; reflexivity.
  - intros app. rw it_mkProd_or_LetIn_app /=.
    destruct x as [na [value|] A sd]; cbn; rw IHctx // -app_assoc; reflexivity.
Qed.

(** Decompose the generated shared product telescope. *)
Lemma decompose_shared_products outer acc ty s :
  decompose_prod_assum_up acc (it_mkProd_or_LetIn outer s ty) =
  decompose_prod_assum_up (outer ++ acc) ty.
Proof.
  revert acc ty s. induction outer using rev_ind; intros acc ty s;
    [reflexivity|].
  rw it_mkProd_or_LetIn_app. destruct x as [na [value|] A sA]; cbn;
    rw IHouter -app_assoc; reflexivity.
Qed.

(** Expose the application under a lifted closed telescope. *)
Lemma decompose_closed_application_up ctx acc s t :
  isApp t = true ->
  decompose_prod_assum_up acc (it_mkProd_or_LetIn ctx s t) = (ctx ++ acc, t).
Proof.
  intro application. rw decompose_shared_products.
  destruct t; try discriminate; reflexivity.
Qed.

(** The return context consists of non-uniform parameters, indices and a
    final scrutinee assumption; in particular it is nonempty and has no lets. *)
Lemma make_return_context_shape kn u i component uniform nonuniform extra :
  is_assumption_context nonuniform = true ->
  is_assumption_context component.(ind_indices) = true ->
  is_assumption_context
    (P.make_return_context kn u i component uniform nonuniform extra) = true /\
  #|P.make_return_context kn u i component uniform nonuniform extra| =
    S (#|nonuniform| + #|component.(ind_indices)|).
Proof.
  intros nonuniform_assumptions indices_assumptions.
  unfold P.make_return_context, P.get_indices. cbn.
  split.
  - rw assumption_context_app !(is_assumption_context_lift_context _ _ _)
      assumption_context_instance nonuniform_assumptions indices_assumptions. reflexivity.
  - rw length_app !(lift_context_length _ _ _) subst_instance_length. lia.
Qed.

(** The structural argument of a generated return type is the scrutinee of
    the selected component. Its block name is independent of the body. *)
Lemma make_return_type_check_one_fix kn u i component s uniform nonuniform
    ninds nctors outer ty name value recursive :
  is_assumption_context nonuniform = true ->
  is_assumption_context component.(ind_indices) = true ->
  recursive = #|nonuniform| + #|component.(ind_indices)| ->
  P.make_return_type kn u i component s uniform nonuniform ninds nctors outer = Some ty ->
  check_one_fix {| dname := name; dtype := ty.1; dsort := ty.2;
    dbody := value; rarg := recursive |} = Some kn.
Proof.
  intros nonuniform_assumptions indices_assumptions ->.
  unfold P.make_return_type.
  destruct (P.make_pred _ _ _ _ _) as [out|] eqn:applied; [|discriminate].
  intros generated. injection generated as <-.
  cbn [close_prods fst snd check_one_fix].
  rw (decompose_closed_application_up _ _ _ _ (make_pred_isApp _ _ _ _ _ _ applied)).
  rw app_nil_r.
  destruct (make_return_context_shape kn u i component uniform nonuniform
    (ninds + nctors) nonuniform_assumptions indices_assumptions) as [assumptions size].
  rw (smash_assumption_context _ [] assumptions). cbn [app].
  assert (bound : #|nonuniform| + #|component.(ind_indices)| <
    #|P.make_return_context kn u i component uniform nonuniform (ninds + nctors)|).
  { rw size. lia. }
  rw (nth_error_rev_inv _ _ bound) size Nat.sub_diag.
  reflexivity.
Qed.

(** * Telescope arities and source metadata *)

(** Consequences of the local inductive hypothesis used to rule out
    inconsistent parameter and constructor-index metadata. *)
Section WellformedInductive.
Context {cf : checker_flags} {gc : GuardChecker}
  {Σ : global_env_ext} {kn : kername} {mib : mutual_inductive_body}
  (wellformed : on_inductive (lift_typing typing) Σ kn mib)
    (source_index_lets : indices_without_lets mib = true).

(** Recover the declared parameter count from inductive formation. *)
Lemma local_parameter_count : context_assumptions mib.(ind_params) = mib.(ind_npars).
Proof.
  exact (onNpars wellformed).
Qed.

(** A constructor supplies one argument per index assumption. *)
Lemma local_constructor_index_count i body j ctor
    (selected : nth_error mib.(ind_bodies) i = Some body)
    (constructor : nth_error body.(ind_ctors) j = Some ctor) :
  #|ctor.(cstr_indices)| = #|body.(ind_indices)|.
Proof.
  pose proof (formed := wellformed).
  pose proof (component := nth_error_alli selected (onInductives formed)).
  cbn in component.
  destruct (All2_nth_error_Some j ctor (onConstructors component) constructor)
    as [sorts [_ formed_ctor]].
  pose proof (size := PCUICTyping.ctx_inst_length (on_cindices formed_ctor)).
  rw context_assumptions_rev context_assumptions_lift_context in size.
  rw size.
  pose proof (nolets := source_index_lets).
  pose proof (All_nth_error _ _ _ _ _ (forallb_All _ _ nolets) selected) as fields.
  clear nolets. rename fields into nolets. cbn beta in nolets.
  clear -nolets.
  induction (ind_indices body) as [|[na [value|] A sd] ctx ih]; cbn in *;
    try discriminate; [reflexivity|].
  f_equal. now apply ih.
Qed.
End WellformedInductive.

(** Positivity of the canonical constructor telescope supplies positivity of
    each assumption field. Definitions introduce no recursive argument. *)
Lemma positive_constructor_products kn ninds component ctx s t :
  positive_constructor kn ninds component (close_prods ctx s t).1 = true ->
  positive_constructor kn ninds component t = true /\
  forallb (fun d => match d.(decl_body) with
    | None => positive_argument kn ninds d.(decl_type)
    | Some _ => true
    end) ctx = true.
Proof.
  induction ctx as [|[na [value|] A sd] ctx ih] in s, t |- *; cbn [forallb].
  - intro positive. split; [exact positive|reflexivity].
  - intro positive. change (positive_constructor kn ninds component
      (close_prods ctx s (tLetIn na sd value A t (tSort s))).1 = true) in positive. destruct (ih _ _
        positive) as [head fields].
    cbn [positive_constructor] in head.
    apply andb_true_iff in head as [_ tail]. auto.
  - intro positive. change (positive_constructor kn ninds component
      (close_prods ctx (Sort.sort_of_product sd s) (tProd na sd s A t)).1 = true) in positive. destruct
        (ih _ _ positive) as [head fields].
    cbn [positive_constructor] in head.
    apply andb_true_iff in head as [domain tail].
    split; [exact tail|]. now rw domain fields.
Qed.

(** Recover positivity of the stored constructor fields from formation. *)
Lemma local_constructor_fields_positive {cf : checker_flags} {gc : GuardChecker}
    Σ kn mib (wellformed : on_inductive (lift_typing typing) Σ kn mib)
    i body j ctor
    (selected : nth_error mib.(ind_bodies) i = Some body)
    (constructor : nth_error body.(ind_ctors) j = Some ctor) :
  forallb (fun d => match d.(decl_body) with
    | None => positive_argument kn #|mib.(ind_bodies)| d.(decl_type)
    | Some _ => true
    end) ctor.(cstr_args) = true.
Proof.
  pose proof (component := nth_error_alli selected (onInductives wellformed)).
  cbn in component.
  destruct (All2_nth_error_Some j ctor (onConstructors component) constructor)
    as [sorts [_ formed_ctor]].
  pose proof (positive := syntactic_constructor_positivity_of_formation _ _ _ _ _ _ _ _ wellformed
    selected constructor).
  change (positive_constructor kn #|mib.(ind_bodies)| i ctor.(cstr_type) = true) in positive.
  rw (cstr_eq formed_ctor) in positive.
  destruct (positive_constructor_products _ _ _ _ _ _ positive) as [tail _].
  exact (proj2 (positive_constructor_products _ _ _ _ _ _ tail)).
Qed.


(** Lifting preserves the number of assumptions in a context. *)
Lemma lift_context_assumptions n k ctx :
  context_assumptions (PCUICEnvironment.lift_context n k ctx) = context_assumptions ctx.
Proof.
  apply context_assumptions_lift_context.
Qed.

(** Count the arguments of a generated motive type. *)
Lemma make_type_pred_arity kn u component ind s uparams nuparams extra :
  product_arity (P.make_type_pred kn u component ind s uparams nuparams extra).1 =
  S (context_assumptions (P.get_indices u ind) + context_assumptions nuparams).
Proof.
  unfold P.make_type_pred. rw product_arity_close_prods.
  cbn [context_assumptions product_arity].
  rw context_assumptions_app !lift_context_assumptions. cbn. lia.
Qed.

(** There is one generated motive binder per mutual component. *)
Lemma make_pred_context_length kn u mib s uparams nuparams :
  #|P.make_pred_context kn u mib s uparams nuparams| = #|mib.(ind_bodies)|.
Proof. unfold P.make_pred_context. now rw List.length_rev mapi_length. Qed.

(** Locate a component motive in the reversed motive context. *)
Lemma make_pred_context_nth kn u mib s uparams nuparams i body
    (selected : nth_error mib.(ind_bodies) i = Some body) :
  nth_error (P.make_pred_context kn u mib s uparams nuparams) (#|mib.(ind_bodies)| - S i) =
  Some (vass (mkBindAnn (nNamed "P") Relevant)
    (P.make_type_pred kn u i body s uparams nuparams i).2
    (P.make_type_pred kn u i body s uparams nuparams i).1).
Proof.
  pose proof (bound := nth_error_Some_length selected).
  assert (reverse_bound : #|mib.(ind_bodies)| - S i <
    #|P.make_pred_context kn u mib s uparams nuparams|).
  { rw make_pred_context_length. lia. }
  rw (nth_error_rev _ _ reverse_bound).
  unfold P.make_pred_context.
  rw rev_involutive List.length_rev mapi_length.
  replace (#|mib.(ind_bodies)| - S (#|mib.(ind_bodies)| - S i)) with i by lia.
  now rw nth_error_mapi selected.
Qed.

(** The generated motive accepts the expected number of arguments. *)
Lemma apply_motive_success kn u mib s uparams nuparams prefix i body args
    (selected : nth_error mib.(ind_bodies) i = Some body)
    (arity : #|args| = S (context_assumptions (P.get_indices u body) + context_assumptions nuparams)) :
  exists out, apply_rel
    (prefix ++ P.make_pred_context kn u mib s uparams nuparams ++ uparams)
    (#|prefix| + (#|mib.(ind_bodies)| - S i)) args = Some out.
Proof.
  eapply apply_rel_success.
  - rw (nth_error_app_ge prefix _ (#|prefix| + (#|mib.(ind_bodies)| - S i)) ltac:(lia)).
    replace (#|prefix| + (#|mib.(ind_bodies)| - S i) - #|prefix|)
      with (#|mib.(ind_bodies)| - S i) by lia.
    apply nth_error_app_left. exact (make_pred_context_nth _ _ _ _ _ _ _ _ selected).
  - cbn [decl_type]. now rw make_type_pred_arity.
Qed.

(** Count the non-uniform parameters, indices and scrutinee binders. *)
Lemma make_return_context_length kn u component body uparams nuparams extra :
  #|P.make_return_context kn u component body uparams nuparams extra| =
  S (#|P.get_indices u body| + #|nuparams|).
Proof.
  unfold P.make_return_context. cbn [length].
  now rw length_app !lift_context_length.
Qed.

(** Construct the return type from a successfully applied motive. *)
Lemma make_return_type_success kn u mib s uparams nuparams ctors i body
    (selected : nth_error mib.(ind_bodies) i = Some body) :
  exists out, P.make_return_type kn u i body s uparams nuparams
    #|mib.(ind_bodies)| #|ctors|
    (ctors ++ P.make_pred_context kn u mib s uparams nuparams ++ uparams) = Some out.
Proof.
  unfold P.make_return_type, P.make_pred.
  set (ctx := P.make_return_context kn u i body uparams nuparams
    (#|mib.(ind_bodies)| + #|ctors|)).
  assert (size : #|ctx| = S (#|P.get_indices u body| + #|nuparams|))
    by apply make_return_context_length.
  assert (arity : #|context_arguments nuparams (S #|P.get_indices u body|) ++
      context_arguments (P.get_indices u body) 1 ++ [tRel 0]| =
      S (context_assumptions (P.get_indices u body) + context_assumptions nuparams)).
  { rw !length_app !context_arguments_length. cbn. lia. }
  destruct (apply_motive_success kn u mib s uparams nuparams (ctx ++ ctors)
    i body _ selected arity) as [result applied].
  rw length_app size in applied.
  rw -app_assoc in applied.
  replace (#|nuparams| + #|P.get_indices u body| + 1 + #|ctors| + (#|mib.(ind_bodies)| - S i))
    with (S (#|P.get_indices u body| + #|nuparams|) + #|ctors| + (#|mib.(ind_bodies)| - S i)) by lia.
  rw applied. eexists. reflexivity.
Qed.

(** In the constructor-checking environment, a reference to the source
    block can select its arity view or its completed declaration. Both have
    the same parameter and index telescopes. *)
Lemma arities_env_source_body {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib ind md component :
  wf Σ -> declared_minductive Σ kn mib ->
  declared_inductive (arities_env (Σ.1, mib.(ind_universes)) kn mib) ind md component ->
  ind.(inductive_mind) = kn ->
  exists source, nth_error mib.(ind_bodies) ind.(inductive_ind) = Some source /\
    (md.(ind_params) = mib.(ind_params)) /\
    (component.(ind_indices) = source.(ind_indices)).
Proof.
  intros wfΣ declared [found selected] same.
  rw same in found. cbn in found.
  destruct found as [head|previous].
  - injection head as <-. cbn in selected.
    rw nth_error_map in selected.
    destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [source|] eqn:source_at;
      cbn in selected; [|discriminate].
    injection selected as <-. exists source. repeat split; assumption.
  - pose proof (left := declared_minductive_to_gen (wfΣ := wfΣ) declared).
    pose proof (right := declared_minductive_to_gen (wfΣ := wfΣ) previous).
    unfold declared_minductive_gen in left, right.
    rw left in right. injection right as <-.
    exists component. repeat split; assumption.
Qed.

(** Field typing supplies recursive argument counts; positivity supplies
    only the permitted shapes of recursive occurrences. *)
Lemma local_constructor_recursive_arities {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib
    (wfΣ : wf Σ) (declared : declared_minductive Σ kn mib)
    (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    i body j ctor
    (selected : nth_error mib.(ind_bodies) i = Some body)
    (constructor : nth_error body.(ind_ctors) j = Some ctor) :
  Forall (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) ctor.(cstr_args).
Proof.
  pose proof (component := nth_error_alli selected (onInductives formed)).
  cbn in component.
  destruct (All2_nth_error_Some j ctor (onConstructors component) constructor)
    as [sorts [_ formed_ctor]].
  assert (typed_arity : forall Γ t T,
    typing (arities_env (Σ.1, mib.(ind_universes)) kn mib) Γ t T ->
    recursive_arity_valid kn mib t).
  { intros Γ t T typed ind count signature same.
    destruct (typed_recursive_signature _ _ _ _ _ _ typed signature)
      as [md [target [found count_eq]]].
    destruct (arities_env_source_body _ _ _ _ _ _ wfΣ declared found same)
      as [source [source_at [params indices]]].
    exists source. split; [exact source_at|].
    rw params indices in count_eq.
    rw (local_inductive_realargs _ _ _ formed _ _ source_at).
    rw -(local_parameter_count formed). exact count_eq. }
  generalize (on_cargs formed_ctor).
  generalize sorts. generalize ctor.(cstr_args) as args.
  intros args. induction args as [|[na [value|] A sd] args ih]; intros us checked;
    destruct us as [|su us]; cbn in checked; try contradiction; constructor.
  all: try solve [intros impossible; discriminate].
  all: try solve [apply (ih _ checked.1)].
  destruct checked as [tail [[_ [s [typed _]]] sort_eq]].
  intros _. exact (typed_arity _ _ _ typed).
Qed.

(** * Constructor premises and their arities *)

(** Count the direct recursive fields for which construction inserts an
    induction hypothesis. A local definition is not a constructor argument. *)
Definition recursive_field kn (d : context_decl) : nat :=
  match d.(decl_body), recursive_signature d.(decl_type) with
  | None, Some (ind, _) => if eqb kn ind.(inductive_mind) then 1 else 0
  | _, _ => 0
  end.

(** Count constructor fields that require induction hypotheses. *)
Definition recursive_fields kn (ctx : context) : nat :=
  fold_right (fun d n => recursive_field kn d + n) 0 ctx.

(** Count a constructor method's parameters, field arguments, and induction hypotheses. *)
Definition premise_arity kn nparams (ctor : constructor_body) :=
  nparams + context_assumptions ctor.(cstr_args) + recursive_fields kn ctor.(cstr_args).

(** Both motive binders and recursive-function binders quantify the
    non-uniform parameters, the component's indices, and its scrutinee. *)
Definition component_arities (mib : mutual_inductive_body) nparams (ctx : context) offset :=
  forall i component, nth_error mib.(ind_bodies) i = Some component ->
  exists d, nth_error ctx (offset + (#|mib.(ind_bodies)| - S i)) = Some d /\
    product_arity d.(decl_type) = nparams + context_assumptions component.(ind_indices) + 1.

(** Record the number of product binders in each declaration type. *)
Definition context_arities (ctx : context) := map (fun d => product_arity d.(decl_type)) ctx.

(** These metadata properties are sufficient for syntactic generation.
    They contain no typing, universe-instance or environment hypotheses. *)
Definition block_arities kn (mib : mutual_inductive_body) :=
  (forall i component, nth_error mib.(ind_bodies) i = Some component ->
    ind_realargs component = mib.(ind_npars) + context_assumptions component.(ind_indices)) /\
  (forall i component j ctor,
    nth_error mib.(ind_bodies) i = Some component ->
    nth_error component.(ind_ctors) j = Some ctor ->
    #|ctor.(cstr_indices)| = context_assumptions component.(ind_indices) /\
    Forall (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type))
      ctor.(cstr_args)).

(** A successful optional computation supplies a constructive witness, even
    when its non-failure was established as an ordinary existential. *)
Lemma option_success {A} (result : option A) :
  (exists value, result = Some value) -> ∑ value, result = Some value.
Proof.
  destruct result as [value|]; intro success.
  - exists value. reflexivity.
  - exfalso. destruct success as [value impossible]. discriminate.
Qed.

(** Replacing variables by variables preserves the syntactic recursive head. *)
Lemma recursive_signature_subst_rels t positions k :
  recursive_signature (subst (map tRel positions) k t) = recursive_signature t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn [subst recursive_signature];
    try reflexivity.
  - destruct (Nat.leb k n); cbn; [|reflexivity]. rw nth_error_map.
    destruct (nth_error positions (n - k)); reflexivity.
  - apply IHt2.
  - apply IHt3.
  - now rw length_map.
  - apply IHt.
Qed.

(** Relocating fields preserves their recursive component and argument count. *)
Lemma recursive_signature_relocate positions depth t :
  recursive_signature (P.relocate_fields positions depth t) = recursive_signature t.
Proof.
  unfold P.relocate_fields. rw recursive_signature_subst_rels recursive_signature_lift.
  reflexivity.
Qed.

(** Decomposing products and lets does not change the recursive conclusion. *)
Lemma recursive_signature_decompose t s :
  let '(ctx, head, _) := decompose_prod_decls t s in
  recursive_signature head = recursive_signature t.
Proof.
  induction t using term_forall_list_ind in s |- *; cbn; try reflexivity.
  - specialize (IHt2 sB). destruct (decompose_prod_decls t2 sB) as [[ctx head] r]. exact IHt2.
  - specialize (IHt3 s). destruct (decompose_prod_decls t3 s) as [[ctx head] r]. exact IHt3.
  - apply IHt.
Qed.

(** Arity validity only depends on the syntactic recursive signature. *)
Lemma recursive_arity_valid_same kn mib t t' :
  recursive_signature t' = recursive_signature t ->
  recursive_arity_valid kn mib t -> recursive_arity_valid kn mib t'.
Proof. intros same valid ind count found own. apply valid; [now rw -same|exact own]. Qed.

(** Lifted and instantiated fields retain the metadata used for recursion. *)
Lemma recursive_arity_valid_lift kn mib t n k :
  recursive_arity_valid kn mib t -> recursive_arity_valid kn mib (lift n k t).
Proof. apply recursive_arity_valid_same. apply recursive_signature_lift. Qed.

(** Universe instantiation preserves recursive arity validity. *)
Lemma recursive_arity_valid_instance kn mib t u :
  recursive_arity_valid kn mib t -> recursive_arity_valid kn mib (subst_instance u t).
Proof. apply recursive_arity_valid_same. apply recursive_signature_instance. Qed.

(** Relocating field variables preserves recursive arity validity. *)
Lemma recursive_arity_valid_relocate kn mib t positions depth :
  recursive_arity_valid kn mib t -> recursive_arity_valid kn mib (P.relocate_fields positions depth t).
Proof. apply recursive_arity_valid_same. apply recursive_signature_relocate. Qed.

(** Mapping field terms preserves recursive-field counts whenever it preserves
    their recursive signatures. *)
Lemma recursive_field_map kn f d :
  (forall t, recursive_signature (f t) = recursive_signature t) ->
  recursive_field kn (map_decl f d) = recursive_field kn d.
Proof.
  intro same. destruct d as [na [value|] A sd]; unfold recursive_field, map_decl; cbn;
    [reflexivity|now rw same].
Qed.

(** Count recursive fields across concatenated contexts. *)
Lemma recursive_fields_app kn ctx ctx' :
  recursive_fields kn (ctx ++ ctx') = recursive_fields kn ctx + recursive_fields kn ctx'.
Proof.
  unfold recursive_fields. induction ctx as [|d ctx ih]; cbn; [reflexivity|]. rw ih. lia.
Qed.

(** Reversing declarations preserves their recursive field count. *)
Lemma recursive_fields_rev kn ctx : recursive_fields kn (List.rev ctx) = recursive_fields kn ctx.
Proof.
  induction ctx as [|d ctx ih]; cbn [List.rev]; [reflexivity|].
  rw recursive_fields_app ih.
  change (recursive_fields kn ctx + (recursive_field kn d + 0) =
    recursive_field kn d + recursive_fields kn ctx). lia.
Qed.

(** Lifting a context preserves its recursive field count. *)
Lemma recursive_fields_lift kn n k ctx :
  recursive_fields kn (PCUICEnvironment.lift_context n k ctx) = recursive_fields kn ctx.
Proof.
  rw lift_context_indexed. unfold mapi. generalize (#|ctx|) as len. generalize 0 as start.
  unfold recursive_fields.
  induction ctx as [|d ctx ih]; intros start len; cbn [mapi_rec fold_right].
  - reflexivity.
  - rw (recursive_field_map _ _ _ (fun t => recursive_signature_lift t _ _)) ih. reflexivity.
Qed.

(** Universe instantiation preserves the recursive field count. *)
Lemma recursive_fields_instance kn u ctx :
  recursive_fields kn (subst_instance u ctx) = recursive_fields kn ctx.
Proof.
  unfold recursive_fields.
  induction ctx as [|[na [value|] A sd] ctx ih]; cbn; auto;
    unfold recursive_field; cbn; rw recursive_signature_instance; now rw ih.
Qed.

(** The arity certificate for each assumption field is preserved by lifting. *)
Lemma fields_arities_lift kn mib n k ctx :
  Forall (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) ctx ->
  Forall (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type))
    (PCUICEnvironment.lift_context n k ctx).
Proof.
  rw lift_context_indexed. unfold mapi. generalize (#|ctx|) as len. generalize 0 as start.
  induction ctx as [|[na [value|] A sd] ctx ih]; intros start len valid; cbn.
  - constructor.
  - inversion valid as [|? ? head tail]; subst. constructor; [discriminate|].
    now apply ih.
  - inversion valid as [|? ? head tail]; subst. constructor.
    + intros _. apply recursive_arity_valid_lift. now apply head.
    + now apply ih.
Qed.

(** Universe instantiation preserves the same certificates, without requiring
    consistency of the universe instance. *)
Lemma fields_arities_instance kn mib u ctx :
  Forall (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) ctx ->
  Forall (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type))
    (subst_instance u ctx).
Proof.
  induction ctx as [|[na [value|] A sd] ctx ih]; intros valid; cbn.
  - constructor.
  - inversion valid as [|? ? head tail]; subst. constructor; [discriminate|].
    now apply ih.
  - inversion valid as [|? ? head tail]; subst. constructor.
    + intros _. apply recursive_arity_valid_instance. now apply head.
    + now apply ih.
Qed.

(** Constructor indices instantiate precisely the assumptions of their
    telescope, even when the index context contains local definitions. *)
Lemma local_block_arities_with_lets {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib :
  wf Σ -> declared_minductive Σ kn mib ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib ->
  block_arities kn mib.
Proof.
  intros wfΣ declared formed. split.
  - intros i component selected. exact (local_inductive_realargs _ _ _ formed _ _ selected).
  - intros i component j ctor selected constructed. split.
    + pose proof (component_formed := nth_error_alli selected (onInductives formed)).
      cbn in component_formed.
      destruct (All2_nth_error_Some j ctor (onConstructors component_formed) constructed)
        as [sorts [_ ctor_formed]].
      pose proof (size := PCUICTyping.ctx_inst_length (on_cindices ctor_formed)).
      now rw context_assumptions_rev context_assumptions_lift_context in size.
    + exact (local_constructor_recursive_arities _ _ _ wfΣ declared formed _ _ _ _ selected constructed).
Qed.

(** Extract the arity metadata from local inductive formation. *)
Lemma local_block_arities {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib :
  wf Σ -> declared_minductive Σ kn mib ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib ->
  indices_without_lets mib = true -> block_arities kn mib.
Proof.
  intros wfΣ declared formed nolets.
  exact (local_block_arities_with_lets Σ kn mib wfΣ declared formed).
Qed.

(** Adding a prefix moves component binders without changing their arities. *)
Lemma component_arities_prefix mib nparams ctx offset prefix :
  component_arities mib nparams ctx offset ->
  component_arities mib nparams (prefix ++ ctx) (#|prefix| + offset).
Proof.
  intros arities i component selected.
  destruct (arities i component selected) as [d [found arity]]. exists d. split; [|exact arity].
  rw nth_error_app_ge; [lia|]. replace (#|prefix| + offset + (#|ind_bodies mib| - S i) - #|prefix|)
    with (offset + (#|ind_bodies mib| - S i)) by lia. exact found.
Qed.

(** The initial motive context realizes the component-arity invariant. *)
Lemma make_pred_context_arities kn u mib s uniform nonuniform :
  component_arities mib (context_assumptions nonuniform)
    (P.make_pred_context kn u mib s uniform nonuniform ++ uniform) 0.
Proof.
  intros i component selected.
  eexists. split.
  - cbn [Nat.add]. apply nth_error_app_left.
    exact (make_pred_context_nth _ _ _ _ _ _ _ _ selected).
  - cbn [decl_type]. rw make_type_pred_arity.
    unfold P.get_indices. rw context_assumptions_subst_instance. lia.
Qed.

(** Apply any selected component binder with its complete argument list. *)
Lemma apply_component_success mib nparams ctx offset i component args :
  component_arities mib nparams ctx offset ->
  nth_error mib.(ind_bodies) i = Some component ->
  #|args| = nparams + context_assumptions component.(ind_indices) + 1 ->
  exists out, apply_rel ctx (offset + (#|mib.(ind_bodies)| - S i)) args = Some out.
Proof.
  intros arities selected count.
  destruct (arities i component selected) as [d [found arity]].
  eapply apply_rel_success; [exact found|]. lia.
Qed.

(** A generated return type has exactly the arity of its component binder. *)
Lemma make_return_type_arity kn u i component s uniform nonuniform ninds nctors outer ty :
  P.make_return_type kn u i component s uniform nonuniform ninds nctors outer = Some ty ->
  product_arity ty.1 = context_assumptions nonuniform +
    context_assumptions component.(ind_indices) + 1.
Proof.
  unfold P.make_return_type.
  destruct (P.make_pred _ _ _ _ _) as [result|] eqn:applied; [|discriminate].
  intros success. injection success as <-. rw product_arity_close_prods.
  pose proof (app := make_pred_isApp _ _ _ _ _ _ applied).
  assert (zero : product_arity result.(annotated_value) = 0).
  { destruct result.(annotated_value); cbn in *; congruence. }
  rw zero. unfold P.make_return_context, P.get_indices. cbn [context_assumptions].
  rw context_assumptions_app !lift_context_assumptions context_assumptions_subst_instance. cbn. lia.
Qed.

(** Recursive hypotheses are generated whenever the field's head metadata
    and the motive and field binder arities agree. *)
Lemma make_rec_call_hyp_success kn mib s nuniform nparams ctx offset position ty sd d :
  block_arities kn mib -> nuniform + nparams = mib.(ind_npars) ->
  component_arities mib nparams ctx offset ->
  recursive_arity_valid kn mib ty -> nth_error ctx position = Some d ->
  product_arity d.(decl_type) = product_arity ty ->
  exists out, P.make_rec_call_hyp kn mib s nuniform ctx offset position ty sd = Some out /\
    (match out with Some _ => 1 | None => 0 end) =
      recursive_field kn (vass (mkBindAnn nAnon Relevant) sd ty).
Proof.
  intros metadata params motives valid found field_arity.
  pose proof (signature := recursive_signature_decompose ty sd).
  pose proof (head_free := decompose_prod_decls_head ty sd).
  pose proof (local_arity := product_arity_decompose ty sd).
  unfold P.make_rec_call_hyp.
  destruct (decompose_prod_decls ty sd) as [[locals head] r] eqn:decomposed.
  destruct head; cbn [isProd] in head_free; try (exfalso; destruct head_free as [a b]; congruence).
  all: try (exists None; split; [reflexivity|]; unfold recursive_field; cbn;
    rw -signature; reflexivity).
  destruct (eqb kn ind.(inductive_mind)) eqn:own.
  - assert (same : ind.(inductive_mind) = kn).
    { symmetry. now apply ReflectEq.eqb_eq. }
    destruct (valid ind #|args| ltac:(symmetry; exact signature) same)
      as [component [selected arity]].
    rw selected.
    destruct (apply_field_under_telescope ctx position d locals found ltac:(lia))
      as [value applied]. rw applied. unfold P.make_pred.
    assert (argcount : #|skipn nuniform (firstn mib.(ind_npars) args) ++
        skipn mib.(ind_npars) args ++ [value.(annotated_value)]| =
        nparams + context_assumptions component.(ind_indices) + 1).
    { rw !length_app !length_skipn length_firstn. cbn [length].
      rw arity (proj1 metadata _ _ selected). lia. }
    destruct (apply_component_success mib nparams (locals ++ ctx) (#|locals| + offset)
      ind.(inductive_ind) component _ (component_arities_prefix _ _ _ _ _ motives)
      selected argcount) as [hyp applied_hyp].
    replace (offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals|)
      with (#|locals| + offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind))) by lia.
    rw applied_hyp. eexists. split; [reflexivity|].
    unfold recursive_field. cbn. rw -signature. cbn. now rw own.
  - exists None. split; [reflexivity|].
    unfold recursive_field. cbn. rw -signature. cbn. now rw own.
Qed.

(** Field traversal succeeds and adds exactly one assumption for each
    recursive hypothesis, while preserving every original declaration. *)
Lemma make_args_and_rec_calls_success kn mib s nuniform nparams offset base fields ctx positions :
  block_arities kn mib -> nuniform + nparams = mib.(ind_npars) ->
  component_arities mib nparams base offset ->
  Forall (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) fields ->
  exists out out_positions,
    P.make_args_and_rec_calls kn mib s nuniform offset base fields ctx positions =
      Some (out, out_positions) /\
    context_assumptions out = context_assumptions ctx +
      context_assumptions fields + recursive_fields kn fields.
Proof.
  intros metadata params motives.
  induction fields as [|[na [value|] A sd] fields ih] in ctx, positions |- *; intro valid.
  - exists ctx, positions. cbn [P.make_args_and_rec_calls P.interleave_induction_hypotheses map]. split;
    [reflexivity|].
    cbn [context_assumptions recursive_fields fold_right]. lia.
  - inversion valid as [|? ? head tail]; subst. rw make_args_and_rec_calls_cons; cbn [map_decl].
    lazymatch goal with
    | |- context [P.make_args_and_rec_calls _ _ _ _ _ _ fields ?next ?refs] =>
      destruct (ih next refs tail) as [out [refs' [generated size]]]
    end.
    rw generated. exists out, refs'. split; [reflexivity|].
    cbn [context_assumptions recursive_fields fold_right recursive_field] in size |- *.
    exact size.
  - inversion valid as [|? ? head tail]; subst. rw make_args_and_rec_calls_cons; cbn [map_decl].
    set (field := map_decl (P.relocate_fields positions #|ctx|) (vass na sd A)).
    assert (field_valid : recursive_arity_valid kn mib (lift0 1 field.(decl_type))).
    { apply recursive_arity_valid_lift. apply recursive_arity_valid_relocate. now apply head. }
    assert (local_motives : component_arities mib nparams (field :: ctx ++ base)
      (offset + S #|ctx|)).
    { replace (offset + S #|ctx|) with (#|field :: ctx| + offset) by (cbn; lia).
      exact (component_arities_prefix _ _ _ _ (field :: ctx) motives). }
    destruct (make_rec_call_hyp_success kn mib s nuniform nparams (field :: ctx ++ base)
      (offset + S #|ctx|) 0 (lift0 1 field.(decl_type)) sd field metadata params local_motives
      field_valid eq_refl ltac:(symmetry; apply product_arity_lift)) as [hyp [generated howmany]].
    fold field. rw generated.
    assert (count : recursive_field kn (vass (mkBindAnn nAnon Relevant) sd
      (lift0 1 field.(decl_type))) = recursive_field kn (vass na sd A)).
    { unfold recursive_field, field, map_decl. cbn.
      rw recursive_signature_lift recursive_signature_relocate. reflexivity. }
    rw count in howmany.
    destruct hyp as [hyp|]; cbn.
    + destruct (ih (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 :: field :: ctx)
        (map S (0 :: map S positions)) tail) as [out [refs [generated' size]]].
      rw generated'. exists out, refs. split; [reflexivity|].
      cbn [context_assumptions field map_decl] in size.
      change (context_assumptions out = context_assumptions ctx +
        S (context_assumptions fields) + (recursive_field kn (vass na sd A) + recursive_fields kn fields)).
      rw -howmany. cbn in size. lia.
    + destruct (ih (field :: ctx) (0 :: map S positions) tail) as [out [refs [generated' size]]].
      rw generated'. exists out, refs. split; [reflexivity|].
      cbn [context_assumptions field map_decl] in size.
      change (context_assumptions out = context_assumptions ctx +
        S (context_assumptions fields) + (recursive_field kn (vass na sd A) + recursive_fields kn fields)).
      rw -howmany. cbn in size. lia.
Qed.

(** Constructor premise construction succeeds with the arity expected by its
    branch: parameters, fields, and the associated induction hypotheses. *)
Lemma make_type_ctor_success kn u mib s i component j ctor uniform nonuniform previous outer :
  block_arities kn mib ->
  context_assumptions uniform + context_assumptions nonuniform = mib.(ind_npars) ->
  nth_error mib.(ind_bodies) i = Some component ->
  nth_error component.(ind_ctors) j = Some ctor ->
  component_arities mib (context_assumptions nonuniform) outer previous ->
  exists ty, P.make_type_ctor kn u mib s i j ctor uniform nonuniform previous outer = Some ty /\
    product_arity ty.1 = premise_arity kn (context_assumptions nonuniform) ctor.
Proof.
  intros metadata params selected constructed motives.
  destruct (proj2 metadata _ _ _ _ selected constructed) as [indices fields_valid].
  unfold P.make_type_ctor, P.get_args.
  set (extra := #|mib.(ind_bodies)| + previous).
  set (nonuniform' := PCUICEnvironment.lift_context extra 0 nonuniform).
  set (fields := List.rev (PCUICEnvironment.lift_context extra #|nonuniform|
    (subst_instance u ctor.(cstr_args)))).
  assert (fields_valid' : Forall
    (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) fields).
  { unfold fields. apply Forall_rev. apply fields_arities_lift.
    now apply fields_arities_instance. }
  assert (base_motives : component_arities mib (context_assumptions nonuniform)
    (nonuniform' ++ outer) (#|nonuniform| + previous)).
  { unfold nonuniform'. rw -(lift_context_length extra 0 nonuniform).
    exact (component_arities_prefix _ _ _ _ _ motives). }
  destruct (make_args_and_rec_calls_success kn mib s #|context_arguments uniform 0|
    (context_assumptions nonuniform) (#|nonuniform| + previous)
    (nonuniform' ++ outer) fields [] [] metadata
    ltac:(now rw context_arguments_length) base_motives fields_valid')
    as [out [positions [generated size]]].
  rw generated. unfold P.make_pred.
  match goal with
  | |- context [apply_rel ?ctx ?pos ?args] =>
    assert (args_count : #|args| = context_assumptions nonuniform +
      context_assumptions component.(ind_indices) + 1)
      by (rw !length_app context_arguments_length !length_map; cbn [length]; lia);
    assert (ctx_motives : component_arities mib (context_assumptions nonuniform) ctx
      (#|out| + (#|nonuniform| + previous)))
      by exact (component_arities_prefix _ _ _ _ out base_motives);
    destruct (apply_component_success mib (context_assumptions nonuniform) ctx
      (#|out| + (#|nonuniform| + previous)) i component args ctx_motives selected args_count)
      as [result applied]
  end.
  replace (#|out| + #|nonuniform| + previous + (#|mib.(ind_bodies)| - S i))
    with (#|out| + (#|nonuniform| + previous) + (#|mib.(ind_bodies)| - S i)) by lia.
  rw applied. eexists. split; [reflexivity|].
  rw product_arity_close_prods context_assumptions_app.
  assert (zero : product_arity result.(annotated_value) = 0).
  { eapply apply_rel_arity_zero; [exact applied|].
    intros empty. apply app_eq_nil in empty as [_ empty].
    apply app_eq_nil in empty as [_ empty]. discriminate. }
  rw zero. unfold nonuniform', premise_arity. rw lift_context_assumptions.
  unfold fields in size. rw context_assumptions_rev lift_context_assumptions
    context_assumptions_subst_instance recursive_fields_rev recursive_fields_lift
    recursive_fields_instance in size. cbn [context_assumptions] in size. lia.
Qed.

(** Every flattened constructor retains its component and constructor indices. *)
Lemma constructors_member mib i j ctor :
  In (i, j, ctor) (P.constructors mib) ->
  exists component, nth_error mib.(ind_bodies) i = Some component /\
    nth_error component.(ind_ctors) j = Some ctor.
Proof.
  unfold P.constructors. intros member.
  apply in_concat in member as [entries [entries_at member]].
  apply In_nth_error in entries_at as [i' selected]. rw nth_error_mapi in selected.
  destruct (nth_error mib.(ind_bodies) i') as [component|] eqn:component_at;
    [|discriminate selected]. cbn in selected. injection selected as <-.
  apply In_nth_error in member as [j' selected]. rw nth_error_mapi in selected.
  destruct (nth_error component.(ind_ctors) j') as [ctor'|] eqn:ctor_at;
    [|discriminate selected]. cbn in selected. injection selected as <- <- <-.
  exists component. auto.
Qed.

(** Constructor traversal preserves the arities of its accumulator and adds
    the remaining premises in reverse order. *)
Lemma make_ctor_context_arities kn u mib s uniform nonuniform preds ctors previous ctx :
  block_arities kn mib ->
  context_assumptions uniform + context_assumptions nonuniform = mib.(ind_npars) ->
  component_arities mib (context_assumptions nonuniform) (preds ++ uniform) 0 ->
  (forall i j ctor, In (i, j, ctor) ctors ->
    exists component, nth_error mib.(ind_bodies) i = Some component /\
      nth_error component.(ind_ctors) j = Some ctor) ->
  #|ctx| = previous ->
  exists out, P.make_ctor_context kn u mib s uniform nonuniform preds ctors previous ctx = Some out /\
    context_arities out = List.rev (map
      (fun entry => premise_arity kn (context_assumptions nonuniform) entry.2) ctors) ++
      context_arities ctx.
Proof.
  intros metadata params motives. induction ctors as [|[[i j] ctor] ctors ih]
    in previous, ctx |- *; intros valid size.
  - exists ctx. split; reflexivity.
  - destruct (valid i j ctor (or_introl eq_refl)) as [component [selected constructed]].
    assert (outer : component_arities mib (context_assumptions nonuniform)
      (ctx ++ preds ++ uniform) previous).
    { replace previous with (#|ctx| + 0) by lia.
      exact (component_arities_prefix _ _ _ _ ctx motives). }
    destruct (make_type_ctor_success kn u mib s i component j ctor uniform nonuniform
      previous (ctx ++ preds ++ uniform) metadata params selected constructed outer)
      as [ty [generated arity]].
    cbn [P.make_ctor_context]. rw generated.
    destruct (ih (S previous)
      (vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1 :: ctx)
      ltac:(intros i' j' ctor' member; apply valid; now right)
      ltac:(cbn; lia)) as [out [generated' arities]].
    rw generated'. exists out. split; [reflexivity|].
    rw arities. cbn [map List.rev]. rw -app_assoc.
    change (List.rev (map (fun entry => premise_arity kn (context_assumptions nonuniform) entry.2) ctors) ++
      (product_arity ty.1 :: context_arities ctx) =
      List.rev (map (fun entry => premise_arity kn (context_assumptions nonuniform) entry.2) ctors) ++
      (premise_arity kn (context_assumptions nonuniform) ctor :: context_arities ctx)).
    now rw arity.
Qed.

(** The full constructor context is in reverse declaration order, and each
    entry has the premise arity of its source constructor. *)
Lemma make_ctor_context_success kn u mib s uniform nonuniform :
  block_arities kn mib ->
  context_assumptions uniform + context_assumptions nonuniform = mib.(ind_npars) ->
  exists ctors,
    P.make_ctor_context kn u mib s uniform nonuniform
      (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 [] = Some ctors /\
    context_arities ctors = List.rev (map
      (fun entry => premise_arity kn (context_assumptions nonuniform) entry.2)
      (P.constructors mib)).
Proof.
  intros metadata params.
  destruct (make_ctor_context_arities kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 []
    metadata params (make_pred_context_arities _ _ _ _ _ _)
    (constructors_member mib) eq_refl) as [ctors [generated arities]].
  exists ctors. split; [exact generated|]. now rw app_nil_r in arities.
Qed.

(** Successful type generation exposes the shared constructor context used
    again by body generation. *)
Lemma gen_elim_type_constructor_context mib ind u s ty uniform nonuniform :
  get_params_sep (count_uniform_parameters ind.(inductive_mind) mib)
    mib u = (uniform, nonuniform) ->
  P.gen_elim_type mib ind u s = Some ty ->
  exists ctors, P.make_ctor_context ind.(inductive_mind) u mib s uniform nonuniform
    (P.make_pred_context ind.(inductive_mind) u mib s uniform nonuniform)
    (P.constructors mib) 0 [] = Some ctors.
Proof.
  intros params. rewrite P.gen_elim_type_equation. unfold P.make_shared_context.
  destruct (nth_error _ _) as [component|]; [|discriminate]. rw params.
  destruct (P.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|] eqn:generated;
    [|discriminate]. intros _. eexists. reflexivity.
Qed.

(** * Recursive calls, branches and mutual bodies *)

(** Successful recursive-call generation agrees with hypothesis generation
    on whether this field contributes an induction hypothesis. *)
Lemma make_rec_call_proof_success kn mib nuniform nparams ctx shared_args offset position ty sd d :
  block_arities kn mib -> nuniform + nparams = mib.(ind_npars) ->
  component_arities mib (#|shared_args| + nparams) ctx offset ->
  recursive_arity_valid kn mib ty -> nth_error ctx position = Some d ->
  product_arity d.(decl_type) = product_arity ty ->
  exists out, P.make_rec_call_proof kn mib nuniform ctx shared_args offset position ty sd = Some out /\
    (match out with Some _ => 1 | None => 0 end) =
      recursive_field kn (vass (mkBindAnn nAnon Relevant) sd ty).
Proof.
  intros metadata params functions valid found field_arity.
  pose proof (signature := recursive_signature_decompose ty sd).
  pose proof (head_free := decompose_prod_decls_head ty sd).
  pose proof (local_arity := product_arity_decompose ty sd).
  unfold P.make_rec_call_proof.
  destruct (decompose_prod_decls ty sd) as [[locals head] r] eqn:decomposed.
  destruct head; cbn [isProd] in head_free;
    try (exfalso; destruct head_free as [a b]; congruence).
  all: try (exists None; split; [reflexivity|]; unfold recursive_field; cbn;
    rw -signature; reflexivity).
  destruct (eqb kn ind.(inductive_mind)) eqn:own.
  - assert (same : ind.(inductive_mind) = kn).
    { symmetry. now apply ReflectEq.eqb_eq. }
    destruct (valid ind #|args| ltac:(symmetry; exact signature) same)
      as [component [selected arity]].
    rw selected.
    destruct (apply_field_under_telescope ctx position d locals found ltac:(lia))
      as [value applied]. rw applied.
    assert (argcount : #|map (lift0 #|locals|) shared_args ++ skipn nuniform args ++
      [value.(annotated_value)]| =
        #|shared_args| + nparams + context_assumptions component.(ind_indices) + 1).
    { rw !length_app length_map length_skipn. cbn [length].
      rw arity (proj1 metadata _ _ selected). lia. }
    destruct (apply_component_success mib (#|shared_args| + nparams) (locals ++ ctx) (#|locals| + offset)
      ind.(inductive_ind) component _ (component_arities_prefix _ _ _ _ _ functions)
      selected argcount) as [call applied_call].
    replace (offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals|)
      with (#|locals| + offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind))) by lia.
    rw applied_call. eexists. split; [reflexivity|].
    unfold recursive_field. cbn. rw -signature. cbn. now rw own.
  - exists None. split; [reflexivity|].
    unfold recursive_field. cbn. rw -signature. cbn. now rw own.
Qed.

(** Branch arguments contain all assumption fields and their recursive calls,
    in the same order and number as the constructor premise expects. *)
Lemma compute_args_fix_success kn mib nuniform nparams ctx shared_args offset fields :
  block_arities kn mib -> nuniform + nparams = mib.(ind_npars) ->
  component_arities mib (#|shared_args| + nparams) ctx offset ->
  Forall (fun entry => nth_error ctx entry.1 = Some entry.2 /\
    (entry.2.(decl_body) = None -> recursive_arity_valid kn mib entry.2.(decl_type))) fields ->
  exists args, P.compute_args_fix kn mib nuniform ctx shared_args offset fields = Some args /\
    #|args| = context_assumptions (map snd fields) + recursive_fields kn (map snd fields).
Proof.
  intros metadata params functions.
  induction fields as [|[i [na [value|] A sd]] fields ih]; intro valid.
  - exists []. split; reflexivity.
  - inversion valid as [|? ? head tail]; subst.
    destruct (ih tail) as [args [generated size]].
    cbn [P.compute_args_fix map fst snd]. rw generated.
    exists args. split; [reflexivity|]. exact size.
  - inversion valid as [|? ? head tail]; subst.
    destruct head as [found field_valid].
    destruct (ih tail) as [args [generated size]].
    cbn [P.compute_args_fix map fst snd]. rw generated.
    destruct (make_rec_call_proof_success kn mib nuniform nparams ctx shared_args offset i
      (lift0 (S i) A) sd (vass na sd A) metadata params functions
      (recursive_arity_valid_lift _ _ _ _ _ (field_valid eq_refl)) found
      ltac:(cbn [decl_type]; symmetry; apply product_arity_lift)) as [call [made howmany]].
    rw made.
    assert (count : recursive_field kn (vass (mkBindAnn nAnon Relevant) sd (lift0 (S i) A)) =
      recursive_field kn (vass na sd A)).
    { unfold recursive_field. cbn. now rw recursive_signature_lift. }
    rw count in howmany. destruct call as [call|].
    + exists (tRel i :: call :: args). split; [reflexivity|].
      change (S (S #|args|) = S (context_assumptions (map snd fields)) +
        (recursive_field kn (vass na sd A) + recursive_fields kn (map snd fields))).
      rw -howmany. lia.
    + exists (tRel i :: args). split; [reflexivity|].
      change (S #|args| = S (context_assumptions (map snd fields)) +
        (recursive_field kn (vass na sd A) + recursive_fields kn (map snd fields))).
      rw -howmany. lia.
Qed.

(** The flattened constructor position of the first constructor of a component. *)
Definition constructor_offset (mib : mutual_inductive_body) i :=
  fold_left (fun n component => n + #|component.(ind_ctors)|)
    (firstn i mib.(ind_bodies)) 0.

(** Constructor-premise lookup is shared by all branches of the mutual block. *)
Definition constructor_arities kn (mib : mutual_inductive_body) nparams (ctx : context) offset :=
  forall i component j ctor,
  nth_error mib.(ind_bodies) i = Some component ->
  nth_error component.(ind_ctors) j = Some ctor ->
  exists d, nth_error ctx
    (offset + (#|P.constructors mib| - S (constructor_offset mib i + j))) = Some d /\
    product_arity d.(decl_type) = premise_arity kn nparams ctor.

(** This is the recursive binder context appearing in [gen_elim_term]. *)
Definition generated_fix_context (s : sort) (types : list (term * sort)) :=
  List.rev (mapi (fun i ty => vass (mkBindAnn (nNamed "F") (relevance_of_sort s))
    ty.2 (lift0 i ty.1)) types).

(** The flattened constructor enumeration preserves both source indices. *)
Lemma constructors_nth mib i component j ctor :
  nth_error mib.(ind_bodies) i = Some component ->
  nth_error component.(ind_ctors) j = Some ctor ->
  nth_error (P.constructors mib) (constructor_offset mib i + j) = Some (i, j, ctor).
Proof.
  assert (sum : forall bodies acc,
    fold_left (fun n component => n + #|component.(ind_ctors)|) bodies acc =
    acc + fold_left (fun n component => n + #|component.(ind_ctors)|) bodies 0).
  { intros bodies. induction bodies as [|body bodies ih]; intro acc; cbn; [lia|].
    rw (ih (acc + #|body.(ind_ctors)|)) (ih #|body.(ind_ctors)|). lia. }
  assert (walk : forall bodies start i component j ctor,
    nth_error bodies i = Some component -> nth_error component.(ind_ctors) j = Some ctor ->
    nth_error (concat (mapi_rec (fun k body => mapi (fun j ctor => (k, j, ctor)) body.(ind_ctors)) bodies
      start))
      (fold_left (fun n body => n + #|body.(ind_ctors)|) (firstn i bodies) 0 + j) =
    Some (start + i, j, ctor)).
  { intros bodies. induction bodies as [|body bodies ih]; intros start k component' j' ctor' selected
    constructed.
    - destruct k; discriminate selected.
    - destruct k as [|k].
      + cbn in selected. injection selected as <-.
        cbn [firstn fold_left mapi_rec concat Nat.add].
        rw nth_error_app_lt.
        * rw mapi_length. exact (nth_error_Some_length constructed).
        * rw nth_error_mapi constructed. cbn. now rw Nat.add_0_r.
      + cbn [firstn fold_left mapi_rec concat] in *.
        rw (sum (firstn k bodies) #|body.(ind_ctors)|).
        rw nth_error_app_ge; [rw mapi_length; lia|]. rw mapi_length.
        replace (#|body.(ind_ctors)| +
          fold_left (fun n body => n + #|body.(ind_ctors)|) (firstn k bodies) 0 + j' - #|body.(ind_ctors)|)
          with (fold_left (fun n body => n + #|body.(ind_ctors)|) (firstn k bodies) 0 + j') by lia.
        rw (ih (S start) k component' j' ctor' selected constructed).
        replace (S start + k) with (start + S k) by lia. reflexivity. }
  intros selected constructed.
  exact (walk mib.(ind_bodies) 0 i component j ctor selected constructed).
Qed.

(** Arity equality of contexts provides actual declaration lookup witnesses. *)
Lemma context_arities_lookup ctx i arity :
  nth_error (context_arities ctx) i = Some arity ->
  exists d, nth_error ctx i = Some d /\ product_arity d.(decl_type) = arity.
Proof.
  unfold context_arities. rw nth_error_map.
  destruct (nth_error ctx i) as [d|]; [|discriminate].
  cbn. intros h. injection h as <-. exists d. auto.
Qed.

(** The generated constructor context realizes constructor-premise lookup. *)
Lemma constructor_context_arities kn mib nparams ctors suffix :
  context_arities ctors = List.rev (map (fun entry => premise_arity kn nparams entry.2)
    (P.constructors mib)) ->
  constructor_arities kn mib nparams (ctors ++ suffix) 0.
Proof.
  intros arities i component j ctor selected constructed.
  pose proof (position := constructors_nth _ _ _ _ _ selected constructed).
  pose proof (bound := nth_error_Some_length position).
  assert (found : nth_error (context_arities ctors)
    (#|P.constructors mib| - S (constructor_offset mib i + j)) =
    Some (premise_arity kn nparams ctor)).
  { rw arities.
    pose proof (mapped := f_equal (option_map (fun entry => premise_arity kn nparams entry.2)) position).
    rw -nth_error_map in mapped. cbn in mapped.
    rw (nth_error_rev (map (fun entry => premise_arity kn nparams entry.2) (P.constructors mib))
      (constructor_offset mib i + j) ltac:(now rw length_map)) length_map in mapped.
    exact mapped. }
  destruct (context_arities_lookup _ _ _ found) as [d [lookup arity]].
  exists d. split; [|exact arity]. cbn [Nat.add]. now apply nth_error_app_left.
Qed.

(** Adding a prefix shifts constructor-premise positions uniformly. *)
Lemma constructor_arities_prefix kn mib nparams ctx offset prefix :
  constructor_arities kn mib nparams ctx offset ->
  constructor_arities kn mib nparams (prefix ++ ctx) (#|prefix| + offset).
Proof.
  intros arities i component j ctor selected constructed.
  destruct (arities i component j ctor selected constructed) as [d [found arity]].
  exists d. split; [|exact arity].
  rw nth_error_app_ge; [lia|].
  replace (#|prefix| + offset + (#|P.constructors mib| - S (constructor_offset mib i + j)) - #|prefix|)
    with (offset + (#|P.constructors mib| - S (constructor_offset mib i + j))) by lia.
  exact found.
Qed.

(** Constructing all return types provides the component arities needed for
    calls through the mutually recursive binder context. *)
Lemma return_types_success kn u mib s uniform nonuniform ctors :
  let outer := ctors ++ P.make_pred_context kn u mib s uniform nonuniform ++ uniform in
  exists types,
    map_option_out (mapi (fun i component =>
      P.make_return_type kn u i component s uniform nonuniform #|mib.(ind_bodies)| #|ctors|
        (ctors ++ P.make_pred_context kn u mib s uniform nonuniform ++ uniform)) mib.(ind_bodies)) = Some
          types /\
    #|types| = #|mib.(ind_bodies)| /\
    component_arities mib (context_assumptions outer + context_assumptions nonuniform)
      (generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types)) 0.
Proof.
  intro outer.
  destruct (sequence_options_mapi_success (fun i component =>
    P.make_return_type kn u i component s uniform nonuniform #|mib.(ind_bodies)| #|ctors|
      (ctors ++ P.make_pred_context kn u mib s uniform nonuniform ++ uniform)) mib.(ind_bodies)
    ltac:(intros i component selected; now apply make_return_type_success)) as [types generated].
  destruct (sequence_options_spec _ _ generated) as [size lookup]. rw mapi_length in size.
  exists types. split; [exact generated|]. split; [exact size|].
  intros i component selected. specialize (lookup i).
  rw nth_error_mapi selected in lookup.
  destruct (nth_error types i) as [ty|] eqn:type_at; [|discriminate lookup].
  cbn in lookup. injection lookup as type_generated.
  set (full := map (fun ty => close_prods outer ty.2 ty.1) types).
  set (closed := close_prods outer ty.2 ty.1).
  have closed_at : nth_error full i = Some closed by (unfold full; now rw nth_error_map type_at).
  exists (vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) closed.2 (lift0 i closed.1)).
  split.
  - cbn [Nat.add]. unfold generated_fix_context.
    assert (entry : nth_error (mapi (fun k ty =>
      vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) ty.2 (lift0 k ty.1)) full) i =
      Some (vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) closed.2 (lift0 i closed.1))).
    { now rw nth_error_mapi closed_at. }
    pose proof (bound := nth_error_Some_length closed_at).
    rw (nth_error_rev (mapi (fun k ty =>
      vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) ty.2 (lift0 k ty.1)) full)
      i ltac:(now rw mapi_length)) mapi_length /full length_map size in entry.
    exact entry.
  - cbn [decl_type]. rw product_arity_lift.
    unfold closed. rw product_arity_close_prods (make_return_type_arity _ _ _ _ _ _ _ _ _ _ _
      type_generated). lia.
Qed.

(** Branch fields retain their source arities and recursive-field counts
    under the lifts and universe instantiation performed by [make_case]. *)
Lemma case_fields_metadata kn mib u extra nparams nindices ctor args ctx :
  Forall (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) ctor.(cstr_args) ->
  args = PCUICEnvironment.lift_context (S nindices) 0
    (PCUICEnvironment.lift_context extra nparams (subst_instance u ctor.(cstr_args))) ->
  Forall (fun entry => nth_error (args ++ ctx) entry.1 = Some entry.2 /\
    (entry.2.(decl_body) = None -> recursive_arity_valid kn mib entry.2.(decl_type)))
    (List.rev (mapi (fun i d => (i, d)) args)) /\
  context_assumptions (map snd (List.rev (mapi (fun i d => (i, d)) args))) +
    recursive_fields kn (map snd (List.rev (mapi (fun i d => (i, d)) args))) =
    context_assumptions ctor.(cstr_args) + recursive_fields kn ctor.(cstr_args).
Proof.
  intros valid args_eq.
  assert (valid' : Forall (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) args).
  { rw args_eq. apply fields_arities_lift. apply fields_arities_lift.
    now apply fields_arities_instance. }
  split.
  - apply Forall_rev. apply Forall_forall. intros [i d] member.
    apply In_nth_error in member as [k selected]. rw nth_error_mapi in selected.
    destruct (nth_error args k) as [d'|] eqn:found; [|discriminate selected].
    cbn in selected. injection selected as <- <-. split.
    + now apply nth_error_app_left.
    + rw Forall_forall in valid'. apply valid'. exact (nth_error_In _ _ found).
  - rw map_rev map_mapi. cbn [snd]. rw mapi_cst_map map_id.
    rw context_assumptions_rev recursive_fields_rev args_eq.
    rw !lift_context_assumptions context_assumptions_subst_instance
      !recursive_fields_lift recursive_fields_instance. reflexivity.
Qed.

(** Apply a constructor premise to its non-uniform parameters, original
    fields and recursive calls. The supplied metadata describes the already
    instantiated and lifted branch fields. *)
Lemma constructor_branch_success kn mib nuniform nonuniform shared ctx depth nctors args
    i component j ctor nonuniform_offset :
  block_arities kn mib -> nuniform + context_assumptions nonuniform = mib.(ind_npars) ->
  nth_error mib.(ind_bodies) i = Some component ->
  nth_error component.(ind_ctors) j = Some ctor -> nctors = #|P.constructors mib| ->
  component_arities mib (context_assumptions shared + context_assumptions nonuniform) ctx (depth +
    #|shared|) ->
  constructor_arities kn mib (context_assumptions nonuniform) ctx depth ->
  Forall (fun entry => nth_error (args ++ ctx) entry.1 = Some entry.2 /\
    (entry.2.(decl_body) = None -> recursive_arity_valid kn mib entry.2.(decl_type)))
    (List.rev (mapi (fun i d => (i, d)) args)) ->
  context_assumptions (map snd (List.rev (mapi (fun i d => (i, d)) args))) +
    recursive_fields kn (map snd (List.rev (mapi (fun i d => (i, d)) args))) =
    context_assumptions ctor.(cstr_args) + recursive_fields kn ctor.(cstr_args) ->
  exists values result,
    P.compute_args_fix kn mib nuniform (args ++ ctx) (context_arguments shared (#|args| + depth))
      (#|args| + depth + #|shared|)
      (List.rev (mapi (fun i d => (i, d)) args)) = Some values /\
    apply_rel (args ++ ctx)
      (#|args| + depth + (nctors - S (constructor_offset mib i + j)))
      (context_arguments nonuniform nonuniform_offset ++ values) = Some result.
Proof.
  intros metadata params selected constructed nctors_count functions premises fields counts.
  destruct (compute_args_fix_success kn mib nuniform (context_assumptions nonuniform)
    (args ++ ctx) (context_arguments shared (#|args| + depth)) (#|args| + depth + #|shared|) _ metadata params
    ltac:(rw context_arguments_length -Nat.add_assoc; exact (component_arities_prefix _ _ _ _ args
      functions)) fields) as [values [generated size]].
  rw counts in size.
  destruct (constructor_arities_prefix _ _ _ _ _ args premises i component j ctor selected constructed)
    as [d [found arity]].
  assert (applied : exists result, apply_rel (args ++ ctx)
    (#|args| + depth + (nctors - S (constructor_offset mib i + j)))
    (context_arguments nonuniform nonuniform_offset ++ values) = Some result).
  { eapply apply_rel_success with (d := d).
    - now rw nctors_count.
    - rw length_app context_arguments_length arity. unfold premise_arity. lia. }
  destruct applied as [result applied]. exists values, result. auto.
Qed.

(** A case succeeds when motives, recursive functions, and constructor
    premises have the arities prescribed by their source declarations. *)
Lemma make_case_success kn u mib s i component uniform nonuniform nctors shared ctx :
  block_arities kn mib ->
  context_assumptions uniform + context_assumptions nonuniform = mib.(ind_npars) ->
  nth_error mib.(ind_bodies) i = Some component -> nctors = #|P.constructors mib| ->
  let depth := #|nonuniform| + #|P.get_indices u component| + 1 in
  component_arities mib (context_assumptions nonuniform) ctx (depth + nctors) ->
  component_arities mib (context_assumptions shared + context_assumptions nonuniform) ctx (depth +
    #|shared|) ->
  constructor_arities kn mib (context_assumptions nonuniform) ctx depth ->
  exists out, P.make_case kn u mib s i component uniform nonuniform nctors shared ctx = Some out.
Proof.
  intros metadata params selected nctors_count depth motives functions premises.
  unfold P.make_case.
  fold depth.
  match goal with
  | |- context [P.make_pred (?prefix ++ ctx) ?pos ?parameters ?indices ?value] =>
    assert (prefix_size : #|prefix| = S #|P.get_indices u component|)
      by (cbn [length]; now rw !lift_context_length);
    assert (argcount : #|parameters ++ indices ++ [value]| =
      context_assumptions nonuniform + context_assumptions component.(ind_indices) + 1)
      by (rw !length_app !context_arguments_length; unfold P.get_indices;
        rw context_assumptions_subst_instance; cbn [length]; lia);
    destruct (apply_component_success mib (context_assumptions nonuniform) (prefix ++ ctx)
      (#|prefix| + (depth + nctors)) i component
      (parameters ++ indices ++ [value]) (component_arities_prefix _ _ _ _ prefix motives)
      selected argcount) as [pred_return applied_pred];
    assert (position_eq : pos = #|prefix| + (depth + nctors) +
      (#|mib.(ind_bodies)| - S i)) by (rw prefix_size; lia);
    rw -position_eq in applied_pred
  end.
  unfold P.make_pred at 1. rw applied_pred.
  match goal with
  | |- context [map_option_out (mapi ?branch component.(ind_ctors))] =>
    assert (branches : exists out, map_option_out (mapi branch component.(ind_ctors)) = Some out)
  end.
  { apply sequence_options_mapi_success. intros j ctor constructed.
    cbn beta iota zeta.
    destruct (proj2 metadata _ _ _ _ selected constructed) as [_ valid].
    match goal with
    | |- context [P.compute_args_fix _ _ _ (?args ++ ctx) _ _ _] =>
      destruct (case_fields_metadata kn mib u (#|mib.(ind_bodies)| + nctors)
        #|nonuniform| #|P.get_indices u component| ctor args ctx valid eq_refl) as [fields counts];
      destruct (constructor_branch_success kn mib #|context_arguments uniform 0| nonuniform shared ctx
        depth nctors args i component j ctor (#|args| + S #|P.get_indices u component|)
        metadata ltac:(now rw context_arguments_length) selected constructed nctors_count
        functions premises fields counts) as [values [result [computed applied]]]
    end.
    rw computed. unfold constructor_offset in applied. rw applied. eexists. reflexivity. }
  destruct branches as [branches generated]. rw generated.
  unfold P.make_pred.
  match goal with
  | |- context [apply_rel ctx ?pos ?args] =>
    assert (argcount' : #|args| = context_assumptions nonuniform +
      context_assumptions component.(ind_indices) + 1)
      by (rw !length_app !context_arguments_length; unfold P.get_indices;
        rw context_assumptions_subst_instance; cbn [length]; lia);
    destruct (apply_component_success mib (context_assumptions nonuniform) ctx
      (depth + nctors) i component args motives selected argcount')
      as [result applied]
  end.
  rw applied. eexists. reflexivity.
Qed.

(** The recursive binder context has one declaration per generated type. *)
Lemma generated_fix_context_length s types : #|generated_fix_context s types| = #|types|.
Proof. unfold generated_fix_context. now rw List.length_rev mapi_length. Qed.

(** The concrete context layout assembled by the generator supplies all three
    lookup invariants required by case construction. *)
Lemma make_case_in_return_context kn u mib s uniform nonuniform ctors types i component :
  let outer := ctors ++ P.make_pred_context kn u mib s uniform nonuniform ++ uniform in
  let shared := lift_context #|mib.(ind_bodies)| 0 outer in
  let F := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  block_arities kn mib ->
  context_assumptions uniform + context_assumptions nonuniform = mib.(ind_npars) ->
  context_arities ctors = List.rev (map
    (fun entry => premise_arity kn (context_assumptions nonuniform) entry.2) (P.constructors mib)) ->
  component_arities mib (context_assumptions outer + context_assumptions nonuniform) F 0 ->
  nth_error mib.(ind_bodies) i = Some component ->
  exists out, P.make_case kn u mib s i component uniform nonuniform #|ctors| shared
    (lift_context #|mib.(ind_bodies)| #|outer| (P.make_return_context kn u i component uniform nonuniform
      (#|mib.(ind_bodies)| + #|ctors|)) ++ shared ++ F) = Some out.
Proof.
  intros outer shared F metadata params ctor_arities functions selected.
  have ctors_length : #|ctors| = #|P.constructors mib|.
  { pose proof (f_equal (@length nat) ctor_arities) as sizes.
    unfold context_arities in sizes. now rw length_map List.length_rev length_map in sizes. }
  set (ctx := lift_context #|mib.(ind_bodies)| #|outer| (P.make_return_context kn u i component uniform
    nonuniform _)).
  have size : #|ctx| = #|nonuniform| + #|P.get_indices u component| + 1.
  { unfold ctx. rw lift_context_length make_return_context_length. lia. }
  have lifted_lookup : forall i d, nth_error outer i = Some d ->
      exists d', nth_error (shared ++ F) i = Some d' /\
        product_arity d'.(decl_type) = product_arity d.(decl_type).
  { intros j d found. eexists. split.
    - apply nth_error_app_left. unfold shared. rw nth_error_lift_context found. reflexivity.
    - cbn. apply product_arity_lift. }
  eapply make_case_success; try eassumption.
  - rw -size. apply component_arities_prefix. intros j body atj.
    have motives := component_arities_prefix _ _ _ _ ctors
      (make_pred_context_arities kn u mib s uniform nonuniform).
    destruct (motives _ _ atj) as [d [found arity]].
    rw Nat.add_0_r in found. destruct (lifted_lookup _ _ found) as [ld [atld eqld]].
    exists ld. split; [exact atld|now rw eqld].
  - rw -size. apply component_arities_prefix.
    unfold shared at 1. rw lift_context_assumptions.
    replace #|shared| with (#|shared| + 0) by lia. now apply component_arities_prefix.
  - rw -size. replace #|ctx| with (#|ctx| + 0) by lia. apply constructor_arities_prefix.
    intros j body k ctor atj atk.
    destruct (constructor_context_arities _ _ _ _
      (P.make_pred_context kn u mib s uniform nonuniform ++ uniform) ctor_arities _ _ _ _ atj atk)
      as [d [found arity]].
    destruct (lifted_lookup _ _ found) as [ld [atld eqld]]. exists ld. split; [exact atld|now rw eqld].
Qed.

(** * 2. Generation succeeds *)
Module Generation.

(** Every component of a locally well-formed block has a generated eliminator
    type, for any universe instance and target sort. *)
Theorem eliminator_type_generation_success_with_lets {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind u s :
  wf Σ -> declared_minductive Σ ind.(inductive_mind) mib ->
  on_inductive (lift_typing typing)
    (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
    ind.(inductive_ind) < #|mib.(ind_bodies)| ->
  ∑ ty, P.gen_elim_type mib ind u s = Some ty.
Proof.
  intros wfΣ declared formed selected. apply option_success.
  rewrite P.gen_elim_type_equation. unfold P.make_shared_context.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:component_at.
  2: { apply nth_error_None in component_at. lia. }
  destruct (get_params_sep (count_uniform_parameters ind.(inductive_mind) mib) mib u)
    as [uniform nonuniform] eqn:params.
  destruct (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
    (count_uniform_parameters_bound _ _) params) as [_ count].
  destruct (make_ctor_context_success _ u _ s uniform nonuniform
    (local_block_arities_with_lets _ _ _ wfΣ declared formed) count) as [ctors [constructed arities]].
  rw constructed make_pred_context_length.
  destruct (make_return_type_success ind.(inductive_mind) u mib s uniform nonuniform ctors
    ind.(inductive_ind) component component_at) as [ty generated].
  rw generated. eexists. reflexivity.
Qed.

(** Body generation reuses the successful type construction and produces a
    mutual fixpoint with parameters, motives and constructor premises inside it. *)
Theorem eliminator_body_generation_success_with_lets {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind u s :
  wf Σ -> declared_minductive Σ ind.(inductive_mind) mib ->
  on_inductive (lift_typing typing)
    (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
    ind.(inductive_ind) < #|mib.(ind_bodies)| ->
  ∑ defs, P.gen_elim_term mib ind u s = Some (tFix defs ind.(inductive_ind)).
Proof.
  intros wfΣ declared formed selected.
  suffices generated : exists defs, P.gen_elim_term mib ind u s =
    Some (tFix defs ind.(inductive_ind)).
  { destruct (P.gen_elim_term mib ind u s) as [body|]; last first.
    - exfalso. destruct generated as [? impossible]. discriminate.
    - exists (match body with tFix defs _ => defs | _ => [] end).
      destruct generated as [closed same]. injection same as same. subst body. reflexivity. }
  destruct (eliminator_type_generation_success_with_lets Σ mib ind u s wfΣ declared formed selected) as
    [ty type_generated].
  destruct (get_params_sep (count_uniform_parameters ind.(inductive_mind) mib) mib u)
    as [uniform nonuniform] eqn:params.
  destruct (gen_elim_type_constructor_context _ _ _ _ _ _ _ params type_generated)
    as [ctors constructed].
  destruct (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
    (count_uniform_parameters_bound _ _) params) as [_ count].
  pose proof (metadata := local_block_arities_with_lets _ _ _ wfΣ declared formed).
  assert (ctor_arities : context_arities ctors = List.rev (map
    (fun entry => premise_arity ind.(inductive_mind) (context_assumptions nonuniform) entry.2)
    (P.constructors mib))).
  { destruct (make_ctor_context_success _ u _ s uniform nonuniform metadata count)
      as [ctors' [constructed' arities]]. rw constructed in constructed'.
    now injection constructed' as <-. }
  destruct (return_types_success ind.(inductive_mind) u mib s uniform nonuniform ctors)
    as [types [generated_types [types_length functions]]].
  unfold P.gen_elim_term.
  rewrite P.gen_elim_block_equation. unfold P.make_shared_context, P.make_body_context.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:component_at.
  2: { apply nth_error_None in component_at. lia. }
  rw params constructed generated_types.
  match goal with
  | |- context [map_option_out (mapi ?make_definition mib.(ind_bodies))] =>
    assert (definitions : exists defs, map_option_out (mapi make_definition mib.(ind_bodies)) = Some defs)
  end.
  { apply sequence_options_mapi_success. intros i component' component_at'.
    cbn beta iota zeta.
    rw nth_error_map. destruct (nth_error types i) as [component_type|] eqn:type_at.
    2: { apply nth_error_None in type_at.
      pose proof (bound := nth_error_Some_length component_at'). lia. }
    destruct (make_case_in_return_context ind.(inductive_mind) u mib s uniform nonuniform ctors types
      i component' metadata count ctor_arities functions component_at') as [value generated_case].
    rw generated_case. eexists. reflexivity. }
  destruct definitions as [defs generated_defs]. rw generated_defs.
  eexists. reflexivity.
Qed.

End Generation.

(** Generated constructor methods introduce assumption binders only. *)
Lemma make_ctor_context_assumptions kn u mib s uniform nonuniform preds constructors previous ctx result :
  P.make_ctor_context kn u mib s uniform nonuniform preds constructors previous ctx = Some result ->
  is_assumption_context ctx = true -> is_assumption_context result = true.
Proof.
  induction constructors as [|[[i k] ctor] constructors ih] in previous,ctx |- *;
    cbn [P.make_ctor_context]; intros generated initial.
  - injection generated as <-. exact initial.
  - destruct (P.make_type_ctor kn u mib s i k ctor uniform nonuniform previous
      (ctx ++ preds ++ uniform)) as [ty|]; [|discriminate].
    apply (ih _ _ generated). exact initial.
Qed.
(** Generated motives introduce assumption binders only. *)
Lemma make_pred_context_assumptions kn u mib s uniform nonuniform :
  is_assumption_context (P.make_pred_context kn u mib s uniform nonuniform) = true.
Proof.
  unfold P.make_pred_context. rw assumption_context_rev. unfold mapi. generalize 0 as start.
  induction mib.(ind_bodies) as [|component components ih]; intro start;
    cbn [mapi_rec is_assumption_context decl_body vass]; [reflexivity|apply ih].
Qed.
(** * 3. Structural well-formedness of the generated fixpoint *)
Module FixpointWellformed.

(** The structural checker accepts any nonempty block with lambda bodies and
    a common recursive block, provided lookup supplies a completed finite
    inductive without eta records. *)
Local Lemma wf_fixpoint_of_components (Σ : global_env) kn mib defs :
  lookup_env Σ kn = Some (InductiveDecl mib) ->
  mib.(ind_finite) = Finite ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  forallb (fun component => negb (eta_record component)) mib.(ind_bodies) = true ->
  defs <> [] ->
  (forall d, In d defs -> isLambda d.(dbody) = true /\ check_one_fix d = Some kn) ->
  wf_fixpoint Σ defs = true.
Proof.
  intros lookup finite completed no_eta nonempty components.
  assert (lambdas : forallb (isLambda_up ∘ dbody) defs = true).
  { apply forallb_forall. intros d member.
    pose proof (proj1 (components d member)) as lambda.
    change (isLambda_up (dbody d) = true).
    destruct (dbody d); try discriminate; reflexivity. }
  assert (checks : map check_one_fix defs = repeat (Some kn) #|defs|).
  { transitivity (map (fun _ => Some kn) defs); [|apply map_cst_repeat].
    apply map_ext_in. intros d member. exact (proj2 (components d member)). }
  assert (completed' : forallb
      (fun component => is_allowed_ind_elimination component.(ind_kelim) Sort.sSProp)
      mib.(ind_bodies) = true).
  { apply All_forallb. eapply All_impl; [exact completed|].
    intros component complete. cbn beta in complete |- *.
    destruct component.(ind_kelim) as [[]|]; cbn; congruence. }
  assert (collect : forall n, map_option_out (repeat (Some kn) n) = Some (repeat kn n)).
  { intro n. induction n; cbn; [reflexivity|]. now rw IHn. }
  assert (same : forall n, forallb (eqb kn) (repeat kn n) = true).
  { intro n. apply forallb_repeat. apply eqb_refl. }
  unfold wf_fixpoint, wf_fixpoint_gen. rw lambdas checks collect.
  destruct defs as [|d defs]; [contradiction|]. cbn [length repeat].
  rw same. unfold check_recursivity_kind, check_no_projections.
  rw lookup finite completed' no_eta. reflexivity.
Qed.

(** With no uniform prefix, the parameter restriction excludes every let-in. *)
Lemma parameters_without_lets_assumptions Γ :
  parameters_without_lets 0 Γ = is_assumption_context Γ.
Proof.
  induction Γ as [|[na [value|] A s] Γ ih]; cbn; auto.
Qed.

(** A let-free parameter telescope satisfies the restriction for any prefix. *)
Lemma parameters_without_lets_weaken Γ n :
  parameters_without_lets 0 Γ -> parameters_without_lets n Γ.
Proof.
  induction Γ as [|[na [value|] A s] Γ ih] in n |- *;
    destruct n; cbn; auto; discriminate.
Qed.

(** Adding shared lambda binders shifts the structural argument position. *)
Local Lemma check_one_fix_shared_products outer ty s name value recursive kn :
  is_assumption_context outer = true ->
  check_one_fix {| dname := name; dtype := ty; dsort := s; dbody := value;
    rarg := recursive |} = Some kn ->
  check_one_fix {| dname := name; dtype := (close_prods outer s ty).1;
    dsort := (close_prods outer s ty).2; dbody := value;
    rarg := context_assumptions outer + recursive |} = Some kn.
Proof.
  intros assumptions structural.
  unfold check_one_fix in structural |- *.
  cbn [rarg dtype close_prods fst].
  rw decompose_shared_products.
  rw app_nil_r decompose_prod_assum_up_ctx.
  destruct (decompose_prod_assum_up [] ty) as [inner result] eqn:decomposed.
  rw smash_context_app smash_assumption_context // List.rev_app_distr.
  rw (assumption_context_length _ assumptions).
  have bound : #|List.rev outer| <= #|outer| + recursive.
  { rw List.length_rev. lia. }
  rw (nth_error_app2 _ _ bound) List.length_rev.
  replace (#|outer| + recursive - #|outer|) with recursive by lia.
  exact structural.
Qed.

Local Lemma fix_result_sort_close_prods outer ty s k :
  fix_result_sort (context_assumptions outer + k) (close_prods outer s ty).1 =
  fix_result_sort k ty.
Proof.
  unfold close_prods; cbn [fst].
  induction outer using rev_ind; [reflexivity|].
  rewrite it_mkProd_or_LetIn_app context_assumptions_app.
  destruct x as [na [b|] A sa]; cbn.
  - now rewrite Nat.add_0_r.
  - now rewrite Nat.add_1_r.
Qed.

Local Lemma fix_result_sort_close_last ctx ty s k :
  is_assumption_context ctx = true ->
  #|ctx| = S k ->
  fix_result_sort k (close_prods ctx s ty).1 = Some s.
Proof.
  destruct ctx as [|[na [b|] A sa] rest]; cbn [length is_assumption_context decl_body];
    try discriminate.
  intros assumptions size. injection size as size. subst k.
  rewrite <- (assumption_context_length _ assumptions).
  rewrite <- (Nat.add_0_r (context_assumptions rest)) at 1.
  change (fix_result_sort (context_assumptions rest + 0)
    (close_prods rest (Sort.sort_of_product sa s) (tProd na sa s A ty)).1 = Some s).
  rewrite fix_result_sort_close_prods. reflexivity.
Qed.

(** Closing the shared assumptions shifts the structural argument. The
    codomain of each member's scrutinee product has the target sort. *)
Theorem gen_elim_term_fixpoint_sorts {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind u s defs :
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
  indices_without_lets mib = true ->
  mib.(ind_finite) = Finite ->
  forallb (fun component => negb (eta_record component)) mib.(ind_bodies) = true ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  P.gen_elim_term mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
  wf_fixpoint Σ defs = true /\ Forall (fun d => fix_result_sort d.(rarg) d.(dtype) = Some s) defs.
Proof.
  intros lookup count parameter_lets index_lets finite no_eta completed.
  unfold P.gen_elim_term.
  rewrite P.gen_elim_block_equation. unfold P.make_shared_context, P.make_body_context.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [selected|] eqn:selected_at;
    [|discriminate].
  destruct (get_params_sep _ mib u) as [uniform nonuniform] eqn:params.
  destruct (P.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|] eqn:methods;
    [|discriminate].
  set (outer := ctors ++ P.make_pred_context _ _ _ _ _ _ ++ uniform).
  set (shared := lift_context #|mib.(ind_bodies)| 0 outer).
  destruct (map_option_out _) as [types|] eqn:returns; [|discriminate].
  destruct (@map_option_out (def sort term) _) as [generated|] eqn:components;
    [|discriminate].
  intros [= <-].
  have param_assumptions : is_assumption_context (subst_instance u mib.(ind_params)) = true.
  { now rw assumption_context_instance -assumption_context_rev -parameters_without_lets_assumptions. }
  rw (get_params_sep_partition _ _ _ _ _ params) assumption_context_app in param_assumptions.
  move/andP: param_assumptions => [nonuniform_assumptions uniform_assumptions].
  have assumptions : is_assumption_context outer = true.
  { unfold outer. now rw !assumption_context_app (make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _
    methods eq_refl)
      make_pred_context_assumptions uniform_assumptions. }
  destruct (sequence_options_spec _ _ components) as [defs_length defs_at].
  destruct (sequence_options_spec _ _ returns) as [_ types_at].
  rw mapi_length in defs_length.
  have checked :
    forall d, In d generated -> isLambda d.(dbody) = true /\ check_one_fix d = Some ind.(inductive_mind) /\
      fix_result_sort d.(rarg) d.(dtype) = Some s.
  { intros d member. apply In_nth_error in member as [i definition_at].
    specialize (defs_at i). rw nth_error_mapi definition_at in defs_at.
    destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:component_at;
      [|discriminate defs_at].
    cbn [option_map] in defs_at. rw nth_error_map in defs_at.
    destruct (nth_error types i) as [ty|] eqn:type_at; [|discriminate defs_at].
    destruct (P.make_case _ _ _ _ _ _ _ _ _ _ _) as [value|] eqn:made;
      [|discriminate defs_at].
    injection defs_at as <-.
    have index_assumptions := indices_without_lets_component _ _ index_lets component_at.
    specialize (types_at i). rw nth_error_mapi component_at type_at in types_at.
    cbn [option_map] in types_at. injection types_at as returned.
    split.
    + change (isLambda (annotated_value (close_lambdas shared (close_lambdas
        (lift_context #|mib.(ind_bodies)| #|outer| (P.make_return_context ind.(inductive_mind) u i
          component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|))) value))) = true).
      apply close_lambdas_isLambda.
      * unfold shared. now rw is_assumption_context_lift_context.
      * have nonempty : #|shared| <> 0.
        { unfold shared, outer. rw lift_context_length !length_app make_pred_context_length.
          pose proof (nth_error_Some_length selected_at). lia. }
        intro empty. now rw empty in nonempty.
    + destruct (get_params_sep_shape _ _ _ _ _ count
        (parameters_without_lets_weaken _ _ parameter_lets) params) as [_ size].
      have arg : mib.(ind_npars) - count_uniform_parameters ind.(inductive_mind) mib +
          #|context_arguments component.(ind_indices) 0| =
          #|nonuniform| + #|component.(ind_indices)|.
      { rw context_arguments_length (assumption_context_length _ index_assumptions) size.
        reflexivity. }
      split.
      * apply check_one_fix_shared_products; [exact assumptions|].
        eapply (make_return_type_check_one_fix ind.(inductive_mind) u i component s uniform nonuniform);
          eassumption.
      * cbn [rarg dtype]. rewrite fix_result_sort_close_prods arg.
        unfold P.make_return_type in returned.
        destruct (P.make_pred _ _ _ _ _) as [result|]; [|discriminate].
        injection returned as <-.
        apply fix_result_sort_close_last.
        -- exact (proj1 (make_return_context_shape _ _ _ _ _ _ _ nonuniform_assumptions index_assumptions)).
        -- exact (proj2 (make_return_context_shape _ _ _ _ _ _ _ nonuniform_assumptions index_assumptions)). }
  split.
  - eapply wf_fixpoint_of_components; [exact lookup|exact finite|exact completed|exact no_eta| |].
    + intro empty. rw empty in defs_length. cbn in defs_length.
      pose proof (nth_error_Some_length selected_at). lia.
    + intros d member. destruct (checked d member) as [lambda [rec _]].
      exact (conj lambda rec).
  - apply Forall_forall. intros d member. exact (proj2 (proj2 (checked d member))).
Qed.

Theorem gen_elim_term_wf_fixpoint {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind u s defs :
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
  indices_without_lets mib = true ->
  mib.(ind_finite) = Finite ->
  forallb (fun component => negb (eta_record component)) mib.(ind_bodies) = true ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  P.gen_elim_term mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
  wf_fixpoint Σ defs = true.
Proof.
  intros lookup count parameters indices finite eta completed generated.
  exact (proj1 (gen_elim_term_fixpoint_sorts Σ mib ind u s defs
    lookup count parameters indices finite eta completed generated)).
Qed.

End FixpointWellformed.

(** * Shared layout of successful type and body generation *)
(** * 4. Shared layout of successful generation *)
Module GenerationLayout.

(** Assemble the shared telescope of uniform parameters, motives, and methods. *)
Definition body_outer kn u mib s uniform nonuniform ctors :=
  ctors ++ P.make_pred_context kn u mib s uniform nonuniform ++ uniform.

(** Generate the local return telescope type and sort for each component. *)
Definition body_return_types kn u mib s uniform nonuniform ctors :=
  map_option_out (mapi (fun i component =>
    P.make_return_type kn u i component s uniform nonuniform
      #|mib.(ind_bodies)| #|ctors| (body_outer kn u mib s uniform nonuniform ctors))
    mib.(ind_bodies)).

(** Place the local return context under the mutual fixpoint binders. *)
Definition body_component_context kn u mib (s : sort) uniform nonuniform (ctors : context) i component :=
  lift_context #|mib.(ind_bodies)| #|body_outer kn u mib s uniform nonuniform ctors|
    (P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|)).

(** Expose the construction of the mutual fixpoint from its method context and return types. *)
Definition body_definitions kn u mib s uniform nonuniform ctors types :=
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let shared := lift_context #|mib.(ind_bodies)| 0 outer in
  let full_types := map (fun ty => close_prods outer ty.2 ty.1) types in
  map_option_out (mapi (fun i component =>
    match nth_error full_types i with
    | None => None
    | Some ty =>
      let ctx := body_component_context kn u mib s uniform nonuniform ctors i component in
      match P.make_case kn u mib s i component uniform nonuniform #|ctors| shared
        (ctx ++ shared ++ generated_fix_context s full_types) with
      | None => None
      | Some value => Some
        {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
           dtype := ty.1; dsort := ty.2;
           dbody := (close_lambdas shared (close_lambdas ctx value)).(annotated_value);
           rarg := context_assumptions outer + ((mib.(ind_npars) - count_uniform_parameters kn mib)
             + #|context_arguments component.(ind_indices) 0|) |}
      end
    end) mib.(ind_bodies)).

(** Record the intermediate contexts and definitions shared by a generated type and body. *)
Record body_generation_layout mib ind u s ty body := {
  layout_component : one_inductive_body;
  layout_selected : nth_error mib.(ind_bodies) ind.(inductive_ind) = Some layout_component;
  layout_uniform : context;
  layout_nonuniform : context;
  layout_split : get_params_sep
    (count_uniform_parameters ind.(inductive_mind) mib) mib u =
    (layout_uniform, layout_nonuniform);
  layout_ctors : context;
  layout_methods : P.make_ctor_context ind.(inductive_mind) u mib s layout_uniform layout_nonuniform
    (P.make_pred_context ind.(inductive_mind) u mib s layout_uniform layout_nonuniform)
    (P.constructors mib) 0 [] = Some layout_ctors;
  layout_types : list (term * sort);
  layout_returns : body_return_types ind.(inductive_mind) u mib s layout_uniform layout_nonuniform
    layout_ctors = Some layout_types;
  layout_defs : mfixpoint;
  layout_definitions : body_definitions ind.(inductive_mind) u mib s layout_uniform layout_nonuniform
    layout_ctors layout_types = Some layout_defs;
  layout_result : term * sort;
  layout_result_at : nth_error layout_types ind.(inductive_ind) = Some layout_result;
  layout_return : P.make_return_type ind.(inductive_mind) u ind.(inductive_ind) layout_component s
    layout_uniform layout_nonuniform #|mib.(ind_bodies)| #|layout_ctors|
    (body_outer ind.(inductive_mind) u mib s layout_uniform layout_nonuniform layout_ctors) =
    Some layout_result;
  layout_type : ty = (close_prods
    (body_outer ind.(inductive_mind) u mib s layout_uniform layout_nonuniform layout_ctors)
    layout_result.2 layout_result.1).1;
  layout_body : body = tFix layout_defs ind.(inductive_ind)
}.

(** Recover the shared layout from successful type and body generation. *)
Lemma gen_elim_body_layout mib ind u s ty body :
  P.gen_elim_type mib ind u s = Some ty ->
  P.gen_elim_term mib ind u s = Some body ->
  body_generation_layout mib ind u s ty body.
Proof.
  intros annotated_type generated_body.
  rewrite P.gen_elim_type_equation in annotated_type. unfold P.make_shared_context in annotated_type.
  unfold P.gen_elim_term in generated_body.
  rewrite P.gen_elim_block_equation in generated_body. unfold P.make_shared_context, P.make_body_context in generated_body.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected;
    [|discriminate].
  destruct (get_params_sep _ mib u) as [uniform nonuniform] eqn:split.
  destruct (P.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|] eqn:methods;
    [|discriminate].
  fold (body_outer ind.(inductive_mind) u mib s uniform nonuniform ctors) in generated_body.
  fold (body_return_types ind.(inductive_mind) u mib s uniform nonuniform ctors) in generated_body.
  destruct (body_return_types ind.(inductive_mind) u mib s uniform nonuniform ctors)
    as [types|] eqn:returns; [|discriminate].
  change (match body_definitions ind.(inductive_mind) u mib s uniform nonuniform ctors types with
    | Some defs => Some (tFix defs ind.(inductive_ind)) | None => None end = Some body)
    in generated_body.
  destruct (body_definitions ind.(inductive_mind) u mib s uniform nonuniform ctors types)
    as [defs|] eqn:definitions; [|discriminate].
  destruct (nth_error types ind.(inductive_ind)) as [result|] eqn:result_at.
  2: { pose proof (sequence_options_spec _ _ returns) as [size _].
       rw mapi_length in size. apply nth_error_None in result_at.
       pose proof (nth_error_Some_length selected). lia. }
  cbn beta iota zeta in generated_body.
  injection generated_body as <-.
  pose proof (sequence_options_spec _ _ returns) as [_ entries].
  specialize (entries ind.(inductive_ind)). rw nth_error_mapi selected result_at in entries.
  cbn [option_map] in entries. injection entries as returned.
  rw make_pred_context_length in annotated_type.
  rw returned in annotated_type. injection annotated_type as <-.
  refine {| layout_component := component; layout_selected := selected;
    layout_uniform := uniform; layout_nonuniform := nonuniform; layout_split := split;
    layout_ctors := ctors; layout_methods := methods; layout_types := types;
    layout_returns := returns; layout_defs := defs; layout_definitions := definitions;
    layout_result := result; layout_result_at := result_at; layout_return := returned |}; reflexivity.
Qed.

(** Successful generation produces one return type and one definition per
    component of the mutual inductive block. *)
Lemma return_types_length kn u mib s uniform nonuniform ctors types :
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  #|types| = #|mib.(ind_bodies)|.
Proof.
  intro generated.
  destruct (sequence_options_spec _ _ generated) as [count _].
  now rw mapi_length in count.
Qed.

(** The generated block contains one fixpoint per mutual component. *)
Lemma definitions_length kn u mib s uniform nonuniform ctors types defs :
  body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  #|defs| = #|mib.(ind_bodies)|.
Proof.
  intro generated.
  destruct (sequence_options_spec _ _ generated) as [count _].
  now rw mapi_length in count.
Qed.

(** A successful layout records one return type per component. *)
Lemma layout_type_count mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body) :
  #|layout_types _ _ _ _ _ _ layout| = #|mib.(ind_bodies)|.
Proof.
  exact (return_types_length _ _ _ _ _ _ _ _ (layout_returns _ _ _ _ _ _ layout)).
Qed.

(** A successful layout records one fixpoint definition per component. *)
Lemma layout_definition_count mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body) :
  #|layout_defs _ _ _ _ _ _ layout| = #|mib.(ind_bodies)|.
Proof.
  exact (definitions_length _ _ _ _ _ _ _ _ _ (layout_definitions _ _ _ _ _ _ layout)).
Qed.

End GenerationLayout.
Import GenerationLayout.

(** * Typing motives and return telescopes *)

(** A motive telescope quantifies the non-uniform parameters, indices and
    scrutinee. Once its source context and saturated inductive are typed,
    closing the target sort gives exactly the generated motive type. *)
(** * 5. Typing the generated eliminator type *)
Module Export MotiveTyping.
(** Motive telescopes and their canonical applications. *)

Local Lemma make_type_pred_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ kn u i component s uniform nonuniform extra :
  let indices := P.get_indices u component in
  let Δ := PCUICEnvironment.lift_context extra #|nonuniform| indices ++
    PCUICEnvironment.lift_context extra 0 nonuniform ++ Γ in
  wf Σ ->
  wf_sort Σ s ->
  wf_local Σ Δ ->
  typing Σ Δ (P.make_ind kn u i uniform nonuniform indices extra)
    (tSort (subst_instance_sort u component.(ind_sort))) ->
  isSortRel (subst_instance_sort u component.(ind_sort)) component.(ind_relevance) ->
  typing Σ Γ (P.make_type_pred kn u i component s uniform nonuniform extra).1
    (tSort (P.make_type_pred kn u i component s uniform nonuniform extra).2).
Proof.
  intros indices Δ wfΣ sorted local head relevance.
  unfold P.make_type_pred. apply close_prods_typing; [exact wfΣ|].
  apply type_Sort; [|exact sorted]. apply wf_local_c_of_wf_local.
  cbn [app]. rw -app_assoc.
  change (wf_local Σ
    (vass (mkBindAnn nAnon component.(ind_relevance))
      (subst_instance_sort u component.(ind_sort))
      (P.make_ind kn u i uniform nonuniform indices extra) :: Δ)).
  constructor; [exact local|].
  split; [exact tt|].
  exists (subst_instance_sort u component.(ind_sort)).
  split; [exact head|]. constructor. split; [reflexivity|exact relevance].
Qed.


(** Commute lifting with the canonical inductive application. *)
Local Lemma make_ind_lift kn u i uniform nonuniform indices extra :
  lift extra (#|indices| + #|nonuniform|)
    (P.make_ind kn u i uniform nonuniform indices 0) =
  P.make_ind kn u i uniform nonuniform indices extra.
Proof.
  unfold P.make_ind. cbn [lift]. rw !map_app.
  rw (lift_context_arguments_above uniform (0 + #|nonuniform| + #|indices|) extra (#|indices| +
    #|nonuniform|) ltac:(lia)).
  rw !lift_context_arguments_below; try lia.
  f_equal. f_equal. f_equal. lia.
Qed.

(** Type the inductive application to its canonical parameter and index variables. *)
Local Lemma make_ind_self {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn mib i component u uniform nonuniform :
  wf Σ -> declared_inductive Σ (mkInd kn i) mib component ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  typing Σ (P.get_indices u component ++ nonuniform ++ uniform)
    (P.make_ind kn u i uniform nonuniform (P.get_indices u component) 0)
    (tSort (subst_instance_sort u component.(ind_sort))).
Proof.
  intros wfΣ declared instance partition.
  pose proof (conv_boundary_ind_telescope (wfΣ := wfΣ)
    (Γ := []) (u := u) localenv_nil declared instance).1 as local.
  rw app_context_nil_l in local.
  assert (telescope : ind_telescope mib component u =
    P.get_indices u component ++ nonuniform ++ uniform).
  { unfold ind_telescope, P.get_indices. unfold app_context.
    change (map (subst_instance u) (component.(ind_indices) ++ mib.(ind_params)) =
      subst_instance u component.(ind_indices) ++ nonuniform ++ uniform).
    rw map_app. change
      (subst_instance u component.(ind_indices) ++ subst_instance u mib.(ind_params) =
       subst_instance u component.(ind_indices) ++ nonuniform ++ uniform).
    now rw partition. }
  unfold P.make_ind. eapply type_Ind; [now rw -telescope|exact declared|exact instance|].
  rw !context_arguments_extended.
  cbn [Nat.add]. rw -telescope.
  replace (to_extended_list_k uniform (#|nonuniform| + #|P.get_indices u component|) ++
    to_extended_list_k nonuniform #|P.get_indices u component| ++
    to_extended_list_k (P.get_indices u component) 0)
    with (to_extended_list (ind_telescope mib component u)).
  - pose proof (ctx_inst_closed_self (wfΣ := wfΣ) (Γ := []) local localenv_nil) as walk.
    now rw app_context_nil_l in walk.
  - unfold to_extended_list. rw telescope !to_extended_list_k_app_ctx.
    now rw !Nat.add_0_r app_assoc.
Qed.

(** Insert any well-formed context between the uniform and non-uniform
    parameters. Motives, methods and recursive definitions all use this form. *)
Lemma make_ind_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn mib i component u uniform nonuniform extra :
  wf Σ -> declared_inductive Σ (mkInd kn i) mib component ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  wf_local Σ (extra ++ uniform) ->
  typing Σ (PCUICEnvironment.lift_context #|extra| #|nonuniform| (P.get_indices u component) ++
    PCUICEnvironment.lift_context #|extra| 0 nonuniform ++ extra ++ uniform)
    (P.make_ind kn u i uniform nonuniform (P.get_indices u component) #|extra|)
    (tSort (subst_instance_sort u component.(ind_sort))).
Proof.
  intros wfΣ declared instance partition local.
  pose proof (make_ind_self Σ kn mib i component u uniform nonuniform
    wfΣ declared instance partition) as head.
  rw app_assoc in head.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := uniform)
    (Γ' := P.get_indices u component ++ nonuniform) (Γ'' := extra) local head) as typed.
  rw length_app make_ind_lift in typed.
  cbn [lift] in typed.

  unfold app_context in typed. rw lift_context_app in typed.
  cbn [Nat.add] in typed. rw -!app_assoc Nat.add_0_r in typed. exact typed.
Qed.

(** The non-uniform parameters, indices and scrutinee form a typed context. *)
Lemma make_return_context_wf {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn mib i component u uniform nonuniform extra :
  wf Σ -> declared_inductive Σ (mkInd kn i) mib component ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  wf_local Σ (extra ++ uniform) ->
  wf_local Σ (P.make_return_context kn u i component uniform nonuniform #|extra| ++
    extra ++ uniform).
Proof.
  intros wfΣ declared instance partition local.
  pose proof (make_ind_typing Σ kn mib i component u uniform nonuniform extra
    wfΣ declared instance partition local) as head.
  unfold P.make_return_context. cbn [app]. rw -!app_assoc.
  constructor; [exact (typing_wf_local head)|].
  split; [exact tt|]. exists (subst_instance_sort u component.(ind_sort)).
  split; [exact head|]. constructor. split; [reflexivity|].
  apply relevance_subst.
  exact (ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) declared).2).
Qed.

(** The sort of a product telescope determines its relevance. *)
Lemma it_sort_of_prod_relevance ctx s :
  relevance_of_sort (it_sort_of_prod ctx s) = relevance_of_sort s.
Proof.
  induction ctx as [|[na [b|] A sd] ctx ih] in s |- *; cbn;
    try reflexivity; rw ih; [reflexivity|].
  destruct s, sd; reflexivity.
Qed.

(** Type the generated motive declaration. *)
Lemma make_type_pred_decl {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn mib i component u s uniform nonuniform extra :
  wf Σ -> declared_inductive Σ (mkInd kn i) mib component ->
  consistent_instance_ext Σ mib.(ind_universes) u -> wf_sort Σ s ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  wf_local Σ (extra ++ uniform) ->
  let ty := P.make_type_pred kn u i component s uniform nonuniform #|extra| in
  on_local_decl (lift_typing typing Σ) (extra ++ uniform)
    (vass (mkBindAnn (nNamed "P") Relevant) ty.2 ty.1).
Proof.
  intros wfΣ declared instance sorted partition local ty.
  pose proof (make_ind_typing Σ kn mib i component u uniform nonuniform extra
    wfΣ declared instance partition local) as head.
  assert (typed : typing Σ (extra ++ uniform) ty.1 (tSort ty.2)).
  { eapply make_type_pred_typing; try eassumption.
    - exact (typing_wf_local head).
    - apply relevance_subst.
      exact (ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) declared).2). }
  split; [exact tt|]. exists ty.2. split; [exact typed|].
  constructor. split; [reflexivity|]. unfold ty, P.make_type_pred, close_prods.
  cbn [snd binder_relevance]. rw it_sort_of_prod_relevance.
  destruct s; reflexivity.
Qed.

(** Build declarations in source order, with each new declaration checked
    in the context of its predecessors. The conclusion uses context order. *)
Lemma wf_local_rev_mapi {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) {A : Type} (xs : list A) (f : nat -> A -> context_decl) Γ :
  wf_local Σ Γ ->
  (forall i x extra, nth_error xs i = Some x -> #|extra| = i ->
    wf_local Σ (extra ++ Γ) ->
    on_local_decl (lift_typing typing Σ) (extra ++ Γ) (f i x)) ->
  wf_local Σ (List.rev (mapi f xs) ++ Γ).
Proof.
  intros local step.
  assert (build : forall ys start extra,
    (forall i x, nth_error ys i = Some x -> nth_error xs (start + i) = Some x) ->
    #|extra| = start -> wf_local Σ (extra ++ Γ) ->
    wf_local Σ (List.rev (mapi_rec f ys start) ++ extra ++ Γ)).
  { intros ys. induction ys as [|x ys ih]; intros start extra selected count wfextra.
    - exact wfextra.
    - cbn [mapi_rec List.rev]. rw -app_assoc. cbn [app].
      change (wf_local Σ (List.rev (mapi_rec f ys (S start)) ++ (f start x :: extra) ++ Γ)).
      apply ih.
      + intros i y found. replace (S start + i) with (start + S i) by lia.
        apply selected. exact found.
      + cbn. lia.
      + assert (found : nth_error xs start = Some x).
        { specialize (selected 0 x eq_refl). now rw Nat.add_0_r in selected. }
        pose proof (step start x extra found count wfextra) as typed.
        destruct (f start x) as [na [b|] ty sd]; constructor; assumption. }
  exact (build xs 0 [] (fun i x h => h) eq_refl local).
Qed.

(** Generated motive telescopes have a sort conclusion and canonical product
    annotations, so decomposition recovers the original telescope exactly. *)
Lemma decompose_closed_sort ctx s r :
  decompose_prod_decls (it_mkProd_or_LetIn ctx r (tSort s))
    (it_sort_of_prod ctx r) = (ctx, tSort s, r).
Proof.
  induction ctx using rev_ind; [reflexivity|].
  rw it_mkProd_or_LetIn_app it_sort_of_prod_app.
  destruct x as [na [b|] A sd]; cbn [it_mkProd_or_LetIn it_sort_of_prod
    fold_left mkProd_or_LetIn sort_of_prod_or_LetIn decl_body decl_name decl_sort decl_type fst snd
    decompose_prod_decls]; rw IHctx; reflexivity.
Qed.

(** Argument instantiation inspects declaration types and definitions, not
    names or cached sorts. This transport handles the named return binder and
    the anonymous binder of its motive without changing either generator. *)
Definition same_telescope_types (Δ Δ' : context) :=
  All2 (fun d d' => (d.(decl_body) = d'.(decl_body)) ×
    (d.(decl_type) = d'.(decl_type))) Δ Δ'.

(** Substitution preserves agreement of telescope types. *)
Local Lemma same_telescope_types_subst values k Δ Δ' :
  same_telescope_types Δ Δ' ->
  same_telescope_types (subst_telescope values k Δ) (subst_telescope values k Δ').
Proof.
  intro same. induction same in k |- *; [constructor|].
  rw !subst_telescope_cons. constructor; [|apply IHsame].
  destruct r as [body ty]. cbn [map_decl decl_body decl_type]. now rw body ty.
Qed.

(** Transfer a typed argument list between telescopes with the same types. *)
Lemma ctx_inst_same_types {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ args Δ Δ' :
  ctx_inst (typing Σ) Γ args Δ -> same_telescope_types Δ Δ' ->
  ctx_inst (typing Σ) Γ args Δ'.
Proof.
  intros walk. induction walk in Δ' |- *; intro same; depelim same.
  - constructor.
  - destruct y as [na' [b'|] A' sd']; match goal with h : (_ × _) |- _ => destruct h as [body ty] end;
    cbn in body, ty;
      [discriminate|]. subst A'. constructor; [assumption|].
    apply IHwalk. now apply same_telescope_types_subst.
  - destruct y as [na' [b'|] A' sd']; match goal with h : (_ × _) |- _ => destruct h as [body ty] end;
    cbn in body, ty;
      [|discriminate]. injection body as <-. subst A'. constructor.
    apply IHwalk. now apply same_telescope_types_subst.
Qed.

(** Combine two context lifts at the same cutoff. *)
Lemma lift_context_add_same_cutoff n m k ctx :
  lift_context n k (lift_context m k ctx) = lift_context (n + m) k ctx.
Proof.
  rw !lift_context_alt mapi_compose. apply mapi_ext. intros i d.
  rw /lift_decl compose_map_decl. apply map_decl_ext. intro t.
  rw mapi_length. rw simpl_lift; try lia. reflexivity.
Qed.

(** Lifting local variables preserves the sort of a product telescope. *)
Lemma it_sort_of_prod_lift n k ctx r :
  it_sort_of_prod (lift_context n k ctx) r = it_sort_of_prod ctx r.
Proof.
  induction ctx as [|[na [b|] A sd] ctx ih] in r |- *; try reflexivity;
    rw lift_context_snoc; cbn [it_sort_of_prod fold_left sort_of_prod_or_LetIn
      lift_decl map_decl decl_body decl_sort]; apply ih.
Qed.

(** Form the non-uniform parameters, lifted indices, and named scrutinee. *)
Definition eliminator_argument_context kn u i component uniform nonuniform extra name :=
  vass (mkBindAnn name component.(ind_relevance)) (subst_instance_sort u component.(ind_sort))
    (P.make_ind kn u i uniform nonuniform (P.get_indices u component) extra) ::
    PCUICEnvironment.lift_context extra #|nonuniform| (P.get_indices u component) ++
    PCUICEnvironment.lift_context extra 0 nonuniform.

(** Account for extra binders between parameters and indices. *)
Local Lemma make_ind_lift_extra kn u i uniform nonuniform indices extra n :
  lift n (#|indices| + #|nonuniform|)
    (P.make_ind kn u i uniform nonuniform indices extra) =
  P.make_ind kn u i uniform nonuniform indices (n + extra).
Proof.
  unfold P.make_ind. cbn [lift]. rw !map_app.
  rw (lift_context_arguments_above uniform (extra + #|nonuniform| + #|indices|)
    n (#|indices| + #|nonuniform|) ltac:(lia)).
  rw !lift_context_arguments_below; try lia.
  f_equal. f_equal. f_equal. lia.
Qed.

(** Lifting the argument context increases its intervening binder count. *)
Lemma eliminator_argument_context_lift kn u i component uniform nonuniform extra name n :
  lift_context n 0 (eliminator_argument_context kn u i component uniform nonuniform extra name) =
  eliminator_argument_context kn u i component uniform nonuniform (n + extra) name.
Proof.
  unfold eliminator_argument_context.
  rw lift_context_snoc lift_context_app
    !lift_context_length !length_app !lift_context_length !Nat.add_0_r
    !lift_context_add_same_cutoff.
  change
    (vass (mkBindAnn name component.(ind_relevance)) (subst_instance_sort u component.(ind_sort))
      (lift n (#|P.get_indices u component| + #|nonuniform|)
        (P.make_ind kn u i uniform nonuniform (P.get_indices u component) extra)) ::
      lift_context (n + extra) #|nonuniform| (P.get_indices u component) ++
      lift_context (n + extra) 0 nonuniform =
    vass (mkBindAnn name component.(ind_relevance)) (subst_instance_sort u component.(ind_sort))
      (P.make_ind kn u i uniform nonuniform (P.get_indices u component) (n + extra)) ::
      lift_context (n + extra) #|nonuniform| (P.get_indices u component) ++
      lift_context (n + extra) 0 nonuniform).
  now rw make_ind_lift_extra.
Qed.

(** Changing the scrutinee binder name preserves telescope types. *)
Lemma eliminator_argument_context_names kn u i component uniform nonuniform extra name name' :
  same_telescope_types
    (eliminator_argument_context kn u i component uniform nonuniform extra name)
    (eliminator_argument_context kn u i component uniform nonuniform extra name').
Proof.
  constructor; [split; reflexivity|]. apply All2_refl. intro d. split; reflexivity.
Qed.


(** List the canonical non-uniform parameters, indices and scrutinee. *)
Lemma eliminator_argument_context_arguments kn u i component uniform nonuniform extra name :
  to_extended_list (eliminator_argument_context kn u i component uniform nonuniform extra name) =
    context_arguments nonuniform (S #|P.get_indices u component|) ++
    context_arguments (P.get_indices u component) 1 ++ [tRel 0].
Proof.
  unfold eliminator_argument_context, to_extended_list.
  rw to_extended_list_k_cons. cbn [vass decl_body].
  rw to_extended_list_k_app_ctx.
  rw -!context_arguments_extended !context_arguments_lift.
  rw (lift_context_length extra #|nonuniform| (P.get_indices u component)).
  replace (#|P.get_indices u component| + 1) with (S #|P.get_indices u component|) by lia.
  now rw app_assoc.
Qed.

(** Commute lifting with motive type generation. *)
Local Lemma make_type_pred_lift kn u i component s uniform nonuniform extra n :
  lift0 n (P.make_type_pred kn u i component s uniform nonuniform extra).1 =
    it_mkProd_or_LetIn
      (eliminator_argument_context kn u i component uniform nonuniform (n + extra) nAnon)
      (Sort.super s) (tSort s).
Proof.
  change (P.make_type_pred kn u i component s uniform nonuniform extra).1 with
    (it_mkProd_or_LetIn
      (eliminator_argument_context kn u i component uniform nonuniform extra nAnon)
      (Sort.super s) (tSort s)).
  rw lift_it_mkProd_or_LetIn eliminator_argument_context_lift. reflexivity.
Qed.

(** Expose the lifted motive telescope and its final sort. *)
Lemma make_type_pred_lift_decompose kn u i component s uniform nonuniform extra n :
  decompose_prod_decls
    (lift0 n (P.make_type_pred kn u i component s uniform nonuniform extra).1)
    (P.make_type_pred kn u i component s uniform nonuniform extra).2 =
  (eliminator_argument_context kn u i component uniform nonuniform (n + extra) nAnon,
    tSort s, Sort.super s).
Proof.
  rw make_type_pred_lift.
  change (P.make_type_pred kn u i component s uniform nonuniform extra).2 with
    (it_sort_of_prod (eliminator_argument_context kn u i component uniform nonuniform extra nAnon)
      (Sort.super s)).
  rw -(it_sort_of_prod_lift n 0) eliminator_argument_context_lift.
  apply decompose_closed_sort.
Qed.

(** Transport an argument spine to a convertible assumption telescope.
    Source lets are permitted; their values are supplied by context_subst. *)
Lemma ctx_inst_convert_assumptions {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ Δ' args :
  wf Σ -> wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, Δ') ->
  conv_ctx_rel (Σ := Σ) Γ Δ Δ' ->
  conv_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ) ->
  assumption_context Δ' -> #|Δ'| = #|args| ->
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  ctx_inst (typing Σ) Γ args (List.rev Δ').
Proof.
  intros wfΣ source target related backwards assumptions size spine.
  pose proof (All_local_env_app_inv source).1 as local.
  pose proof (ctx_inst_context_subst spine) as source_subst.
  pose proof (context_subst_assumption_context Δ' args assumptions size) as target_subst.
  pose proof (ctx_inst_subslet (wfΣ := wfΣ) source spine) as source_typed.
  pose proof (conv_subslet2_of_ctx_rel (wfΣ := wfΣ) Δ Δ' local related source target
    backwards args (ctx_inst_sub spine) (List.rev args) source_subst target_subst source_typed)
    as converted.
  eapply ctx_inst_of_smash; [exact target| |].
  - now rw (context_assumptions_context assumptions) size.
  - rw (observer_smash_assumptions assumptions).
    exact (conv_subslet2_right converted).
Qed.

(** Canonical arguments instantiate a closed context by its unfolded entries. *)
Lemma closed_context_arguments_substitution Δ offset :
  closedn_ctx 0 Δ ->
  context_subst Δ (context_arguments Δ offset)
    (map (lift0 offset) (unfolded_context_entries Δ)).
Proof.
  intro closed.
  pose proof (unfolded_context_substitution_self Δ) as self.
  rw (closed_ctx_lift #|Δ| 0 Δ closed) in self.
  pose proof (context_subst_lift offset self) as shifted.
  rw (closed_ctx_lift offset 0 Δ closed) in shifted.
  unfold to_extended_list in shifted. rw -context_arguments_extended in shifted.
  rw (lift_context_arguments_above Δ 0 offset 0 ltac:(lia)) Nat.add_0_r in shifted.
  exact shifted.
Qed.

(** Remove canonical uniform arguments from a full inductive spine. The
    explicit substitution retains the values of uniform definition binders. *)
Lemma ctx_inst_uniform_prefix_inv {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ uniform suffix args offset :
  closedn_ctx 0 uniform ->
  firstn (context_assumptions uniform) args = context_arguments uniform offset ->
  ctx_inst (typing Σ) Γ args (List.rev (suffix ++ uniform)) ->
  ctx_inst (typing Σ) Γ (skipn (context_assumptions uniform) args)
    (List.rev (subst_context (map (lift0 offset) (unfolded_context_entries uniform)) 0 suffix)).
Proof.
  intros closed parameters spine.
  rw List.rev_app_distr in spine.
  destruct (ctx_inst_app_inv spine) as [prefix rest].
  pose proof (ctx_inst_context_subst prefix) as prefix_subst.
  set (sub := ctx_inst_sub prefix) in *. clearbody sub. clear prefix.
  rw context_assumptions_rev parameters in prefix_subst.
  pose proof (context_subst_fun prefix_subst
    (closed_context_arguments_substitution uniform offset closed)) as values.
  rw values context_assumptions_rev subst_telescope_subst_context in rest.
  exact rest.
Qed.

(** Extend a typed argument list with the final assumption argument. *)
Lemma ctx_inst_append_assumption {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ args Δ
    (spine : ctx_inst (typing Σ) Γ args (List.rev Δ)) na s T value :
  typing Σ Γ value (subst0 (ctx_inst_sub spine) T) ->
  ctx_inst (typing Σ) Γ (args ++ [value]) (List.rev (vass na s T :: Δ)).
Proof.
  intro typed. cbn [List.rev]. apply (PCUICCaseInstantiation.ctx_inst_app spine).
  cbn [subst_telescope mapi mapi_rec map_decl]. constructor; [exact typed|constructor].
Qed.

(** Substituting outer variables preserves the local canonical arguments. *)
Lemma subst_context_arguments_outer values ctx offset :
  map (subst0 values) (context_arguments ctx (#|values| + offset)) =
    context_arguments ctx offset.
Proof.
  rw -(lift_context_arguments_above ctx offset #|values| 0 ltac:(lia)) map_map.
  apply map_subst_lift_id.
Qed.

(** Instantiate the canonical inductive spine using a typed substitution. *)
Local Lemma make_ind_spine_substitution {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ kn u i uniform nonuniform indices extra args
    (spine : ctx_inst (typing Σ) Γ args
      (List.rev (PCUICEnvironment.lift_context extra 0 (indices ++ nonuniform)))) :
  subst0 (ctx_inst_sub spine) (P.make_ind kn u i uniform nonuniform indices extra) =
    tInd (mkInd kn i) u (context_arguments uniform extra ++ args).
Proof.
  pose proof (ctx_inst_subst_length spine) as size.
  pose proof (context_subst_subst_to_extended_list_k (ctx_inst_context_subst spine)) as arguments.
  set (values := ctx_inst_sub spine) in *. clearbody values. clear spine.
  rw List.length_rev lift_context_length length_app in size.
  rw -context_arguments_extended context_arguments_lift in arguments.
  rw context_arguments_extended to_extended_list_k_app_ctx Nat.add_0_r
    -!context_arguments_extended map_app in arguments.
  unfold P.make_ind. cbn [subst]. rw !map_app.
  replace (extra + #|nonuniform| + #|indices|) with (#|values| + extra) by lia.
  rw subst_context_arguments_outer arguments. reflexivity.
Qed.

(** Type the arguments of the generated motive application. *)
Lemma eliminator_argument_spine {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ kn u i component uniform nonuniform
    extra name args value :
  ctx_inst (typing Σ) Γ args
    (List.rev (PCUICEnvironment.lift_context extra 0 (P.get_indices u component ++ nonuniform))) ->
  typing Σ Γ value
    (tInd (mkInd kn i) u (context_arguments uniform extra ++ args)) ->
  ctx_inst (typing Σ) Γ (args ++ [value])
    (List.rev (eliminator_argument_context kn u i component uniform nonuniform extra name)).
Proof.
  intros spine typed. unfold eliminator_argument_context.
  assert (tail : PCUICEnvironment.lift_context extra #|nonuniform| (P.get_indices u component) ++
    PCUICEnvironment.lift_context extra 0 nonuniform =
    PCUICEnvironment.lift_context extra 0 (P.get_indices u component ++ nonuniform)).
  { rw lift_context_app Nat.add_0_r. reflexivity. }
  rw tail. apply (ctx_inst_append_assumption Σ Γ args _ spine).
  now rw make_ind_spine_substitution.
Qed.

(** Motive application under an arbitrary prefix of fields, hypotheses,
    and earlier methods. The argument-spine obligation is independent of
    whether the final argument is a recursive field or a constructor. *)
Lemma apply_motive_typing_in_context {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn u mib s uniform nonuniform
    prefix suffix i component args out :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Γ := prefix ++ preds ++ suffix in
  let Ξ := eliminator_argument_context kn u i component uniform nonuniform
    (#|prefix| + #|mib.(ind_bodies)|) nAnon in
  wf Σ -> nth_error mib.(ind_bodies) i = Some component -> wf_local Σ Γ ->
  ctx_inst (typing Σ) Γ args (List.rev Ξ) ->
  apply_rel Γ (#|prefix| + (#|mib.(ind_bodies)| - S i)) args = Some out ->
  typing Σ Γ out.(annotated_value) (tSort s).
Proof.
  intros preds Γ Ξ wfΣ selected local arguments generated.
  set (position := #|prefix| + (#|mib.(ind_bodies)| - S i)) in *.
  set (ty := P.make_type_pred kn u i component s uniform nonuniform i).
  set (d := vass (mkBindAnn (nNamed "P") Relevant) ty.2 ty.1).
  assert (found : nth_error Γ position = Some d).
  { unfold Γ, position. rw (nth_error_app_ge prefix (preds ++ suffix)
      (#|prefix| + (#|mib.(ind_bodies)| - S i)) ltac:(lia)).
    replace (#|prefix| + (#|mib.(ind_bodies)| - S i) - #|prefix|)
      with (#|mib.(ind_bodies)| - S i) by lia.
    apply nth_error_app_left. exact (make_pred_context_nth _ _ _ _ _ _ _ _ selected). }
  assert (offset : S position + i = #|prefix| + #|mib.(ind_bodies)|).
  { pose proof (nth_error_Some_length selected). unfold position. lia. }
  assert (canonical : lift0 (S position) d.(decl_type) =
    it_mkProd_or_LetIn Ξ (Sort.super s) (tSort s)).
  { pose proof (make_type_pred_lift kn u i component s uniform nonuniform i (S position)) as lifted.
    now rw offset in lifted. }
  assert (decomposed : decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) =
    (Ξ, tSort s, Sort.super s)).
  { pose proof (make_type_pred_lift_decompose kn u i component s uniform nonuniform i (S position)) as lifted.
    now rw offset in lifted. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) (type_Rel Σ Γ position d local found))
    as [r sorted].
  rw canonical in sorted. eapply apply_rel_sort_typing; eassumption.
Qed.

(** Apply a typed motive to its parameter, index and scrutinee arguments. *)
Lemma apply_motive_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn u mib s uniform nonuniform
    prefix i component args out :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Γ := prefix ++ preds ++ uniform in
  let Ξ := eliminator_argument_context kn u i component uniform nonuniform
    (#|prefix| + #|mib.(ind_bodies)|) nAnon in
  wf Σ -> nth_error mib.(ind_bodies) i = Some component -> wf_local Σ Γ ->
  ctx_inst (typing Σ) Γ args (List.rev Ξ) ->
  apply_rel Γ (#|prefix| + (#|mib.(ind_bodies)| - S i)) args = Some out ->
  typing Σ Γ out.(annotated_value) (tSort s).
Proof. exact (apply_motive_typing_in_context Σ kn u mib s uniform nonuniform
  prefix uniform i component args out). Qed.

(** Applying a motive to its own non-uniform parameters, indices and
    scrutinee is a self-instantiation of its telescope. This result needs
    only the well-formed enclosing context, not method-generation evidence. *)
Lemma apply_return_motive_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn u mib s uniform nonuniform ctors
    i component out :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Δ := P.make_return_context kn u i component uniform nonuniform (#|preds| + #|ctors|) in
  let Γ := Δ ++ ctors ++ preds ++ uniform in
  wf Σ -> nth_error mib.(ind_bodies) i = Some component -> wf_local Σ Γ ->
  apply_rel Γ (#|Δ| + #|ctors| + (#|mib.(ind_bodies)| - S i))
    (to_extended_list Δ) = Some out ->
  typing Σ Γ out.(annotated_value) (tSort s).
Proof.
  intros preds Δ Γ wfΣ selected local generated.
  set (Ξ := eliminator_argument_context kn u i component uniform nonuniform
    (#|Δ| + #|ctors| + #|mib.(ind_bodies)|) nAnon).
  assert (arguments : ctx_inst (typing Σ) Γ (to_extended_list Δ) (List.rev Ξ)).
  { pose proof (ctx_inst_self (wfΣ := wfΣ) (Γ := ctors ++ preds ++ uniform) (Δ := Δ) local) as self.
    eapply ctx_inst_same_types; [exact self|].
    apply All2_rev.
    change (same_telescope_types (lift_context #|Δ| 0
      (eliminator_argument_context kn u i component uniform nonuniform (#|preds| + #|ctors|) (nNamed "x"))) Ξ).
    rw eliminator_argument_context_lift. unfold Ξ.
    unfold preds. rw make_pred_context_length.
    replace (#|Δ| + (#|mib.(ind_bodies)| + #|ctors|))
      with (#|Δ| + #|ctors| + #|mib.(ind_bodies)|) by lia.
    apply eliminator_argument_context_names. }
  pose proof (apply_motive_typing Σ kn u mib s uniform nonuniform
    (Δ ++ ctors) i component (to_extended_list Δ) out) as apply_motive.
  cbn beta zeta in apply_motive.
  rw length_app -app_assoc in apply_motive.
  exact (apply_motive wfΣ selected local arguments generated).
Qed.

(** * Embedding source fields among induction hypotheses *)

End MotiveTyping.

(** Original field variables retain their recorded positions; variables
    outside that prefix move past the complete generated field context. *)

Module Export FieldRenaming.
(** Embedding constructor fields around induction hypotheses. *)

(** Relocate constructor field indices and shift references to the ambient context. *)
Definition field_renaming (positions : list nat) (depth : nat) : nat -> nat :=
  subst_consn positions (Nat.add depth).

(** Extend field relocation when introducing a source field. *)
Lemma field_renaming_add_field positions depth i :
  field_renaming (0 :: map S positions) (S depth) i =
    match i with 0 => 0 | S j => S (field_renaming positions depth j) end.
Proof.
  destruct i as [|i]; [reflexivity|].
  unfold field_renaming, subst_consn. cbn [nth_error length].
  rw nth_error_map length_map.
  destruct (nth_error positions i); reflexivity.
Qed.

(** Shift field relocation when introducing an induction hypothesis. *)
Lemma field_renaming_add_hypothesis positions depth i :
  field_renaming (map S positions) (S depth) i = S (field_renaming positions depth i).
Proof.
  unfold field_renaming, subst_consn. rw nth_error_map length_map.
  destruct (nth_error positions i); reflexivity.
Qed.

(** Express field relocation as a renaming. *)
Lemma relocate_fields_rename positions depth t :
  P.relocate_fields positions depth t = rename (field_renaming positions depth) t.
Proof.
  unfold P.relocate_fields. rw subst0_inst lift_rename !rename_inst inst_assoc.
  apply inst_ext. intro i.
  unfold subst_compose, ren, lift_renaming.
  destruct (Nat.leb_spec #|positions| i) as [above|below]; cbn [inst].
  - rw (subst_consn_ge (l := map tRel positions) (i := depth + i) (σ := ids) ltac:(rw length_map; lia)).
    unfold field_renaming. rw (subst_consn_ge (l := positions) (i := i) (σ := Nat.add depth) above).
    rw length_map. change (tRel (depth + i - #|positions|) = tRel (depth + (i - #|positions|))).
    f_equal. lia.
  - unfold field_renaming, subst_consn. rw nth_error_map length_map.
    destruct (nth_error positions i) as [position|] eqn:found; [reflexivity|].
    apply nth_error_None in found. lia.
Qed.

(** The structural typing step used when hypotheses are inserted among
    constructor fields. Both the subject and its dependent type travel along
    the same field embedding. *)
Lemma relocate_fields_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ positions depth t A :
  wf Σ -> wf_local Σ Δ ->
  renaming_closed Γ Δ (field_renaming positions depth) ->
  typing Σ Γ t A ->
  typing Σ Δ (P.relocate_fields positions depth t) (P.relocate_fields positions depth A).
Proof.
  intros wfΣ local embedding typed. rw !relocate_fields_rename.
  exact (typing_rename (wfΣ := wfΣ) local embedding typed).
Qed.

(** Extending both contexts by the next source field preserves the field
    embedding. The declaration may be an assumption or a local definition. *)
Local Lemma field_embedding_add_decl {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ Δ positions depth d :
  renaming xpredT Σ Γ Δ (field_renaming positions depth) ->
  wf_local Σ (map_decl (P.relocate_fields positions depth) d :: Δ) ->
  renaming xpredT Σ (d :: Γ)
    (map_decl (P.relocate_fields positions depth) d :: Δ)
    (field_renaming (0 :: map S positions) (S depth)).
Proof.
  assert (mapped : map_decl (P.relocate_fields positions depth) d =
    map_decl (rename (field_renaming positions depth)) d).
  { apply map_decl_ext. intro t. apply relocate_fields_rename. }
  rw mapped. intros embedding local.
  assert (extended : renaming (shiftnP 1 xpredT) Σ (d :: Γ)
    (map_decl (rename (field_renaming positions depth)) d :: Δ)
    (shiftn 1 (field_renaming positions depth))).
  { destruct d as [na [b|] A sd].
    - exact (renaming_vdef xpredT Σ Γ Δ na sd b A _ local embedding).
    - exact (renaming_vass xpredT Σ Γ Δ na sd A _ local embedding). }
  split; [exact local|]. eapply urenaming_ext; [| |exact extended.2].
  - intro i. unfold shiftnP. now rw orb_true_r.
  - intro i. rw field_renaming_add_field. destruct i; [reflexivity|]. now rw shiftn_1_S.
Qed.

(** A fresh target declaration shifts every image of an existing embedding.
    Its own type need not occur in the source context. *)
Local Lemma urenaming_insert_target {cf : checker_flags} {gc : GuardChecker}
    P Γ Δ f d :
  urenaming P Γ Δ f -> urenaming P Γ (d :: Δ) (fun i => S (f i)).
Proof.
  intros embedding i decl enabled found.
  destruct (embedding i decl enabled found) as [entry [located [names [types bodies]]]].
  exists entry. split; [exact located|]. split; [exact names|]. split.
  - transitivity (rename S (rename (f ∘ rshiftk (S i)) decl.(decl_type))).
    + rw rename_compose. reflexivity.
    + rw types rename_compose. apply rename_ext. intro j. reflexivity.
  - destruct decl.(decl_body) as [value|]; cbn in bodies |- *; [|constructor].
    destruct entry.(decl_body) as [value'|]; cbn in bodies |- *; [|discriminate].
    injection bodies as bodies. f_equal.
    transitivity (rename S (rename (f ∘ rshiftk (S i)) value)).
    + rw rename_compose. reflexivity.
    + rw bodies rename_compose. apply rename_ext. intro j. reflexivity.
Qed.

(** Extend the typed field embedding with an induction hypothesis. *)
Local Lemma field_embedding_add_hypothesis {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ Δ positions depth d :
  renaming xpredT Σ Γ Δ (field_renaming positions depth) ->
  wf_local Σ (d :: Δ) ->
  renaming xpredT Σ Γ (d :: Δ) (field_renaming (map S positions) (S depth)).
Proof.
  intros embedding local. split; [exact local|].
  eapply (urenaming_ext xpredT xpredT (d :: Δ) Γ
    (fun i => S (field_renaming positions depth i))
    (field_renaming (map S positions) (S depth))); [reflexivity| |].
  - intro i. symmetry. apply field_renaming_add_hypothesis.
  - exact (urenaming_insert_target xpredT Γ Δ _ d embedding.2).
Qed.

(** Transport a declaration type through the field embedding. *)
Local Lemma relocate_fields_decl_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ positions depth d :
  wf Σ -> wf_local Σ Δ ->
  renaming_closed Γ Δ (field_renaming positions depth) ->
  on_local_decl (lift_typing typing Σ) Γ d ->
  on_local_decl (lift_typing typing Σ) Δ (map_decl (P.relocate_fields positions depth) d).
Proof.
  intros wfΣ local embedding typed.
  change (lift_typing typing Σ Δ (judgment_map (P.relocate_fields positions depth)
    (j_decl_s d (Some d.(decl_sort))))).
  eapply lift_typing_f_impl; [exact typed| |].
  - intros t T term_typed. eapply relocate_fields_typing; eassumption.
  - intro r. reflexivity.
Qed.

(** This combines relocation typing with the embedding update: the new
    target context's well-formedness is derived from the source declaration. *)
Local Lemma field_embedding_add_typed_decl {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ positions depth d :
  wf Σ -> renaming xpredT Σ Γ Δ (field_renaming positions depth) ->
  on_local_decl (lift_typing typing Σ) Γ d ->
  renaming xpredT Σ (d :: Γ)
    (map_decl (P.relocate_fields positions depth) d :: Δ)
    (field_renaming (0 :: map S positions) (S depth)).
Proof.
  intros wfΣ embedding typed. apply field_embedding_add_decl; [exact embedding|].
  apply All_local_env_snoc; [exact embedding.1|].
  eapply relocate_fields_decl_typing; [exact wfΣ|exact embedding.1| |exact typed].
  eapply urenaming_impl; [|exact embedding.2]. intros i enabled. reflexivity.
Qed.

(** Track the position shift caused by inserting declarations. *)
Lemma field_positions_shift positions depth :
  Forall (fun position => position < depth) positions ->
  Forall (fun position => position < S depth) (map S positions).
Proof.
  intro bounded. induction bounded; cbn; constructor; auto; lia.
Qed.

(** Every source declaration, including a let, retains exactly one stored
    position. Inserted hypotheses shift positions but never add source fields. *)
Lemma make_args_and_rec_calls_positions kn mib s nuniform offset base
    fields ctx positions result result_positions :
  Forall (fun position => position < #|ctx|) positions ->
  P.make_args_and_rec_calls kn mib s nuniform offset base fields ctx positions =
    Some (result, result_positions) ->
  (#|result_positions| = #|fields| + #|positions|) /\
  Forall (fun position => position < #|result|) result_positions.
Proof.
  induction fields as [|d fields ih] in ctx, positions |- *; intros bounded generated.
  - cbn in generated. injection generated as <- <-. split; [reflexivity|exact bounded].
  - assert (finish : forall ctx' positions',
      #|positions'| = S #|positions| ->
      Forall (fun position => position < #|ctx'|) positions' ->
      P.make_args_and_rec_calls kn mib s nuniform offset base fields ctx' positions' =
        Some (result, result_positions) ->
      (#|result_positions| = S #|fields| + #|positions|) /\
      Forall (fun position => position < #|result|) result_positions).
    { intros ctx' positions' count bounded' generated'.
      destruct (ih ctx' positions' bounded' generated') as [size bounds].
      split; [lia|exact bounds]. }
    assert (next_bounded : Forall (fun position => position < S #|ctx|) (0 :: map S positions)).
    { constructor; [lia|]. now apply field_positions_shift. }
    rw make_args_and_rec_calls_cons in generated; cbn zeta in generated.
    set (target := map_decl (P.relocate_fields positions #|ctx|) d) in *.
    destruct target.(decl_body) as [value|].
    + eapply (finish (target :: ctx) (0 :: map S positions)); [|exact next_bounded|exact generated]. cbn
      [length]. now rw length_map.
    + destruct (P.make_rec_call_hyp kn mib s nuniform (target :: ctx ++ base)
        (offset + S #|ctx|) 0 (lift0 1 target.(decl_type)) target.(decl_sort))
        as [[hyp|]|]; [| |discriminate].
      * eapply (finish (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 :: target :: ctx)
          (map S (0 :: map S positions))); [|exact (field_positions_shift _ _ next_bounded)|exact generated].
        rw length_map. cbn [length]. now rw length_map.
      * eapply (finish (target :: ctx) (0 :: map S positions)); [|exact next_bounded|exact generated].
        cbn [length]. now rw length_map.
Qed.

(** Typed field traversal. The hypothesis premise concerns only fields of
    the fixed source telescope and carries their source-to-target embedding.
    It is the separate recursive-hypothesis obligation, not an assumption
    that the generated field context is already well formed. *)
Lemma make_args_and_rec_calls_embedding {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn mib s nuniform offset base
    original source_base :
  wf Σ ->
  (forall prefix d rest ctx positions hyp,
    original = prefix ++ d :: rest -> d.(decl_body) = None ->
    #|positions| = #|prefix| ->
    Forall (fun position => position < #|ctx|) positions ->
    renaming xpredT Σ (d :: List.rev prefix ++ source_base)
      (map_decl (P.relocate_fields positions #|ctx|) d :: ctx ++ base)
      (field_renaming (0 :: map S positions) (S #|ctx|)) ->
    P.make_rec_call_hyp kn mib s nuniform
      (map_decl (P.relocate_fields positions #|ctx|) d :: ctx ++ base)
      (offset + S #|ctx|) 0
      (lift0 1 (map_decl (P.relocate_fields positions #|ctx|) d).(decl_type))
      (map_decl (P.relocate_fields positions #|ctx|) d).(decl_sort) = Some (Some hyp) ->
    on_local_decl (lift_typing typing Σ)
      (map_decl (P.relocate_fields positions #|ctx|) d :: ctx ++ base)
      (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1)) ->
  forall fields prefix ctx positions result result_positions,
  original = prefix ++ fields ->
  #|positions| = #|prefix| ->
  Forall (fun position => position < #|ctx|) positions ->
  wf_local Σ (List.rev fields ++ List.rev prefix ++ source_base) ->
  renaming xpredT Σ (List.rev prefix ++ source_base) (ctx ++ base)
    (field_renaming positions #|ctx|) ->
  P.make_args_and_rec_calls kn mib s nuniform offset base fields ctx positions =
    Some (result, result_positions) ->
  renaming xpredT Σ (List.rev fields ++ List.rev prefix ++ source_base) (result ++ base)
    (field_renaming result_positions #|result|).
Proof.
  intros wfΣ hypotheses fields.
  induction fields as [|d fields ih]; intros prefix ctx positions result result_positions
    partition count bounded source embedding generated.
  - cbn in generated. injection generated as <- <-. exact embedding.
  - assert (source_tail : wf_local Σ (d :: List.rev prefix ++ source_base)).
    { assert (aligned : wf_local Σ (List.rev fields ++ d :: List.rev prefix ++ source_base)).
      { cbn [List.rev] in source. now rw -app_assoc in source. }
      exact (All_local_env_app_inv aligned).1. }
    pose proof (All_local_env_tip source_tail).2 as field_typed.
    pose proof (field_embedding_add_typed_decl Σ _ _ positions #|ctx| d
      wfΣ embedding field_typed) as field_embedding.
    set (target := map_decl (P.relocate_fields positions #|ctx|) d) in *.
    rw make_args_and_rec_calls_cons in generated; cbn zeta in generated. fold target in generated.
    assert (next_source : wf_local Σ (List.rev fields ++ List.rev (prefix ++ [d]) ++ source_base)).
    { rw List.rev_app_distr. cbn [List.rev app].
      cbn [List.rev] in source. now rw -app_assoc in source. }
    assert (next_partition : original = (prefix ++ [d]) ++ fields).
    { rw -app_assoc. exact partition. }
    assert (next_count : #|0 :: map S positions| = #|prefix ++ [d]|).
    { rw length_app. cbn [length]. rw length_map. lia. }
    assert (next_bounded : Forall (fun position => position < S #|ctx|) (0 :: map S positions)).
    { constructor; [lia|]. now apply field_positions_shift. }
    destruct target.(decl_body) as [value|] eqn:body.
    + specialize (ih (prefix ++ [d]) (target :: ctx) (0 :: map S positions)
        result result_positions next_partition next_count next_bounded next_source).
      cbn [length] in ih. rw List.rev_app_distr in ih. cbn [List.rev app] in ih.
      cbn [List.rev]. rw -app_assoc. exact (ih field_embedding generated).
    + destruct (P.make_rec_call_hyp kn mib s nuniform (target :: ctx ++ base)
        (offset + S #|ctx|) 0 (lift0 1 target.(decl_type)) target.(decl_sort))
        as [[hyp|]|] eqn:made; [| |discriminate].
      * assert (assumption : d.(decl_body) = None).
        { unfold target in body. destruct d as [na [b|] A sd];
            cbn [map_decl decl_body] in body |- *; [discriminate|reflexivity]. }
        pose proof (hypotheses prefix d fields ctx positions hyp partition assumption count bounded
          field_embedding made) as hyp_typed.
        pose proof (field_embedding_add_hypothesis Σ _ _ _ _
          (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1)
          field_embedding (All_local_env_snoc field_embedding.1 hyp_typed)) as hyp_embedding.
        specialize (ih (prefix ++ [d])
          (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 :: target :: ctx)
          (map S (0 :: map S positions)) result result_positions next_partition
          ltac:(now rw length_map) (field_positions_shift _ _ next_bounded) next_source).
        cbn [length] in ih. rw List.rev_app_distr in ih. cbn [List.rev app] in ih.
        cbn [List.rev]. rw -app_assoc. exact (ih hyp_embedding generated).
      * specialize (ih (prefix ++ [d]) (target :: ctx) (0 :: map S positions)
          result result_positions next_partition next_count next_bounded next_source).
        cbn [length] in ih. rw List.rev_app_distr in ih. cbn [List.rev app] in ih.
        cbn [List.rev]. rw -app_assoc. exact (ih field_embedding generated).
Qed.

(** * Typing applications of source fields *)

End FieldRenaming.

(** Source telescopes may contain lets whose body-type annotation is
    convertible to a sort rather than literally a sort. Retyping the zeta
    conversion at the type's actual sort avoids imposing a canonical form on
    these annotations. This is also useful for applications in fixpoint bodies. *)

Module Export UniformPrefixTyping.

(** Replace a recursive field's parameters by convertible canonical arguments. *)
Lemma retype_recursive_field_parameters
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ v ind u args canonical md body}
    (target : declared_inductive Σ ind md body)
    (value : typing Σ Γ v (tInd ind u args))
    (arguments : conv_ctx_inst (convSpec0 typing Σ) Γ args canonical
      (List.rev (ind_telescope md body u))) :
    typing Σ Γ v (tInd ind u canonical).
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) value) as [s sorted].
  destruct (inversion_tInd sorted) as [md' [body' [local [declared [instance _]]]]].
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) declared) as found.
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) target) as expected.
  destruct (declared_inductive_inj found expected) as [same_md same_body]. subst md' body'.
  assert (converted : convSpec0 typing Σ Γ (tInd ind u args) (tInd ind u canonical) (tSort
    (subst_instance_sort u body.(ind_sort)))).
  { eapply conv_Ind; [exact local|exact target|exact instance|exact instance|reflexivity|exact arguments]. }
  destruct (conv_typing wfΣ _ _ _ _ converted) as [_ new_type].
  exact (type_Conv _ _ _ _ _ _ value new_type converted).
Qed.


(** Convert the checked prefix to its canonical variables in the original telescope. *)
Local Lemma uniform_telescope_arguments_conversion
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ args args' :
  ctx_inst (typing Σ) Γ args Δ ->
  All (fun a => trivial_parameter_lifts Σ a = true) args ->
  All2 (fun a a' => (∑ i, (annotation_skeleton a = tRel i) × (a' = tRel i))) args args' ->
  conv_ctx_inst (convSpec0 typing Σ) Γ args args' Δ.
Proof.
  intro typed.
  induction typed in args' |- *; intros trivial agreement.
  - depelim agreement. constructor.
  - depelim agreement. depelim trivial.
    destruct s0 as [index [view ->]].
    constructor; [eapply trivial_parameter_lifts_conversion; eassumption|auto].
  - constructor. auto.
Qed.

(** Transfer unchanged typed arguments across related telescopes. *)
Local Lemma related_telescope_unchanged_arguments
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ Δ' args :
  tel_rel (Σ := Σ) Γ Γ Δ Δ' ->
  ctx_inst (typing Σ) Γ args Δ ->
  ctx_inst (typing Σ) Γ args Δ' ×
  conv_ctx_inst (convSpec0 typing Σ) Γ args args Δ.
Proof.
  intro related.
  induction related as [|na s A Δ na' s' A' Δ' chain rest ih|na s b A Δ na' s' b' A' Δ' rest ih]
    in args |- *; intro left.
  - depelim left. split; constructor.
  - depelim left.
    match goal with
    | l : typing _ _ ?a A, tail : ctx_inst _ _ ?args _ |- _ =>
      pose proof (chain_retype wfΣ chain l) as r;
      pose proof (conv_Refl typing Σ Γ a A l) as same;
      destruct (ih a a l r same args tail) as [typed converted];
      split; constructor; assumption
    end.
  - depelim left. destruct (ih _ left) as [typed converted]. split; now constructor.
Qed.

(** Combine convertible argument lists for consecutive telescopes. *)
Local Lemma conv_ctx_inst_append
    {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} Γ Δ args args'
    (converted : conv_ctx_inst (convSpec0 typing Σ) Γ args args' Δ)
    (typed : ctx_inst (typing Σ) Γ args Δ) :
    forall tail rest rest',
    conv_ctx_inst (convSpec0 typing Σ) Γ rest rest' (subst_telescope (ctx_inst_sub typed) 0 tail) ->
    conv_ctx_inst (convSpec0 typing Σ) Γ (args ++ rest) (args' ++ rest') (Δ ++ tail).
Proof.
  induction converted in typed |- *; intros tail rest rest' suffix; depelim typed; cbn in *.
  - now rewrite subst_telescope_empty in suffix.
  - constructor; [assumption|].
    rewrite subst_telescope_app. apply (IHconverted typed).
    rw subst_app_telescope ctx_inst_subst_length subst_telescope_length Nat.add_0_r in suffix.
    now rewrite Nat.add_0_r.
  - constructor. rewrite subst_telescope_app. apply (IHconverted typed).
    rw subst_app_telescope ctx_inst_subst_length subst_telescope_length Nat.add_0_r in suffix.
    now rewrite Nat.add_0_r.
Qed.


(** Retype the recursive field at the uniform parameters in the motive's
    context. Retype the existing indices and nonuniform parameters in
    the telescope instantiated by the new prefix. *)
Lemma replace_uniform_prefix
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    base uniform suffix prefix args :
  let Γ := base ,,, uniform ,,, prefix in
  let n := context_assumptions uniform in
  let canonical := to_extended_list_k uniform #|prefix| in
  let corrected := canonical ++ skipn n args in
  wf_local Σ Γ -> wf_local Σ (uniform ,,, suffix) ->
  ctx_inst (typing Σ) Γ args (List.rev (uniform ,,, suffix)) ->
  All (fun a => trivial_parameter_lifts Σ a = true) (firstn n args) ->
  All2 (fun a a' => (∑ i, (annotation_skeleton a = tRel i) × (a' = tRel i))) (firstn n args) canonical ->
  ctx_inst (typing Σ) Γ corrected (List.rev (uniform ,,, suffix)) ×
  conv_ctx_inst (convSpec0 typing Σ) Γ args corrected (List.rev (uniform ,,, suffix)).
Proof.
  intros Γ n canonical corrected local telescope source trivial agreement.
  pose proof (All_local_env_app_inv telescope).1 as uniform_local.
  assert (split_tel : List.rev (uniform ,,, suffix) = List.rev uniform ++ List.rev suffix).
  { unfold app_context. apply List.rev_app_distr. }
  rewrite split_tel in source |- *.
  generalize (ctx_inst_app_inv source).
  rewrite context_assumptions_rev. intros [left tail].
  pose proof (ctx_inst_closed_prefix wfΣ base uniform prefix uniform_local local) as right.
  change (ctx_inst (typing Σ) Γ canonical (List.rev uniform)) in right.
  pose proof (uniform_telescope_arguments_conversion wfΣ _ _ _ _ left trivial agreement) as comp.
  assert (typed_comp : conv_ctx_inst (typed_conv (Σ := Σ)) Γ (firstn n args) canonical (List.rev uniform)).
  { eapply conv_ctx_inst_impl; [exact comp|]. intros a a' A conv.
    exact (conv, conv_typing wfΣ _ _ _ _ conv). }
  pose proof (PCUICWeakeningTyp.weaken_wf_local Γ local uniform_local) as extended.
  destruct (conv_ctx_inst_subslet (wfΣ := wfΣ) extended typed_comp)
    as [_ [ss [ss' [left_sub [right_sub paired]]]]].
  pose proof (context_subst_fun (ctx_inst_context_subst left) left_sub) as left_eq.
  pose proof (context_subst_fun (ctx_inst_context_subst right) right_sub) as right_eq.
  assert (wellformed : wf_local Σ (Γ ,,, uniform ,,, List.rev (List.rev suffix))).
  { rewrite List.rev_involutive. unfold app_context. rewrite List.app_assoc.
    exact (PCUICWeakeningTyp.weaken_wf_local Γ local telescope). }
  pose proof (tel_rel_conv_subslet wfΣ (normal_ctx_move_refl local) (List.rev suffix) uniform ss ss'
    wellformed (conv_subslet_of_conv_subslet2_diag paired eq_refl)) as related_tail.
  rw -left_eq -right_eq in related_tail.
  destruct (related_telescope_unchanged_arguments wfΣ Γ _ _ _ related_tail tail) as [new_tail same_tail].
  split.
  - exact (ctx_inst_app right _ _ new_tail).
  - unfold corrected. rewrite <- (firstn_skipn n args) at 1.
    exact (conv_ctx_inst_append Γ _ _ _ comp left _ _ _ same_tail).
Qed.

End UniformPrefixTyping.

Module Export SourceApplicationTyping.
(** Typing applications with the source product annotations. *)

(** * Substituting and converting uniform parameter telescopes *)

Local Lemma subst_after_context_lift values t :
  subst0 values (lift #|values| #|values| t) =
    inst (subst_consn values (shiftk #|values|)) t.
Proof.
  rw subst0_inst lift_rename rename_inst inst_assoc. apply inst_ext. intro i.
  unfold subst_compose, ren, lift_renaming.
  destruct (Nat.leb_spec #|values| i) as [above|below]; cbn [inst].
  - rw (subst_consn_ge (l := values) (i := #|values| + i) (σ := ids) ltac:(lia)).
    rw (subst_consn_ge (l := values) (i := i) (σ := shiftk #|values|) above).
    change (tRel (#|values| + i - #|values|) = tRel (#|values| + (i - #|values|))).
    f_equal. lia.
  - unfold subst_consn. destruct (nth_error values i) as [value|] eqn:found;
      [reflexivity|]. apply nth_error_None in found. lia.
Qed.

(** Cancel a context lift under additional local binders during substitution. *)
Local Lemma subst_after_context_lift_under values k t :
  subst values k (lift #|values| (#|values| + k) t) =
    inst (⇑^k (subst_consn values (shiftk #|values|))) t.
Proof.
  replace (#|values| + k) with (k + #|values|) by lia.
  rw subst_inst' lift_rename rename_inst.
  setoid_rewrite <- (shiftn_lift_renaming #|values| k #|values|).
  rw -Upn_ren inst_assoc Upn_ren_l.
  apply inst_ext. apply Upn_proper; [reflexivity|]. intro i.
  pose proof (subst_after_context_lift values (tRel i)) as same.
  rw subst0_inst lift_rename rename_inst inst_assoc in same. exact same.
Qed.

(** Cancel a context lift when substituting into declarations. *)
Local Lemma subst_context_after_context_lift values Δ :
  subst_context values 0 (lift_context #|values| #|values| Δ) =
    inst_context (subst_consn values (shiftk #|values|)) Δ.
Proof.
  unfold subst_context, lift_context, inst_context.
  rw fold_context_k_compose. apply fold_context_k_ext. intros k t.
  cbn [Basics.compose]. rw Nat.add_0_r.
  replace (k + #|values|) with (#|values| + k) by lia.
  apply subst_after_context_lift_under.
Qed.

(** Express substitution of uniform parameters using unfolded context entries. *)
Local Lemma subst_context_unfold_uniform uniform suffix :
  closedn_ctx #|uniform| suffix ->
  subst_context (unfolded_context_entries uniform) 0 suffix =
    inst_context (unfold_local_definitions uniform) suffix.
Proof.
  intro closed.
  rw -{1}(closed_ctx_lift #|uniform| #|uniform| suffix closed).
  rw -(unfolded_context_entries_length uniform) subst_context_after_context_lift.
  apply inst_context_ext; [|reflexivity].
  rw unfolded_context_entries_length.
  symmetry. apply unfold_local_definitions_entries.
Qed.

(** Build reflexive context conversion from local well-formedness. *)
Lemma conv_ctx_rel_reflexive {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ Δ :
  wf_local Σ (Γ ,,, Δ) -> conv_ctx_rel (Σ := Σ) Γ Δ Δ.
Proof.
  induction Δ as [|[na body A sd] Δ ih]; intro local; [constructor|].
  destruct (All_local_env_tip local) as [previous [value [s [typed [[sort relevance]]]]]].
  cbn in sort. subst s. constructor; [exact (ih previous)|].
  destruct body as [b|]; cbn in value.
  - eapply all_decls_alpha_vdef; try reflexivity.
    + split; [split; [apply conv_Refl|]|]; exact value.
    + split; [split; [apply conv_Refl|]|]; exact typed.
  - eapply all_decls_alpha_vass; try reflexivity.
    split; [split; [apply conv_Refl|]|]; exact typed.
Qed.

(** Forget the extra structure of the context conversion relation. *)
Lemma conv_ctx_rel_to_conv_ctx {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ Δ' :
  wf_local Σ Γ -> conv_ctx_rel (Σ := Σ) Γ Δ Δ' ->
  conv_ctx Σ (Γ ,,, Δ) (Γ ,,, Δ').
Proof.
  intros local related. induction related as [|d d' Δ Δ' related ih compared].
  - exact (conv_ctx_refl local).
  - constructor; [exact ih|]. depelim compared.
    + eapply all_decls_alpha_vass; [exact eqna|subst; apply eq_sort_refl|].
      destruct eqt as [[converted left] right]. exact (converted, right).
    + eapply all_decls_alpha_vdef; [exact eqna|subst; apply eq_sort_refl| |].
      * destruct eqb as [[converted left] right]. exact (converted, right).
      * destruct eqt as [[converted left] right]. exact (converted, right).
Qed.

(** Shift a convertible substitution across local declarations. *)
Lemma conv_subst_shift {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ prefix :
  wf_local Σ (Γ ,,, prefix) ->
  conv_subst (Σ := Σ) Γ Γ (shiftk #|prefix|) (shiftk #|prefix|)
    (Γ ,,, prefix) (Γ ,,, prefix).
Proof.
  intro local. pose proof (All_local_env_app_inv local).1 as base.
  pose proof (well_subst_shift (Σ := Σ) local) as shifted.
  constructor; try exact local; try exact base; try exact shifted;
    try exact (conv_ctx_refl local); try exact (conv_ctx_refl base).
  intros i d found. apply conv_Refl. exact (shifted.1 i d found).
Qed.

(** Weaken a related context by additional declarations. *)
Lemma conv_ctx_rel_weaken {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ Δ' prefix :
  wf Σ -> wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, Δ') ->
  wf_local Σ (Γ ,,, prefix) -> conv_ctx_rel (Σ := Σ) Γ Δ Δ' ->
  conv_ctx_rel (Σ := Σ) (Γ ,,, prefix)
    (lift_context #|prefix| 0 Δ) (lift_context #|prefix| 0 Δ').
Proof.
  intros wfΣ left right local related.
  pose proof (conv_ctx_rel_inst (wfΣ := wfΣ) Δ Δ'
    (All_local_env_app_inv left).1 left right related
    (conv_subst_shift Σ Γ prefix local)) as shifted.
  now rw !inst_context_shift in shifted.
Qed.

(** Unfolding uniform parameter definitions gives a convertible telescope. *)
Lemma unfold_uniform_telescope_conversion {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) uniform suffix :
  wf Σ -> wf_local Σ (uniform ,,, suffix) ->
  let unfolded := inst_context (unfold_local_definitions uniform) suffix in
  wf_local Σ (uniform ,,, unfolded) ×
    (conv_ctx_rel (Σ := Σ) uniform unfolded suffix ×
      conv_ctx Σ (uniform ,,, suffix) (uniform ,,, unfolded)).
Proof.
  intros wfΣ local unfolded.
  pose proof (All_local_env_app_inv local).1 as parameters.
  pose proof (unfold_local_definitions_conversion (wfΣ := wfΣ)
    (Γ := []) (Δ := uniform)) as substitution.
  rw !app_context_nil_l in substitution. specialize (substitution parameters).
  pose proof (conv_ctx_rel_reflexive Σ uniform suffix local) as reflexive.
  pose proof (conv_ctx_rel_inst (wfΣ := wfΣ) suffix suffix parameters local local
    reflexive substitution) as related.
  rw inst_context_identity in related.
  pose proof (conv_subst_app2 (wfΣ := wfΣ) suffix suffix parameters local local
    reflexive substitution) as extended.
  pose proof (cs_wf _ _ _ _ _ _ extended) as source.
  split; [exact source|]. split; [exact related|].
  apply (conv_ctx_sym (wfΣ := wfΣ) source local).
  exact (conv_ctx_rel_to_conv_ctx Σ uniform unfolded suffix parameters related).
Qed.

(** Combine lifting and unfolding of uniform parameter declarations. *)
Lemma subst_context_unfold_uniform_lift uniform suffix offset :
  closedn_ctx #|uniform| suffix ->
  subst_context (map (lift0 offset) (unfolded_context_entries uniform)) 0 suffix =
    lift_context offset 0 (inst_context (unfold_local_definitions uniform) suffix).
Proof.
  intro closed. rw -(subst_context_unfold_uniform uniform suffix closed).
  rw distr_lift_subst_context unfolded_context_entries_length Nat.add_0_r.
  now rw (closed_ctx_lift offset #|uniform| suffix closed).
Qed.

(** A lifted assumption context remains an assumption context. *)
Lemma assumption_context_lift_context Δ n k :
  assumption_context Δ -> assumption_context (lift_context n k Δ).
Proof.
  intro assumptions. induction assumptions; [constructor|].
  rw lift_context_snoc. cbn [map_decl]. now constructor.
Qed.

(** The canonical uniform arguments may now be discarded without changing
    the remaining telescope's declaration types, even when the uniform
    context contains definitions. This is the motive's parameter/index spine. *)
Local Lemma ctx_inst_uniform_arguments {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) uniform suffix prefix args :
  wf Σ -> wf_local Σ (uniform ,,, suffix) -> wf_local Σ (uniform ,,, prefix) ->
  assumption_context suffix ->
  firstn (context_assumptions uniform) args = context_arguments uniform #|prefix| ->
  ctx_inst (typing Σ) (uniform ,,, prefix) args (List.rev (suffix ++ uniform)) ->
  ctx_inst (typing Σ) (uniform ,,, prefix) (skipn (context_assumptions uniform) args)
    (List.rev (lift_context #|prefix| 0 suffix)).
Proof.
  intros wfΣ local outer assumptions parameters spine.
  pose proof (closed_wf_local wfΣ local) as closed.
  rw closedn_ctx_app in closed. move/andP: closed => [uniform_closed suffix_closed].
  cbn [Nat.add] in suffix_closed.
  pose proof (ctx_inst_uniform_prefix_inv Σ (uniform ,,, prefix) uniform suffix args
    #|prefix| uniform_closed parameters spine) as residual.
  rw (subst_context_unfold_uniform_lift uniform suffix #|prefix| suffix_closed) in residual.
  destruct (unfold_uniform_telescope_conversion Σ uniform suffix wfΣ local)
    as [unfolded_local [related backwards]].
  pose proof (weakening_wf_local (wfΣ := wfΣ) local outer) as target.
  pose proof (weakening_wf_local (wfΣ := wfΣ) unfolded_local outer) as source.
  pose proof (conv_ctx_rel_weaken Σ uniform _ suffix prefix wfΣ unfolded_local local outer related)
    as shifted.
  eapply ctx_inst_convert_assumptions; [exact wfΣ|exact source|exact target|exact shifted| | | |exact
    residual].
  - apply (conv_ctx_sym (wfΣ := wfΣ) source target).
    exact (conv_ctx_rel_to_conv_ctx Σ (uniform ,,, prefix) _ _ outer shifted).
  - now apply assumption_context_lift_context.
  - rw lift_context_length length_skipn.
    pose proof (ctx_inst_length spine) as count.
    rw context_assumptions_rev context_assumptions_app in count.
    assert (suffix_count : context_assumptions suffix = #|suffix|).
    { clear -assumptions. induction assumptions; cbn; congruence. }
    lia.
Qed.

(** Apply a motive directly from the inductive's complete typed spine.
    This packages uniform-prefix removal, telescope conversion, and the final
    scrutinee argument for both recursive fields and constructor results. *)
Lemma apply_motive_inductive_spine_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn u mib s uniform nonuniform
    prefix i component args value out :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Γ := prefix ++ preds ++ uniform in
  let suffix := P.get_indices u component ++ nonuniform in
  let extra := #|prefix| + #|mib.(ind_bodies)| in
  wf Σ -> nth_error mib.(ind_bodies) i = Some component -> wf_local Σ Γ ->
  wf_local Σ (uniform ,,, suffix) -> assumption_context suffix ->
  firstn (context_assumptions uniform) args = context_arguments uniform extra ->
  ctx_inst (typing Σ) Γ args (List.rev (suffix ++ uniform)) ->
  typing Σ Γ value (tInd (mkInd kn i) u args) ->
  apply_rel Γ (#|prefix| + (#|mib.(ind_bodies)| - S i))
    (skipn (context_assumptions uniform) args ++ [value]) = Some out ->
  typing Σ Γ out.(annotated_value) (tSort s).
Proof.
  intros preds Γ suffix extra wfΣ selected local telescope assumptions parameters spine typed generated.
  assert (remaining : ctx_inst (typing Σ) Γ (skipn (context_assumptions uniform) args)
    (List.rev (PCUICEnvironment.lift_context extra 0 suffix))).
  { pose proof (ctx_inst_uniform_arguments Σ uniform suffix (prefix ++ preds) args
      wfΣ telescope) as remove.
    unfold app_context in remove. rw -app_assoc length_app in remove.
    unfold preds in remove. rw make_pred_context_length in remove.

    exact (remove local assumptions parameters spine). }
  eapply apply_motive_typing; [exact wfΣ|exact selected|exact local| |exact generated].
  eapply eliminator_argument_spine; [exact remaining|].
  rw -(firstn_skipn (context_assumptions uniform) args) parameters in typed.
  exact typed.
Qed.

(** The application to a telescope's own variables instantiates local lets
    exactly as local-definition unfolding does. *)
Local Lemma apply_source_self_result ty s f locals head r out :
  decompose_prod_decls ty s = (locals, head, r) ->
  apply_source_type (lift0 #|locals| ty) s f [] (to_extended_list locals) = Some out ->
  out.(annotated_type) = inst (unfold_local_definitions locals) head.
Proof.
  intros decomposed generated.
  pose proof (apply_source_type_substitution _ _ _ _ _ _ generated) as result.
  pose proof (decompose_prod_decls_lift ty s #|locals| 0) as lifted.
  rw decomposed in lifted. rw lifted in result.
  destruct result as [values [substituted assigned]].
  assert (self : make_context_subst (List.rev (lift_context #|locals| 0 locals))
    (to_extended_list locals) [] = Some (unfolded_context_entries locals)).
  { apply make_context_subst_spec_inv. rw List.rev_involutive.
    apply unfolded_context_substitution_self. }
  rw self in substituted. injection substituted as <-.
  rw assigned Nat.add_0_r.
  replace #|locals| with #|unfolded_context_entries locals| by apply unfolded_context_entries_length.
  rw subst_after_context_lift unfolded_context_entries_length.
  symmetry. apply unfold_local_definitions_inst.
Qed.

(** Unfolding local definitions in a type preserves its conversion class
    in the original definition context. This retypes field applications at
    the head used by the generated motive. *)
Lemma typing_unfolded_local_type {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ f T s :
  wf Σ -> wf_local Σ (Δ ++ Γ) ->
  typing Σ (Δ ++ Γ) T (tSort s) ->
  typing Σ (Δ ++ Γ) f (inst (unfold_local_definitions Δ) T) ->
  typing Σ (Δ ++ Γ) f T.
Proof.
  intros wfΣ local sorted typed.
  pose proof (unfold_local_definitions_conversion (wfΣ := wfΣ) (Γ := Γ) (Δ := Δ) local) as substitution.
  pose proof (typing_subst_congr (wfΣ := wfΣ) sorted _ _ _ _ _ substitution) as conversion.
  rw subst_ids in conversion.
  eapply type_Conv; [exact typed|exact sorted|exact conversion].
Qed.

(** Type a source-annotated field application at its exposed head. *)
Local Lemma apply_source_self_typing_at_head {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ ty s f locals head r out head_sort :
  wf Σ -> wf_local Σ (locals ++ Γ) ->
  decompose_prod_decls ty s = (locals, head, r) ->
  typing Σ (locals ++ Γ) head (tSort head_sort) ->
  typing Σ (locals ++ Γ) f (lift0 #|locals| ty) ->
  apply_source_type (lift0 #|locals| ty) s f [] (to_extended_list locals) = Some out ->
  typing Σ (locals ++ Γ) out.(annotated_value) head.
Proof.
  intros wfΣ local decomposed head_typed source_typed generated.
  eapply typing_unfolded_local_type; [exact wfΣ|exact local|exact head_typed|].
  rw -(apply_source_self_result ty s f locals head r out decomposed generated).
  eapply apply_source_type_typing; [exact wfΣ| | |exact generated].
  - pose proof (decompose_prod_decls_lift ty s #|locals| 0) as lifted.
    rw decomposed in lifted. rw lifted. cbn [fst]. rw subst_telescope_empty.
    exact (ctx_inst_self (wfΣ := wfΣ) (Γ := Γ) (Δ := locals) local).
  - now rw subst_empty.
Qed.

(** Type a field applied under its own argument telescope. *)
Local Lemma apply_field_under_telescope_typing_at_head {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ position d locals head r out head_sort :
  wf Σ -> nth_error Γ position = Some d ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) = (locals, head, r) ->
  typing Σ (locals ++ Γ) head (tSort head_sort) ->
  apply_source_rel (locals ++ Γ) (position + #|locals|)
    (context_arguments locals 0) = Some out ->
  typing Σ (locals ++ Γ) out.(annotated_value) head.
Proof.
  intros wfΣ found decomposed head_typed generated.
  pose proof (typing_wf_local head_typed) as local.
  assert (located : nth_error (locals ++ Γ) (position + #|locals|) = Some d).
  { rw nth_error_app_ge; [lia|].
    replace (position + #|locals| - #|locals|) with position by lia. exact found. }
  assert (shift : lift0 (S (position + #|locals|)) d.(decl_type) =
    lift0 #|locals| (lift0 (S position) d.(decl_type))).
  { rw simpl_lift; try lia. f_equal. lia. }
  unfold apply_source_rel in generated. rw located shift context_arguments_extended in generated.
  eapply apply_source_self_typing_at_head; [exact wfΣ|exact local|exact decomposed|exact head_typed|
    |exact generated].
  rw -shift. exact (type_Rel Σ (locals ++ Γ) (position + #|locals|) d local located).
Qed.

(** A recursive source field supplies both its value and the declaration's
    typed parameter/index spine. These are the inputs to motive application. *)
Lemma apply_recursive_field_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ position d locals ind u args r out :
  wf Σ -> wf_local Σ Γ -> nth_error Γ position = Some d ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) =
    (locals, tInd ind u args, r) ->
  apply_source_rel (locals ++ Γ) (position + #|locals|)
    (context_arguments locals 0) = Some out ->
  ∑ mib component,
    declared_inductive Σ ind mib component ×
    consistent_instance_ext Σ mib.(ind_universes) u ×
    ctx_inst (typing Σ) (locals ++ Γ) args (List.rev (ind_telescope mib component u)) ×
    typing Σ (locals ++ Γ) out.(annotated_value) (tInd ind u args).
Proof.
  intros wfΣ local found decomposed generated.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) (type_Rel Σ Γ position d local found))
    as [s sorted].
  pose proof (decompose_prod_decls_head_typing Σ Γ _ d.(decl_sort) _ wfΣ sorted) as head.
  rw decomposed in head. destruct head as [T head].
  destruct (inversion_tInd head) as [mib [component [local_args [declared [instance arguments]]]]].
  exists mib, component. split; [exact declared|]. split; [exact instance|].
  split; [exact arguments|].
  eapply apply_field_under_telescope_typing_at_head;
    [exact wfΣ|exact found|exact decomposed| |exact generated].
  exact (type_Ind Σ (locals ++ Γ) ind u args mib component local_args declared instance arguments).
Qed.

(** Separate parameters and indices in the inductive telescope. *)
Lemma ind_telescope_parameter_partition mib component u uniform nonuniform :
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  ind_telescope mib component u = (P.get_indices u component ++ nonuniform) ++ uniform.
Proof.
  intro partition. unfold ind_telescope, P.get_indices, app_context.
  change (map (subst_instance u) (component.(ind_indices) ++ mib.(ind_params)) =
    (subst_instance u component.(ind_indices) ++ nonuniform) ++ uniform).
  rw map_app. change
    (subst_instance u component.(ind_indices) ++ subst_instance u mib.(ind_params) =
      (subst_instance u component.(ind_indices) ++ nonuniform) ++ uniform).
  now rw partition app_assoc.
Qed.

(** A recursive field at the generator's universe instance yields a typed
    induction-hypothesis type. Universe transport is separate from the
    structural telescope and application argument. *)
Lemma make_rec_call_hyp_typing_same_instance {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    kn u mib s uniform nonuniform
    prefix position d locals i component args r hyp :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Γ := prefix ++ preds ++ uniform in
  wf Σ -> declared_minductive Σ kn mib ->
  nth_error mib.(ind_bodies) i = Some component -> wf_local Σ Γ ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  assumption_context (P.get_indices u component ++ nonuniform) ->
  context_assumptions uniform <= mib.(ind_npars) ->
  nth_error Γ position = Some d ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) =
    (locals, tInd (mkInd kn i) u args, r) ->
  All (fun a => trivial_parameter_lifts Σ a = true)
    (firstn (context_assumptions uniform) args) ->
  map annotation_skeleton (firstn (context_assumptions uniform) args) =
    map annotation_skeleton (context_arguments uniform (#|locals| + #|prefix| + #|mib.(ind_bodies)|)) ->
  P.make_rec_call_hyp kn mib s (context_assumptions uniform) Γ #|prefix| position
    (lift0 (S position) d.(decl_type)) d.(decl_sort) = Some (Some hyp) ->
  typing Σ Γ hyp.1 (tSort hyp.2).
Proof.
  intros preds Γ wfΣ declared selected local partition assumptions bound found
    decomposed trivial parameters generated.
  unfold P.make_rec_call_hyp in generated. rw decomposed in generated.
  cbn [inductive_mind inductive_ind] in generated. rw eqb_refl selected in generated.
  destruct (apply_source_rel (locals ++ Γ) (position + #|locals|)
    (context_arguments locals 0)) as [value|] eqn:applied; [|discriminate].
  cbn in generated.
  destruct (P.make_pred (locals ++ Γ) (#|prefix| + (#|mib.(ind_bodies)| - S i) + #|locals|)
    (skipn (context_assumptions uniform) (firstn mib.(ind_npars) args))
    (skipn mib.(ind_npars) args) value.(annotated_value)) as [result|] eqn:motive;
    [|discriminate].
  cbn in generated. injection generated as <-.
  apply close_prods_typing; [exact wfΣ|].
  destruct (apply_recursive_field_typing Σ Γ position d locals (mkInd kn i) u args r value
    wfΣ local found decomposed applied) as [mib' [component' [declared' [instance [spine typed]]]]].
  assert (same : mib' = mib /\ component' = component).
  { assert (chosen : declared_inductive Σ (mkInd kn i) mib component)
      by (split; [exact declared|exact selected]).
    pose proof declared' as other.
    unshelve eapply declared_inductive_to_gen in chosen; tea.
    unshelve eapply declared_inductive_to_gen in other; tea.
    exact (declared_inductive_inj chosen other). }
  destruct same as [-> ->].
  assert (telescope : wf_local Σ (uniform ,,, (P.get_indices u component ++ nonuniform))).
  { pose proof (conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) (u := u)
      localenv_nil declared' instance).1 as wellformed.
    rw app_context_nil_l
      (ind_telescope_parameter_partition mib component u uniform nonuniform partition) in wellformed.
    exact wellformed. }
  rw (ind_telescope_parameter_partition mib component u uniform nonuniform partition) in spine.
  unfold P.make_pred in motive. rw app_assoc (skipn_firstn_partition args _ _ bound) in motive.
  replace (#|prefix| + (#|mib.(ind_bodies)| - S i) + #|locals|)
    with (#|locals ++ prefix| + (#|mib.(ind_bodies)| - S i)) in motive by (rw length_app; lia).
  rw length_app in motive.
  set (outer := (locals ++ prefix) ++ preds).
  set (shared := context_arguments uniform #|outer|).
  set (n := context_assumptions uniform).
  set (corrected := shared ++ skipn n args).
  assert (offset : #|outer| = #|locals| + #|prefix| + #|mib.(ind_bodies)|).
  { unfold outer, preds. now rw !length_app make_pred_context_length. }
  rewrite -offset in parameters.
  assert (view : All2 (fun a a' => (∑ i, (annotation_skeleton a = tRel i) × (a' = tRel i)))
    (firstn n args) shared).
  { unfold shared. rewrite context_arguments_extended.
    apply uniform_skeleton_agreement. now rewrite -context_arguments_extended. }
  assert (parent : locals ++ Γ = uniform ,,, outer).
  { unfold Γ, outer, app_context. now rw -!app_assoc. }
  assert (walks : ctx_inst (typing Σ) (locals ++ Γ)
      corrected (List.rev ((P.get_indices u component ++ nonuniform) ++ uniform)) ×
    conv_ctx_inst (convSpec0 typing Σ) (locals ++ Γ) args corrected
      (List.rev ((P.get_indices u component ++ nonuniform) ++ uniform))).
  { rewrite parent in spine |- *.
    have local_parent := typing_wf_local typed.
    rewrite parent in local_parent.
    unfold corrected, shared in *. rewrite context_arguments_extended in view |- *.
    pose proof (replace_uniform_prefix wfΣ
      [] uniform (P.get_indices u component ++ nonuniform) outer args) as replace_prefix.
    cbn beta zeta in replace_prefix. rw app_context_nil_l in replace_prefix.
    exact (replace_prefix local_parent telescope spine trivial view). }
  destruct walks as [new_spine conversion].
  assert (typed_value : typing Σ (locals ++ Γ) value.(annotated_value) (tInd (mkInd kn i) u corrected)).
  { eapply (retype_recursive_field_parameters wfΣ declared' typed).
    now rewrite (ind_telescope_parameter_partition mib component u uniform nonuniform partition). }
  assert (shared_count : #|shared| = n).
  { unfold shared, n. apply context_arguments_length. }
  assert (new_prefix : firstn n corrected = shared).
  { unfold corrected. now rw -shared_count firstn_app_left. }
  assert (new_suffix : skipn n corrected = skipn n args).
  { unfold corrected. now rw -{1}shared_count skipn_app skipn_all Nat.sub_diag. }
  pose proof (apply_motive_inductive_spine_typing Σ kn u mib s uniform nonuniform
    (locals ++ prefix) i component corrected value.(annotated_value) result) as apply_motive.
  cbn beta zeta in apply_motive. rw length_app -app_assoc in apply_motive.
  fold n in apply_motive. rewrite -offset in apply_motive.
  eapply apply_motive; [exact wfΣ|exact selected|exact (typing_wf_local typed)|exact telescope|
    exact assumptions|exact new_prefix|exact new_spine|exact typed_value|].
  now rewrite new_suffix.
Qed.

(** A generated induction hypothesis has the expected relevance. *)
Local Lemma make_rec_call_hyp_relevance kn mib s nuniform Γ offset position ty sd hyp :
  P.make_rec_call_hyp kn mib s nuniform Γ offset position ty sd = Some (Some hyp) ->
  relevance_of_sort hyp.2 = relevance_of_sort s.
Proof.
  unfold P.make_rec_call_hyp.
  destruct (decompose_prod_decls ty sd) as [[locals head] r].
  destruct head; try discriminate.
  destruct (eqb kn ind.(inductive_mind)); [|discriminate].
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [|discriminate].
  destruct (apply_source_rel (locals ++ Γ) (position + #|locals|)
    (context_arguments locals 0)) as [value|]; [|discriminate].
  cbn.
  destruct (P.make_pred (locals ++ Γ)
    (offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals|)
    (skipn nuniform (firstn mib.(ind_npars) args)) (skipn mib.(ind_npars) args)
    value.(annotated_value)); [|discriminate].
  cbn. intros [= <-]. apply it_sort_of_prod_relevance.
Qed.

(** Type the declaration for a generated induction hypothesis. *)
Lemma make_rec_call_hyp_decl {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib s nuniform Γ offset position ty sd hyp :
  P.make_rec_call_hyp kn mib s nuniform Γ offset position ty sd = Some (Some hyp) ->
  typing Σ Γ hyp.1 (tSort hyp.2) ->
  on_local_decl (lift_typing typing Σ) Γ
    (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1).
Proof.
  intros generated typed. split; [exact tt|]. exists hyp.2.
  split; [exact typed|]. constructor. split; [reflexivity|].
  cbn [binder_relevance decl_name vass].
  exact (make_rec_call_hyp_relevance kn mib s nuniform Γ offset position ty sd hyp generated).
Qed.

(** * Uniform parameter agreement under context transformations *)

End SourceApplicationTyping.

(** Parameter identities travel independently of typing annotations. This
    relation states that a variable renaming preserves the identity lookup. *)

Module Export UniformArguments.
(** Agreement of recursive uniform parameters under context changes. *)


Local Lemma parameter_reference_embedding_fields refs positions depth :
  Forall (fun position => position < depth) positions ->
  parameter_reference_embedding (repeat None #|positions| ++ refs)
    (repeat None depth ++ refs) (field_renaming positions depth).
Proof.
  intros bounds i. unfold field_renaming, subst_consn.
  destruct (nth_error positions i) as [position|] eqn:found.
  - pose proof (nth_error_Some_length found) as source_bound.
    apply Forall_forall with (x := position) in bounds;
      [|exact (nth_error_In _ _ found)].
    rw !parameter_reference_prefix_lookup.
    assert (left : (position <? depth) = true) by (apply Nat.ltb_lt; exact bounds).
    assert (right : (i <? #|positions|) = true) by (apply Nat.ltb_lt; exact source_bound).
    now rw left right.
  - apply nth_error_None in found. rw !parameter_reference_prefix_lookup.
    assert (left : (depth + (i - #|positions|) <? depth) = false) by (apply Nat.ltb_ge; lia).
    assert (right : (i <? #|positions|) = false) by (apply Nat.ltb_ge; exact found).
    rw left right. f_equal. lia.
Qed.

(** Relocation preserves the uniformity of a recursive field. *)
Local Lemma uniform_field_relocate kn ninds npars refs positions depth ty :
  Forall (fun position => position < depth) positions ->
  uniform_field kn ninds npars (repeat None depth ++ refs)
    (P.relocate_fields positions depth ty) =
  uniform_field kn ninds npars (repeat None #|positions| ++ refs) ty.
Proof.
  intro bounds. rw relocate_fields_rename. apply uniform_field_rename.
  now apply parameter_reference_embedding_fields.
Qed.


(** Relate declaration-order lifting to the reversed context representation. *)
Lemma rev_eliminator_lift_context extra k fields :
  List.rev (PCUICEnvironment.lift_context extra k fields) =
    mapi (fun i d => map_decl (lift extra (i + k)) d) (List.rev fields).
Proof.
  rw mapi_rev. f_equal. rw !lift_context_indexed.
  apply map_ext_size. intros i d bound.
  replace (k + #|fields| - S i) with (#|fields| - S i + k) by lia.
  reflexivity.
Qed.

(** Combine binder insertion and universe instantiation in the uniformity check. *)
Lemma uniform_fields_insert_instance kn ninds npars near far extra fields u :
  uniform_fields kn ninds npars
    (near ++ repeat None extra ++ far)
    (List.rev (PCUICEnvironment.lift_context extra #|near| (subst_instance u fields))) =
  uniform_fields kn ninds npars (near ++ far) (List.rev fields).
Proof.
  rw rev_eliminator_lift_context uniform_fields_insert.
  change (uniform_fields kn ninds npars (near ++ far)
    (List.rev (map (subst_instance u) fields)) =
    uniform_fields kn ninds npars (near ++ far) (List.rev fields)).
  rw -map_rev. apply uniform_fields_instance.
Qed.


(** Decomposing a function field exposes exactly the reference stack used
    by the uniformity check, including local definitions. *)
Local Lemma uniform_field_decompose kn ninds npars refs ty s :
  let '(locals, head, _) := decompose_prod_decls ty s in
  uniform_field kn ninds npars refs ty =
  uniform_field kn ninds npars
    (repeat None #|locals| ++ refs) head.
Proof.
  induction ty using term_forall_list_ind in s, refs |- *;
    cbn [decompose_prod_decls]; try reflexivity.
  - specialize (IHty2 (None :: refs) sB).
    destruct (decompose_prod_decls ty2 sB) as [[locals head] r].
    cbn [uniform_field]. rw IHty2 length_app.
    cbn [length]. rw parameter_none_prefix_snoc.
    now replace (#|locals| + 1) with (S #|locals|) by lia.
  - specialize (IHty3 (None :: refs) s).
    destruct (decompose_prod_decls ty3 s) as [[locals head] r].
    cbn [uniform_field]. rw IHty3 length_app.
    cbn [length]. rw parameter_none_prefix_snoc.
    now replace (#|locals| + 1) with (S #|locals|) by lia.
  - apply IHty.
Qed.

(** Expose the recognized uniform prefix at a recursive inductive head. *)
Lemma uniform_recursive_head kn ninds npars refs ty s locals ind u args r count :
  decompose_prod_decls ty s = (locals, tInd ind u args, r) ->
  eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) ->
  count <= uniform_field kn ninds npars refs ty ->
  count <= uniform_prefix
    (repeat None #|locals| ++ refs) 0 npars args.
Proof.
  intros decomposed member checked.
  pose proof (uniform_field_decompose kn ninds npars refs ty s) as same.
  rw decomposed in same. rw same in checked.
  cbn [uniform_field] in checked.
  now rw member in checked.
Qed.

(** Commute lifting with relocation of constructor fields. *)
Local Lemma lift_relocate_fields positions depth ty :
  lift0 1 (P.relocate_fields positions depth ty) =
    P.relocate_fields (map S positions) (S depth) ty.
Proof.
  rw !relocate_fields_rename lift0_rename rename_compose.
  apply rename_ext. intro i. cbn [Basics.compose].
  symmetry. apply field_renaming_add_hypothesis.
Qed.

(** Relocate the uniform prefix supplied by a recursive field. *)
Lemma recursive_uniform_arguments_relocated kn ninds npars uniform nonuniform
    positions depth extra ty s locals ind u args r :
  Forall (fun position => position < depth) positions ->
  context_assumptions uniform <= uniform_field kn ninds npars
    (repeat None #|positions| ++
      parameter_references (List.rev nonuniform)
        (context_assumptions uniform) [] ++ repeat None extra ++
      parameter_references (List.rev uniform) 0 []) ty ->
  decompose_prod_decls (lift0 1 (P.relocate_fields positions depth ty)) s =
    (locals, tInd ind u args, r) ->
  eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) ->
  map annotation_skeleton (firstn (context_assumptions uniform) args) =
    map annotation_skeleton (context_arguments uniform (extra + (#|locals| + S depth + #|nonuniform|))).
Proof.
  intros bounded checked decomposed recursive.
  rw lift_relocate_fields in decomposed.
  set (refs := parameter_references (List.rev nonuniform)
    (context_assumptions uniform) [] ++ repeat None extra ++
    parameter_references (List.rev uniform) 0 []) in *.
  pose proof (uniform_field_relocate kn ninds npars refs (map S positions) (S depth) ty
    (field_positions_shift positions depth bounded)) as relocated.
  rw length_map in relocated. rw -relocated in checked.
  pose proof (uniform_recursive_head kn ninds npars (repeat None (S depth) ++ refs)
    _ s locals ind u args r (context_assumptions uniform)
    decomposed recursive checked) as head.
  rw app_assoc -repeat_app in head.
  exact (uniform_prefix_split_inserted uniform nonuniform args npars
    (#|locals| + S depth) extra head).
Qed.

(** Relocate canonical arguments referring to the outer context. *)
Lemma relocate_context_arguments_outer ctx offset positions depth :
  #|positions| <= offset ->
  map (P.relocate_fields positions depth) (context_arguments ctx offset) =
    context_arguments ctx (depth + (offset - #|positions|)).
Proof.
  intro outside. rw !context_arguments_mapi map_rev map_flat_map.
  f_equal. apply flat_map_ext. intros [i d]. cbn [fst snd].
  destruct d.(decl_body); cbn [map]; [reflexivity|].
  rw relocate_fields_rename. cbn [rename]. unfold field_renaming.
  rw (subst_consn_ge (l := positions) (i := offset + i)
    (σ := Nat.add depth) ltac:(lia)).
  f_equal. f_equal. lia.
Qed.


(** Every assumption encountered by the transformed constructor traversal
    inherits the block's uniformity bound, with the inserted binders marked
    as having no parameter identity. *)
Lemma count_uniform_parameters_transformed_field kn mib component ctor u uniform nonuniform
    extra prefix d rest :
  In component mib.(ind_bodies) -> In ctor component.(ind_ctors) ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  List.rev (PCUICEnvironment.lift_context extra #|nonuniform| (subst_instance u ctor.(cstr_args))) =
    prefix ++ d :: rest -> d.(decl_body) = None ->
  context_assumptions uniform <= uniform_field kn #|mib.(ind_bodies)| mib.(ind_npars)
    (repeat None #|prefix| ++
      parameter_references (List.rev nonuniform)
        (context_assumptions uniform) [] ++ repeat None extra ++
      parameter_references (List.rev uniform) 0 []) d.(decl_type).
Proof.
  intros member constructor partition count fields assumption.
  apply (uniform_fields_selected_bound kn #|mib.(ind_bodies)| mib.(ind_npars)
    (parameter_references (List.rev nonuniform)
      (context_assumptions uniform) [] ++ repeat None extra ++
      parameter_references (List.rev uniform) 0 [])
    prefix d rest (context_assumptions uniform) assumption).
  rw -fields.
  pose proof (uniform_fields_insert_instance kn #|mib.(ind_bodies)| mib.(ind_npars)
    (parameter_references (List.rev nonuniform)
      (context_assumptions uniform) [])
    (parameter_references (List.rev uniform) 0 []) extra ctor.(cstr_args) u)
    as transformed.
  rw parameter_references_length List.length_rev in transformed.
  cbn [length] in transformed. rw Nat.add_0_r in transformed.
  rw transformed (parameter_references_instantiated_partition mib.(ind_params) u
    uniform nonuniform partition) count.
  exact (count_uniform_parameters_constructor kn mib component ctor member constructor).
Qed.

(** * Recursive universe-instance agreement from the syntax restriction *)

End UniformArguments.

(** Recursive heads retain the block instance through field relocation.
    The source restriction supplies this agreement; consistent instantiation
    transports it to the generated telescope. *)

Module Export RecursiveInstances.
(** Universe instances of recursive constructor fields. *)

(** A recursive field has the block's universe instance at its head.
    Product codomains, let bodies and lifts are transparent for this check. *)
Fixpoint recursive_head_instance kn (u : Instance.t) (ty : term) : Prop :=
  match ty with
  | tProd _ _ _ _ body | tLetIn _ _ _ _ body _
  | tUp _ _ body | tUpA _ _ body => recursive_head_instance kn u body
  | tInd ind instance _ => eqb kn ind.(inductive_mind) -> instance = u
  | _ => True
  end.

(** Direct field-head instances, used when constructing recursive calls. *)
Definition constructor_recursive_instances kn u (fields : context) :=
  All (fun field => field.(decl_body) = None ->
    recursive_head_instance kn u field.(decl_type)) fields.

(** A recursive field head is among the occurrences checked in its type. *)
Local Lemma checked_recursive_head_instance kn u ty :
  check_recursive_instances kn u ty = true -> recursive_head_instance kn u ty.
Proof.
  induction ty using term_forall_list_ind;
    cbn [check_recursive_instances recursive_head_instance]; intro checked;
    try exact I; try solve [auto].
  - intro own. move/andP: checked => [checked _].
    rw own in checked. now apply eqb_eq.
Qed.

(** Extract recursive-instance checks for fields and conclusion from a checked telescope. *)
Local Lemma checked_constructor_telescope kn u fields :
  forall s conclusion,
  check_recursive_instances kn u (it_mkProd_or_LetIn fields s conclusion) = true ->
  ((check_recursive_instances kn u conclusion = true) *
   constructor_recursive_instances kn u fields)%type.
Proof.
  induction fields as [|[na [value|] A sd] fields ih]; intros s conclusion checked.
  - split; [exact checked|constructor].
  - destruct (ih _ _ checked) as [head tail].
    split; [exact (proj2 (andb_prop _ _ head))|].
    constructor; [discriminate|exact tail].
  - destruct (ih _ _ checked) as [head tail].
    move/andP: head => [domain codomain].
    split; [exact codomain|].
    constructor; [intros _; exact (checked_recursive_head_instance _ _ _ domain)|exact tail].
Qed.

(** Recover the check for the stored fields from the complete constructor
    type, using the formation rule's equality for the constructor telescope. *)
Local Lemma local_constructor_recursive_instances {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib
    (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    (source_recursive_instances : recursive_instances_are_abstract kn mib)
    i body j ctor
    (selected : nth_error mib.(ind_bodies) i = Some body)
    (constructed : nth_error body.(ind_ctors) j = Some ctor) :
  constructor_recursive_instances kn (abstract_ind_instance mib) ctor.(cstr_args).
Proof.
  pose proof (component_formed := nth_error_alli selected (onInductives formed)).
  cbn in component_formed.
  destruct (All2_nth_error_Some j ctor (onConstructors component_formed) constructed)
    as [sorts [_ ctor_formed]].
  pose proof (checked := nth_error_all constructed (nth_error_all selected source_recursive_instances)).
  change (check_recursive_instances kn (abstract_ind_instance mib) ctor.(cstr_type) = true) in checked.
  rewrite (cstr_eq ctor_formed) in checked.
  exact (snd (checked_constructor_telescope kn (abstract_ind_instance mib) _ _ _
    (fst (checked_constructor_telescope kn (abstract_ind_instance mib) _ _ _ checked)))).
Qed.

(** Instantiate the universe instance of a recursive field head. *)
Local Lemma recursive_head_instance_instantiate kn v ty u :
  recursive_head_instance kn v ty ->
  recursive_head_instance kn (subst_instance_instance u v) (subst_instance u ty).
Proof.
  induction ty using term_forall_list_ind;
    cbn [subst_instance subst_instance_constr recursive_head_instance]; intro valid; try exact I.
  - now apply IHty2.
  - now apply IHty3.
  - intro same. now rw (valid same).
  - exact (IHty valid).
  - exact (IHty2 valid).
Qed.

(** All instantiated recursive fields use the block's chosen instance. *)
Lemma constructor_fields_recursive_instances {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib u
    (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    (source_recursive_instances : recursive_instances_are_abstract kn mib)
    (instance : consistent_instance_ext Σ mib.(ind_universes) u)
    i k ctor (member : In (i, k, ctor) (P.constructors mib)) :
  All (fun d => d.(decl_body) = None -> recursive_head_instance kn u d.(decl_type))
    (subst_instance u ctor.(cstr_args)).
Proof.
  apply (Forall_All (P := fun d => d.(decl_body) = None ->
    recursive_head_instance kn u d.(decl_type)) _ (fun _ proof => proof)).
  destruct (constructors_member mib i k ctor member) as [body [selected constructed]].
  pose proof (local_constructor_recursive_instances Σ _ _ formed source_recursive_instances _ _ _ _
    selected constructed) as fields.
  apply (All_Forall (Q := fun d => d.(decl_body) = None ->
    recursive_head_instance kn (abstract_ind_instance mib) d.(decl_type))
    _ (fun _ proof => proof)) in fields.
  pose proof (subst_instance_id_mdecl Σ u mib instance) as same.
  change (subst_instance_instance u (abstract_ind_instance mib) = u) in same.
  change (Forall (fun d => d.(decl_body) = None -> recursive_head_instance kn u d.(decl_type))
    (map (subst_instance_decl u) ctor.(cstr_args))).
  apply Forall_map. eapply Forall_impl; [exact fields|].
  intros [na [value|] A sd] valid absent; cbn in *; [discriminate|].
  pose proof (recursive_head_instance_instantiate kn (abstract_ind_instance mib) A u
    (valid eq_refl)) as instantiated.
  now rw same in instantiated.
Qed.

(** Renaming preserves the universe instance of a recursive head. *)
Lemma recursive_head_instance_rename kn u ty f :
  recursive_head_instance kn u (rename f ty) = recursive_head_instance kn u ty.
Proof.
  induction ty using term_forall_list_ind in f |- *;
    cbn [rename recursive_head_instance]; try reflexivity.
  - apply IHty2.
  - apply IHty3.
  - apply IHty.
  - apply IHty2.
Qed.

(** Expose recursive-instance agreement after telescope decomposition. *)
Lemma recursive_head_instance_decompose kn u ty sd :
  let '(_, head, _) := decompose_prod_decls ty sd in
  recursive_head_instance kn u ty = recursive_head_instance kn u head.
Proof.
  induction ty using term_forall_list_ind in sd |- *;
    cbn [decompose_prod_decls]; try reflexivity.
  - specialize (IHty2 sB).
    destruct (decompose_prod_decls ty2 sB) as [[locals head] r]. exact IHty2.
  - specialize (IHty3 sd).
    destruct (decompose_prod_decls ty3 sd) as [[locals head] r]. exact IHty3.
  - apply IHty.
Qed.

(** Recover instance agreement for a selected relocated field. *)
Lemma recursive_head_instance_field_lookup kn u positions depth ty :
  recursive_head_instance kn u (lift0 1 (P.relocate_fields positions depth ty)) =
    recursive_head_instance kn u ty.
Proof.
  rw lift_rename recursive_head_instance_rename relocate_fields_rename.
  apply recursive_head_instance_rename.
Qed.

Local Lemma check_uniform_field_lifts_decompose Σ kn ninds u count ty sd :
  let '(_, head, _) := decompose_prod_decls ty sd in
  check_uniform_field_lifts Σ kn ninds u count ty =
  check_uniform_field_lifts Σ kn ninds u count head.
Proof.
  induction ty using term_forall_list_ind in sd |- *;
    cbn [decompose_prod_decls]; try reflexivity.
  - specialize (IHty2 sB).
    destruct (decompose_prod_decls ty2 sB) as [[locals head] r]. exact IHty2.
  - specialize (IHty3 sd).
    destruct (decompose_prod_decls ty3 sd) as [[locals head] r]. exact IHty3.
  - apply IHty.
Qed.

(** Collect the universe instance and lift checks used to type a recursive call. *)
Definition recursive_field_checks Σ kn mib u ty :=
  recursive_head_instance kn u ty /\
  check_uniform_field_lifts Σ kn #|mib.(ind_bodies)| u (count_uniform_parameters kn mib) ty = true.

Lemma recursive_field_checks_rename Σ kn mib u ty f :
  recursive_field_checks Σ kn mib u (rename f ty) <-> recursive_field_checks Σ kn mib u ty.
Proof.
  unfold recursive_field_checks.
  now rw recursive_head_instance_rename check_uniform_field_lifts_rename.
Qed.

Lemma recursive_field_checks_decompose Σ kn mib u ty sd :
  let '(_, head, _) := decompose_prod_decls ty sd in
  recursive_field_checks Σ kn mib u ty <-> recursive_field_checks Σ kn mib u head.
Proof.
  pose proof (recursive_head_instance_decompose kn u ty sd) as instance.
  pose proof (check_uniform_field_lifts_decompose Σ kn #|mib.(ind_bodies)| u
    (count_uniform_parameters kn mib) ty sd) as lifts.
  destruct (decompose_prod_decls ty sd) as [[locals head] sort].
  unfold recursive_field_checks. now rw instance lifts.
Qed.

Lemma recursive_field_checks_ind Σ kn mib u i args :
  i < #|mib.(ind_bodies)| ->
  recursive_field_checks Σ kn mib u (tInd (mkInd kn i) u args) ->
  All (fun a => trivial_parameter_lifts Σ a = true)
    (firstn (count_uniform_parameters kn mib) args).
Proof.
  intros bound [_ lifts].
  cbn [check_uniform_field_lifts inductive_mind inductive_ind] in lifts.
  have at_i : (i <? #|mib.(ind_bodies)|) = true by now apply Nat.ltb_lt.
  rw eqb_refl at_i /= eqb_refl in lifts.
  exact (forallb_All _ _ lifts).
Qed.

Local Lemma check_uniform_field_lifts_instance {cf : checker_flags}
    Σ Σ' kn ninds v count ty u :
  valid_constraints (global_ext_constraints Σ') (subst_instance_cstrs u (global_ext_constraints Σ)) ->
  recursive_head_instance kn v ty ->
  check_uniform_field_lifts Σ kn ninds v count ty = true ->
  check_uniform_field_lifts Σ' kn ninds (subst_instance_instance u v) count
    (subst_instance u ty) = true.
Proof.
  intros constraints. induction ty using term_forall_list_ind;
    cbn [subst_instance subst_instance_constr recursive_head_instance check_uniform_field_lifts];
    try solve [intros; eauto].
  match goal with
  | |- context [eqb kn (inductive_mind ?i)] =>
    destruct (eqb kn (inductive_mind i)) eqn:own; [|auto];
    destruct (inductive_ind i <? ninds) eqn:component
  end; cbn; try solve [intros; reflexivity].
  intros same. specialize (same eq_refl). subst.
  rw !eqb_refl.
  rw firstn_map forallb_map.
  intros checked. apply forallb_forall. intros t member.
  eapply (@trivial_parameter_lifts_instance cf Σ Σ' u constraints).
  exact (proj1 (forallb_forall _ _) checked t member).
Qed.

Lemma constructor_fields_recursive_checks {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (wfΣ : wf Σ) kn mib u
    (declared : declared_minductive Σ kn mib)
    (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    (source_recursive_instances : recursive_instances_are_abstract kn mib)
    (instance : consistent_instance_ext Σ mib.(ind_universes) u)
    i k ctor (member : In (i, k, ctor) (P.constructors mib)) :
  All (fun d => d.(decl_body) = None -> recursive_field_checks Σ kn mib u d.(decl_type))
    (subst_instance u ctor.(cstr_args)).
Proof.
  pose proof (constructor_fields_recursive_instances Σ kn mib u formed
    source_recursive_instances instance i k ctor member) as instances.
  assert (checked : forall d, In d ctor.(cstr_args) -> d.(decl_body) = None ->
    recursive_field_checks (Σ.1, mib.(ind_universes)) kn mib (abstract_ind_instance mib) d.(decl_type)).
  { intros d in_args assumption.
    destruct (constructors_member mib i k ctor member) as [body [selected constructed]].
    pose proof (local_constructor_recursive_instances Σ kn mib formed source_recursive_instances
      i body k ctor selected constructed) as raw_instances.
    split.
    { apply In_nth_error in in_args as [j found]. exact (nth_error_all found raw_instances assumption). }
    destruct (on_inductive_positive formed) as [staged|[accepted]].
    - pose proof (f_equal (fun block => nth_error block.(ind_bodies) i) staged) as empty.
      cbn [arities_decl ind_bodies] in empty.
      rw nth_error_map selected in empty. injection empty as erased.
      rw -erased in constructed. destruct k; discriminate constructed.
    - eapply checked_uniform_field_lifts; try eassumption; eauto using nth_error_In.
      exact (proj2 (andb_prop _ _ accepted)). }
  pose proof (subst_instance_id_mdecl Σ u mib instance) as same.
  change (subst_instance_instance u (abstract_ind_instance mib) = u) in same.
  apply (Forall_All _ (fun _ proof => proof)).
  apply Forall_forall. intros d member_d absent.
  pose proof ((proj1 (Forall_forall _ _) (All_Forall _ (fun _ proof => proof) instances))
    d member_d absent) as valid. split; [exact valid|].
  change (In d (map (subst_instance_decl u) ctor.(cstr_args))) in member_d.
  apply in_map_iff in member_d as [raw [<- raw_member]].
  specialize (checked raw raw_member).
  destruct raw as [na [value|] A sd]; cbn [subst_instance_decl map_decl decl_body] in absent;
    [discriminate|].
  destruct (checked eq_refl) as [raw_instance raw_lifts].
  pose proof (consistent_instance_valid_constraints Σ.1 mib.(ind_universes) u Σ.2
    (declared_inductive_wf_ext_wk Σ mib kn wfΣ declared) instance) as constraints.
  pose proof (check_uniform_field_lifts_instance (Σ.1, mib.(ind_universes)) Σ kn
    #|mib.(ind_bodies)| (abstract_ind_instance mib) (count_uniform_parameters kn mib)
    A u constraints raw_instance raw_lifts) as instantiated.
  now rw same in instantiated.

Qed.

End RecursiveInstances.

(** * Typing constructor fields and induction hypotheses *)

Module Export ConstructorMethodTyping.
(** Typing constructor methods from relocated fields and motives. *)

Local Lemma relocated_recursive_hypothesis_decl {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    kn u mib s uniform nonuniform
    ctors ctx positions d hyp :
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let target := map_decl (P.relocate_fields positions #|ctx|) d in
  let prefix := target :: ctx ++ PCUICEnvironment.lift_context extra 0 nonuniform ++ ctors in
  let Γ := prefix ++ preds ++ uniform in
  wf Σ -> declared_minductive Σ kn mib -> wf_local Σ Γ ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  (forall i component, nth_error mib.(ind_bodies) i = Some component ->
    assumption_context (P.get_indices u component ++ nonuniform)) ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  context_assumptions uniform <= mib.(ind_npars) ->
  Forall (fun position => position < #|ctx|) positions ->
  recursive_field_checks Σ kn mib u d.(decl_type) ->
  context_assumptions uniform <= uniform_field kn #|mib.(ind_bodies)| mib.(ind_npars)
    (repeat None #|positions| ++
      parameter_references (List.rev nonuniform)
        (context_assumptions uniform) [] ++ repeat None extra ++
      parameter_references (List.rev uniform) 0 []) d.(decl_type) ->
  P.make_rec_call_hyp kn mib s (context_assumptions uniform) Γ
    (#|nonuniform| + #|ctors| + S #|ctx|) 0 (lift0 1 target.(decl_type)) target.(decl_sort) =
    Some (Some hyp) ->
  on_local_decl (lift_typing typing Σ) Γ
    (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1).
Proof.
  intros extra preds target prefix Γ wfΣ declared local partition assumptions count bound bounded instances
    checked generated.
  apply (make_rec_call_hyp_decl Σ kn mib s (context_assumptions uniform) Γ
    (#|nonuniform| + #|ctors| + S #|ctx|) 0 _ _ hyp generated).
  pose proof generated as shape. unfold P.make_rec_call_hyp in shape.
  destruct (decompose_prod_decls (lift0 1 target.(decl_type)) target.(decl_sort))
    as [[locals head] r] eqn:decomposed.
  destruct head; try discriminate.
  destruct (eqb kn ind.(inductive_mind)) eqn:mind; [|discriminate].
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected;
    [|discriminate].
  assert (looked_up : recursive_field_checks Σ kn mib u (lift0 1 target.(decl_type))).
  { unfold target. cbn [map_decl decl_type].
    rw lift_rename relocate_fields_rename.
    apply recursive_field_checks_rename, recursive_field_checks_rename. exact instances. }
  pose proof (recursive_field_checks_decompose Σ kn mib u (lift0 1 target.(decl_type))
    target.(decl_sort)) as head_checks.
  rw decomposed in head_checks.
  have checked_head := proj1 head_checks looked_up.
  have same_instance := (proj1 checked_head) mind. subst ui.
  assert (recursive : eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? #|mib.(ind_bodies)|)).
  { rw mind. apply Nat.ltb_lt. exact (nth_error_Some_length selected). }
  pose proof (recursive_uniform_arguments_relocated kn #|mib.(ind_bodies)| mib.(ind_npars)
    uniform nonuniform positions #|ctx| extra d.(decl_type) d.(decl_sort)
    locals ind u args r bounded checked decomposed recursive) as parameters.
  destruct ind as [mind_name i]. cbn [inductive_mind inductive_ind] in mind, selected, decomposed, parameters.
  apply eqb_eq in mind. subst mind_name.
  assert (prefix_length : #|prefix| = #|nonuniform| + #|ctors| + S #|ctx|).
  { unfold prefix. cbn [length]. rw !length_app (lift_context_length extra 0 nonuniform). lia. }
  assert (agreement : map annotation_skeleton (firstn (context_assumptions uniform) args) =
    map annotation_skeleton (context_arguments uniform (#|locals| + #|prefix| + #|mib.(ind_bodies)|))).
  { rw parameters prefix_length. unfold extra. do 2 f_equal. lia. }
  eapply (make_rec_call_hyp_typing_same_instance Σ kn u mib s uniform nonuniform prefix
    0 target locals i component args r hyp);
    [exact wfΣ|exact declared|exact selected|exact local|exact partition|exact (assumptions _ _ selected)|
     exact bound|reflexivity|exact decomposed| |exact agreement|].
  - rewrite count. eapply recursive_field_checks_ind; [eapply nth_error_Some_length; exact selected|].
    exact checked_head.
  - now rw prefix_length.
Qed.

(** Initialize field relocation before any fields or hypotheses have been inserted. *)
Local Lemma field_embedding_initial {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ :
  wf_local Σ Γ -> renaming xpredT Σ Γ Γ (field_renaming [] 0).
Proof.
  intro local. split; [exact local|].
  eapply (urenaming_ext xpredT xpredT Γ Γ ren_id (field_renaming [] 0));
    [reflexivity| |].
  - intro i. unfold field_renaming. rw subst_consn_nil. reflexivity.
  - apply urenaming_sorts_eq. apply All2_refl. intro d. repeat split; reflexivity.
Qed.

(** The field traversal's structural typing proof. Its only field-specific
    extra condition is agreement of recursive universe instances; uniformity
    and hypothesis typing are derived from the constructor metadata. *)
Local Lemma make_constructor_fields_embedding {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    kn u mib s uniform nonuniform
    ctors component ctor fields positions :
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let original := List.rev (PCUICEnvironment.lift_context extra #|nonuniform| (subst_instance u
    ctor.(cstr_args))) in
  let base := PCUICEnvironment.lift_context extra 0 nonuniform ++ ctors ++ preds ++ uniform in
  wf Σ -> declared_minductive Σ kn mib ->
  In component mib.(ind_bodies) -> In ctor component.(ind_ctors) ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  (forall i body, nth_error mib.(ind_bodies) i = Some body ->
    assumption_context (P.get_indices u body ++ nonuniform)) ->
  wf_local Σ (List.rev original ++ base) ->
  All (fun d => d.(decl_body) = None -> recursive_field_checks Σ kn mib u d.(decl_type)) original ->
  P.make_args_and_rec_calls kn mib s (context_assumptions uniform)
    (#|nonuniform| + #|ctors|) base original [] [] = Some (fields, positions) ->
  renaming xpredT Σ (List.rev original ++ base) (fields ++ base)
    (field_renaming positions #|fields|).
Proof.
  intros extra preds original base wfΣ declared member constructor partition count assumptions source
    instances generated.
  pose proof (count_uniform_parameters_bound kn mib) as bound. rw -count in bound.
  assert (hypotheses : forall prefix d rest ctx positions hyp,
    original = prefix ++ d :: rest -> d.(decl_body) = None ->
    #|positions| = #|prefix| -> Forall (fun position => position < #|ctx|) positions ->
    renaming xpredT Σ (d :: List.rev prefix ++ base)
      (map_decl (P.relocate_fields positions #|ctx|) d :: ctx ++ base)
      (field_renaming (0 :: map S positions) (S #|ctx|)) ->
    P.make_rec_call_hyp kn mib s (context_assumptions uniform)
      (map_decl (P.relocate_fields positions #|ctx|) d :: ctx ++ base)
      (#|nonuniform| + #|ctors| + S #|ctx|) 0
      (lift0 1 (map_decl (P.relocate_fields positions #|ctx|) d).(decl_type))
      (map_decl (P.relocate_fields positions #|ctx|) d).(decl_sort) = Some (Some hyp) ->
    on_local_decl (lift_typing typing Σ)
      (map_decl (P.relocate_fields positions #|ctx|) d :: ctx ++ base)
      (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1)).
  { intros prefix d rest ctx stored hyp selected assumption size bounded embedding made.
    pose proof instances as all_instances. rw selected in all_instances.
    pose proof (All_app all_instances).2 as tail_instances.
    assert (instance : recursive_field_checks Σ kn mib u d.(decl_type)).
    { inversion tail_instances; subst. auto. }
    pose proof (count_uniform_parameters_transformed_field kn mib component ctor u uniform nonuniform
      extra prefix d rest member constructor partition count selected assumption) as checked.
    rw -size in checked.
    pose proof (relocated_recursive_hypothesis_decl Σ kn u mib s uniform nonuniform
      ctors ctx stored d hyp) as typed.
    cbn beta zeta in typed. cbn [app] in typed. rw -!app_assoc in typed.
    exact (typed wfΣ declared embedding.1 partition assumptions count bound bounded
      instance checked made). }
  pose proof (make_args_and_rec_calls_embedding Σ kn mib s (context_assumptions uniform)
    (#|nonuniform| + #|ctors|) base original base wfΣ hypotheses
    original [] [] [] fields positions) as traversal.
  cbn [List.rev app length] in traversal.
  apply traversal; [reflexivity|reflexivity|constructor|exact source| |exact generated].
  apply field_embedding_initial. exact (All_local_env_app_inv source).1.
Qed.

(** Recover well-formedness of the stored constructor field telescope. *)
Lemma constructor_fields_source_wf {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn i k mib component ctor u
    uniform nonuniform extra :
  wf Σ -> declared_constructor Σ (mkInd kn i, k) mib component ctor ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  wf_local Σ (extra ++ uniform) ->
  wf_local Σ (PCUICEnvironment.lift_context #|extra| #|nonuniform| (subst_instance u ctor.(cstr_args)) ++
    PCUICEnvironment.lift_context #|extra| 0 nonuniform ++ extra ++ uniform).
Proof.
  intros wfΣ declared instance partition outer.
  assert (lookup : lookup_env Σ.1 kn = Some (InductiveDecl mib)).
  { pose proof (proj1 (proj1 declared)) as lookup.
    unshelve eapply declared_minductive_to_gen in lookup; tea. }
  pose proof (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) declared) as telescope.
  assert (source : wf_local Σ (subst_instance u (mib.(ind_params) ,,, ctor.(cstr_args)))).
  { eapply wf_local_subst_instance_decl; [exact wfΣ|exact lookup|exact telescope|exact instance]. }
  change (wf_local Σ (map (subst_instance u) (ctor.(cstr_args) ++ mib.(ind_params)))) in source.
  rw map_app in source.
  change (wf_local Σ (subst_instance u ctor.(cstr_args) ++ subst_instance u mib.(ind_params))) in source.
  rw partition app_assoc in source.
  pose proof (weakening_wf_local (wfΣ := wfΣ) (Γ := uniform)
    (Γ' := subst_instance u ctor.(cstr_args) ++ nonuniform) (Γ'' := extra) source outer) as weakened.

  rw lift_context_app Nat.add_0_r in weakened.
  unfold app_context in weakened. now rw -!app_assoc in weakened.
Qed.

(** Embed the declared constructor fields into the generated method context. *)
Local Lemma make_constructor_fields_declared_embedding {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    kn i k u mib s uniform nonuniform
    ctors component ctor fields positions :
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let original := List.rev (PCUICEnvironment.lift_context extra #|nonuniform| (subst_instance u
    ctor.(cstr_args))) in
  let base := PCUICEnvironment.lift_context extra 0 nonuniform ++ ctors ++ preds ++ uniform in
  wf Σ -> declared_constructor Σ (mkInd kn i, k) mib component ctor ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  (forall j body, nth_error mib.(ind_bodies) j = Some body ->
    assumption_context (P.get_indices u body ++ nonuniform)) ->
  wf_local Σ (ctors ++ preds ++ uniform) ->
  All (fun d => d.(decl_body) = None -> recursive_field_checks Σ kn mib u d.(decl_type)) original ->
  P.make_args_and_rec_calls kn mib s (context_assumptions uniform)
    (#|nonuniform| + #|ctors|) base original [] [] = Some (fields, positions) ->
  renaming xpredT Σ (List.rev original ++ base) (fields ++ base)
    (field_renaming positions #|fields|).
Proof.
  intros extra preds original base wfΣ declared instance partition count assumptions outer instances
    generated.
  assert (source : wf_local Σ (List.rev original ++ base)).
  { pose proof (constructor_fields_source_wf Σ kn i k mib component ctor u
      uniform nonuniform (ctors ++ preds) wfΣ declared instance partition) as wellformed.
    rw -app_assoc in wellformed. specialize (wellformed outer).
    rw length_app in wellformed. unfold preds in wellformed.
    rw make_pred_context_length in wellformed.
    replace (#|ctors| + #|mib.(ind_bodies)|) with extra in wellformed by (unfold extra; lia).
    unfold original, base. rw List.rev_involutive.
    exact wellformed. }
  eapply (make_constructor_fields_embedding Σ); [exact wfΣ|exact (proj1 (proj1
    declared))| | |
    exact partition|exact count|exact assumptions|exact source|exact instances|exact generated].
  - eapply nth_error_In. exact (proj2 (proj1 declared)).
  - eapply nth_error_In. exact (proj2 declared).
Qed.

(** * Typing constructor nodes and methods *)

(** A constructor applied to its own assumption variables has the declared
    conclusion in its complete parameter/field context. Local definitions
    need conversion because the node's result substitutes their bodies. *)
Local Lemma constructor_self_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) ind k mib component ctor u :
  wf Σ -> declared_constructor Σ (ind, k) mib component ctor ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  let Δ := cstr_telescope ind mib ctor u in
  typing Σ Δ (tConstruct ind k u (context_arguments Δ 0))
    (subst_instance u (cstr_concl ind.(inductive_mind) mib ind.(inductive_ind) ctor)).
Proof.
  intros wfΣ declared instance Δ.
  pose proof (conv_boundary_cstr_conclusion (wfΣ := wfΣ) (Γ := [])
    localenv_nil declared instance) as sorted.
  rw app_context_nil_l in sorted.
  pose proof (typing_wf_local sorted) as local.
  pose proof (ctx_inst_closed_self (wfΣ := wfΣ) (Γ := []) local localenv_nil) as arguments.
  rw app_context_nil_l in arguments. unfold to_extended_list in arguments.
  rw -context_arguments_extended in arguments.
  pose proof (type_Construct Σ Δ ind k u (context_arguments Δ 0) mib component ctor
    local declared instance arguments) as typed.
  pose proof (unfolded_context_substitution_self Δ) as substitution.
  rw (closed_ctx_lift #|Δ| 0 Δ (closed_wf_local wfΣ local)) in substitution.
  unfold to_extended_list in substitution. rw -context_arguments_extended in substitution.
  rw -(cstr_concl_subst instance substitution) in typed.
  pose proof (subject_closed sorted) as closed.
  pose proof (unfold_local_definitions_parameter_substitution Δ []
    (subst_instance u (cstr_concl ind.(inductive_mind) mib ind.(inductive_ind) ctor))) as unfolded.
  cbn [length] in unfolded. rw Nat.add_0_r in unfolded. specialize (unfolded closed).
  cbn [map] in unfolded. rw app_nil_r subst_empty in unfolded.
  rw unfolded in typed.
  pose proof (typing_unfolded_local_type Σ [] Δ
    (tConstruct ind k u (context_arguments Δ 0))
    (subst_instance u (cstr_concl ind.(inductive_mind) mib ind.(inductive_ind) ctor))
    (subst_instance_sort u component.(ind_sort)) wfΣ) as convert.
  rw app_nil_r in convert. exact (convert local sorted typed).
Qed.

(** Instantiate the constructor conclusion at the chosen universe instance. *)
Local Lemma constructor_conclusion_instance {cf : checker_flags} (Σ : global_env_ext)
    ind mib ctor u :
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u (cstr_concl ind.(inductive_mind) mib ind.(inductive_ind) ctor) =
  tInd ind u
    (context_arguments (subst_instance u mib.(ind_params))
      #|subst_instance u ctor.(cstr_args)| ++ subst_instance u ctor.(cstr_indices)).
Proof.
  intro instance. destruct ind as [kn i]. unfold cstr_concl.
  cbn -[subst_instance_instance abstract_ind_instance].
  pose proof (subst_instance_id_mdecl Σ u mib instance) as same_instance.
  change (subst_instance_instance u (abstract_ind_instance mib) = u) in same_instance.
  rw same_instance map_app PCUICUnivSubst.map_subst_instance_to_extended_list_k.
  rw context_arguments_extended PCUICLiftSubst.map_subst_instance_to_extended_list_k
    subst_instance_length. reflexivity.
Qed.


(** Type the constructor applied to canonical parameters and fields. *)
Local Lemma constructor_self_split_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn i k mib component ctor u uniform nonuniform :
  wf Σ -> declared_constructor Σ (mkInd kn i, k) mib component ctor ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  let args := subst_instance u ctor.(cstr_args) in
  let params := context_arguments uniform (#|args| + #|nonuniform|) ++
    context_arguments nonuniform #|args| in
  typing Σ (args ++ nonuniform ++ uniform)
    (tConstruct (mkInd kn i) k u (params ++ context_arguments args 0))
    (tInd (mkInd kn i) u (params ++ subst_instance u ctor.(cstr_indices))).
Proof.
  intros wfΣ declared instance partition args params.
  pose proof (constructor_self_typing Σ (mkInd kn i) k mib component ctor u
    wfΣ declared instance) as typed.
  cbn beta zeta in typed.
  rw (constructor_conclusion_instance Σ (mkInd kn i) mib ctor u instance) in typed.
  unfold cstr_telescope, app_context in typed. rw partition in typed.
  rw !context_arguments_app in typed. cbn [Nat.add] in typed.
  unfold params, args. exact typed.
Qed.

(** Type the constructor after inserting additional context declarations. *)
Local Lemma constructor_inserted_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn i k mib component ctor u uniform nonuniform extra :
  wf Σ -> declared_constructor Σ (mkInd kn i, k) mib component ctor ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  wf_local Σ (extra ++ uniform) ->
  let args := subst_instance u ctor.(cstr_args) in
  let params := context_arguments uniform (#|extra| + (#|args| + #|nonuniform|)) ++
    context_arguments nonuniform #|args| in
  typing Σ (PCUICEnvironment.lift_context #|extra| #|nonuniform| args ++
    PCUICEnvironment.lift_context #|extra| 0 nonuniform ++ extra ++ uniform)
    (tConstruct (mkInd kn i) k u (params ++ context_arguments args 0))
    (tInd (mkInd kn i) u (params ++
      map (lift #|extra| (#|args| + #|nonuniform|)) (subst_instance u ctor.(cstr_indices)))).
Proof.
  intros wfΣ declared instance partition local args params.
  pose proof (constructor_self_split_typing Σ kn i k mib component ctor u uniform nonuniform
    wfΣ declared instance partition) as source.
  cbn beta zeta in source. fold args in source. rw app_assoc in source.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := uniform)
    (Γ' := args ++ nonuniform) (Γ'' := extra) local source) as typed.
  rw length_app in typed. cbn [lift] in typed. rw !map_app in typed.
  rw (lift_context_arguments_above uniform (#|args| + #|nonuniform|)
    #|extra| (#|args| + #|nonuniform|) ltac:(lia)) in typed.
  rw (lift_context_arguments_below nonuniform #|args| #|extra|
    (#|args| + #|nonuniform|) ltac:(lia)) in typed.
  rw (lift_context_arguments_below args 0 #|extra|
    (#|args| + #|nonuniform|) ltac:(lia)) in typed.
  unfold params.
  unfold app_context in typed. rw lift_context_app Nat.add_0_r -!app_assoc in typed.
  rw -!app_assoc. exact typed.
Qed.

(** Rename canonical field arguments using their recorded positions. *)
Local Lemma context_arguments_rename_recorded ctx positions f :
  #|positions| = #|ctx| ->
  (forall i position, nth_error positions i = Some position -> f i = position) ->
  map (rename f) (context_arguments ctx 0) =
    List.rev (flat_map (fun di =>
      match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
      (combine ctx positions)).
Proof.
  induction ctx as [|d ctx ih] in positions, f |- *.
  - destruct positions; [reflexivity|cbn; discriminate].
  - destruct positions as [|position positions]; [cbn; discriminate|].
    intros size assigned. cbn [length] in size.
    assert (shifted : map (rename f) (map (lift0 1) (context_arguments ctx 0)) =
      map (rename (fun i => f (S i))) (context_arguments ctx 0)).
    { rw map_map. apply map_ext. intro t. rw lift0_rename rename_compose. reflexivity. }
    specialize (ih positions (fun i => f (S i)) ltac:(lia)
      (fun i p found => assigned (S i) p found)).
    rw context_arguments_cons. destruct d as [na [value|] A sd];
      cbn [decl_body combine flat_map fst snd List.rev app].
    + now rw shifted ih.
    + rw map_app shifted ih. cbn [map rename].
      now rw (assigned 0 position eq_refl).
Qed.

(** Relocate the constructor field arguments to their generated positions. *)
Lemma relocate_context_arguments_fields ctx positions depth :
  #|positions| = #|ctx| ->
  map (P.relocate_fields positions depth) (context_arguments ctx 0) =
    List.rev (flat_map (fun di =>
      match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
      (combine ctx positions)).
Proof.
  intro size.
  transitivity (map (rename (field_renaming positions depth)) (context_arguments ctx 0)).
  - apply map_ext. intro t. apply relocate_fields_rename.
  - apply context_arguments_rename_recorded; [exact size|].
    intros i position found. unfold field_renaming, subst_consn. now rw found.
Qed.

(** Distribute field relocation over an inductive application. *)
Local Lemma relocate_fields_ind positions depth ind u args :
  P.relocate_fields positions depth (tInd ind u args) =
    tInd ind u (map (P.relocate_fields positions depth) args).
Proof. unfold P.relocate_fields. cbn [lift subst]. rw map_map. reflexivity. Qed.

(** Distribute field relocation over a constructor application. *)
Local Lemma relocate_fields_construct positions depth ind k u args :
  P.relocate_fields positions depth (tConstruct ind k u args) =
    tConstruct ind k u (map (P.relocate_fields positions depth) args).
Proof. unfold P.relocate_fields. cbn [lift subst]. rw map_map. reflexivity. Qed.

(** Type the constructor after relocating its fields. *)
Local Lemma constructor_relocated_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn i k mib component ctor u
    uniform nonuniform extra fields positions :
  let args := subst_instance u ctor.(cstr_args) in
  let base := PCUICEnvironment.lift_context #|extra| 0 nonuniform ++ extra ++ uniform in
  let params := context_arguments uniform (#|fields| + #|nonuniform| + #|extra|) ++
    context_arguments nonuniform #|fields| in
  let values := List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end) (combine args positions)) in
  wf Σ -> declared_constructor Σ (mkInd kn i, k) mib component ctor ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  wf_local Σ (extra ++ uniform) -> #|positions| = #|args| ->
  renaming xpredT Σ (PCUICEnvironment.lift_context #|extra| #|nonuniform| args ++ base) (fields ++ base)
    (field_renaming positions #|fields|) ->
  typing Σ (fields ++ base) (tConstruct (mkInd kn i) k u (params ++ values))
    (tInd (mkInd kn i) u (params ++
      map (fun t => P.relocate_fields positions #|fields|
        (lift #|extra| (#|args| + #|nonuniform|) t)) (subst_instance u ctor.(cstr_indices)))).
Proof.
  intros args base params values wfΣ declared instance partition outer size embedding.
  pose proof (constructor_inserted_typing Σ kn i k mib component ctor u uniform nonuniform extra
    wfΣ declared instance partition outer) as source.
  cbn beta zeta in source. fold args in source.
  assert (closed_embedding : renaming_closed
    (PCUICEnvironment.lift_context #|extra| #|nonuniform| args ++ base) (fields ++ base)
    (field_renaming positions #|fields|)).
  { eapply urenaming_impl; [|exact embedding.2]. intros j enabled. reflexivity. }
  pose proof (relocate_fields_typing Σ _ _ positions #|fields| _ _ wfΣ embedding.1
    closed_embedding source) as typed.
  rw relocate_fields_construct relocate_fields_ind !map_app in typed.
  rw (relocate_context_arguments_outer uniform (#|extra| + (#|args| + #|nonuniform|))
    positions #|fields| ltac:(lia)) in typed.
  rw (relocate_context_arguments_outer nonuniform #|args| positions #|fields| ltac:(lia)) in typed.
  rw (relocate_context_arguments_fields args positions #|fields| size) map_map in typed.
  replace (#|fields| + (#|extra| + (#|args| + #|nonuniform|) - #|positions|))
    with (#|fields| + #|nonuniform| + #|extra|) in typed by lia.
  replace (#|fields| + (#|args| - #|positions|)) with #|fields| in typed by lia.
  exact typed.
Qed.

(** Type the motive applied to an inductive value. *)
Local Lemma make_pred_inductive_value_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn u mib s uniform nonuniform
    prefix i component params indices value out :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Γ := prefix ++ preds ++ uniform in
  let extra := #|prefix| + #|mib.(ind_bodies)| in
  wf Σ -> declared_minductive Σ kn mib -> nth_error mib.(ind_bodies) i = Some component ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  assumption_context (P.get_indices u component ++ nonuniform) ->
  typing Σ Γ value
    (tInd (mkInd kn i) u (context_arguments uniform extra ++ params ++ indices)) ->
  P.make_pred Γ (#|prefix| + (#|mib.(ind_bodies)| - S i)) params indices value = Some out ->
  typing Σ Γ out.(annotated_value) (tSort s).
Proof.
  intros preds Γ extra wfΣ declared selected partition assumptions typed generated.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [r sorted].
  destruct (inversion_tInd sorted) as [mib' [component' [local [declared' [instance spine]]]]].
  assert (same : mib' = mib /\ component' = component).
  { assert (chosen : declared_inductive Σ (mkInd kn i) mib component)
      by (split; [exact declared|exact selected]).
    pose proof declared' as other.
    unshelve eapply declared_inductive_to_gen in chosen; tea.
    unshelve eapply declared_inductive_to_gen in other; tea.
    exact (declared_inductive_inj chosen other). }
  destruct same as [-> ->].
  pose proof (conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) (u := u)
    localenv_nil declared' instance).1 as telescope.
  rw app_context_nil_l
    (ind_telescope_parameter_partition mib component u uniform nonuniform partition) in telescope.
  rw (ind_telescope_parameter_partition mib component u uniform nonuniform partition) in spine.
  eapply (apply_motive_inductive_spine_typing Σ kn u mib s uniform nonuniform prefix
    i component (context_arguments uniform extra ++ params ++ indices) value out);
    [exact wfΣ|exact selected|exact local|exact telescope|exact assumptions| |exact spine|exact typed|].
  - rw -(context_arguments_length uniform extra) firstn_app firstn_all Nat.sub_diag.
    cbn [firstn]. now rw app_nil_r.
  - rw -(context_arguments_length uniform extra) skipn_app skipn_all Nat.sub_diag.
    cbn [skipn app]. rw -app_assoc. exact generated.
Qed.

(** Type the generated constructor method type. *)
Local Lemma make_type_ctor_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    kn i k u mib s uniform nonuniform
    ctors component ctor result :
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let original := List.rev (PCUICEnvironment.lift_context extra #|nonuniform| (subst_instance u
    ctor.(cstr_args))) in
  let outer := ctors ++ preds ++ uniform in
  wf Σ -> declared_constructor Σ (mkInd kn i, k) mib component ctor ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  (forall j body, nth_error mib.(ind_bodies) j = Some body ->
    assumption_context (P.get_indices u body ++ nonuniform)) ->
  wf_local Σ outer ->
  All (fun d => d.(decl_body) = None -> recursive_field_checks Σ kn mib u d.(decl_type)) original ->
  P.make_type_ctor kn u mib s i k ctor uniform nonuniform #|ctors| outer = Some result ->
  typing Σ outer result.1 (tSort result.2).
Proof.
  intros extra preds original outer wfΣ declared instance partition count assumptions local instances
    generated.
  set (args := subst_instance u ctor.(cstr_args)).
  set (nonuniform' := PCUICEnvironment.lift_context extra 0 nonuniform).
  set (base := nonuniform' ++ outer).
  unfold P.make_type_ctor, P.get_args in generated. cbn [fst snd] in generated.
  rw context_arguments_length in generated.
  fold args extra nonuniform' base original in generated.
  change (List.rev (PCUICEnvironment.lift_context extra #|nonuniform| args)) with original in generated.
  change (map (subst_instance u) ctor.(cstr_indices)) with
    (subst_instance u ctor.(cstr_indices)) in generated.
  destruct (P.make_args_and_rec_calls kn mib s (context_assumptions uniform)
    (#|nonuniform| + #|ctors|) base original [] []) as [[fields positions]|] eqn:walk;
    [|discriminate].
  cbn beta iota zeta in generated.
  set (params := context_arguments uniform (#|fields| + #|nonuniform| + extra) ++
    context_arguments nonuniform #|fields|) in *.
  set (values := List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end) (combine args positions))) in *.
  set (node := tConstruct (mkInd kn i) k u (params ++ values)) in *.
  set (indices := map (fun t => P.relocate_fields positions #|fields|
    (lift extra (#|args| + #|nonuniform|) t)) (subst_instance u ctor.(cstr_indices))) in *.
  destruct (P.make_pred (fields ++ base)
    (#|fields| + #|nonuniform| + #|ctors| + (#|mib.(ind_bodies)| - S i))
    (context_arguments nonuniform #|fields|) indices node) as [motive|] eqn:applied;
    [|discriminate].
  cbn in generated. injection generated as <-.
  apply close_prods_typing; [exact wfΣ|]. rw -app_assoc.
  pose proof (make_constructor_fields_declared_embedding Σ kn i k u mib s uniform
    nonuniform
    ctors component ctor fields positions wfΣ declared instance partition count assumptions
    local instances walk) as embedding.
  cbn beta zeta in embedding. fold extra preds nonuniform' base original in embedding.
  unfold original in embedding. rw List.rev_involutive in embedding. fold args in embedding.
  destruct (make_args_and_rec_calls_positions kn mib s (context_assumptions uniform)
    (#|nonuniform| + #|ctors|) base original [] [] fields positions ltac:(constructor) walk)
    as [size bounded].
  cbn [length] in size. rw Nat.add_0_r in size.
  unfold original in size. rw List.length_rev (lift_context_length extra #|nonuniform| args) in size.
  pose proof (constructor_relocated_typing Σ kn i k mib component ctor u uniform nonuniform
    (ctors ++ preds) fields positions) as typed.
  cbn beta zeta in typed. rw length_app in typed. unfold preds in typed.
  rw make_pred_context_length in typed.
  replace (#|ctors| + #|mib.(ind_bodies)|) with extra in typed by (unfold extra; lia).
  rw -!app_assoc in typed.
  specialize (typed wfΣ declared instance partition local size embedding).
  fold args indices in typed.
  assert (node_typed : typing Σ (fields ++ base) node
    (tInd (mkInd kn i) u (context_arguments uniform
      (#|fields| + #|nonuniform| + extra) ++ context_arguments nonuniform #|fields| ++ indices))).
  { unfold node, params, values. rw -app_assoc. exact typed. }
  set (prefix := fields ++ nonuniform' ++ ctors).
  pose proof (make_pred_inductive_value_typing Σ kn u mib s uniform nonuniform prefix i component
    (context_arguments nonuniform #|fields|) indices node motive wfΣ
    (proj1 (proj1 declared)) (proj2 (proj1 declared)) partition
    (assumptions _ _ (proj2 (proj1 declared)))) as finish.
  unfold prefix in finish. rw -!app_assoc !length_app
    (lift_context_length extra 0 nonuniform) in finish.
  replace (#|fields| + (#|nonuniform| + #|ctors|) + #|mib.(ind_bodies)|)
    with (#|fields| + #|nonuniform| + extra) in finish by (unfold extra; lia).
  replace (#|fields| + (#|nonuniform| + #|ctors|))
    with (#|fields| + #|nonuniform| + #|ctors|) in finish by lia.
  exact (finish node_typed applied).
Qed.

(** Lifting preserves recursive-head universe agreement. *)
Lemma recursive_head_instances_lift Σ kn mib u fields extra offset :
  All (fun d => d.(decl_body) = None -> recursive_field_checks Σ kn mib u d.(decl_type)) fields ->
  All (fun d => d.(decl_body) = None -> recursive_field_checks Σ kn mib u d.(decl_type))
    (PCUICEnvironment.lift_context extra offset fields).
Proof.
  intro instances. rw lift_context_indexed. unfold mapi.
  apply All_mapi. eapply All_Alli; [exact instances|].
  intros i d instance assumption. cbn [map_decl decl_type].
  rw lift_rename. apply recursive_field_checks_rename. apply instance.
  destruct d as [na [value|] A sd]; cbn [map_decl decl_body option_map] in assumption |- *;
    [discriminate|reflexivity].
Qed.

(** Preserve recursive-head instances when inserting context declarations. *)
Local Lemma recursive_head_instances_insert Σ kn mib u fields extra offset :
  All (fun d => d.(decl_body) = None -> recursive_field_checks Σ kn mib u d.(decl_type)) fields ->
  All (fun d => d.(decl_body) = None -> recursive_field_checks Σ kn mib u d.(decl_type))
    (List.rev (PCUICEnvironment.lift_context extra offset fields)).
Proof.
  intro checked. apply All_rev. now apply recursive_head_instances_lift.
Qed.

(** The generated constructor method has the expected relevance. *)
Local Lemma make_type_ctor_relevance kn u mib s i k ctor uniform nonuniform previous outer result :
  P.make_type_ctor kn u mib s i k ctor uniform nonuniform previous outer = Some result ->
  relevance_of_sort result.2 = relevance_of_sort s.
Proof.
  unfold P.make_type_ctor. destruct (P.get_args u ctor) as [args indices].
  destruct (P.make_args_and_rec_calls kn mib s #|context_arguments uniform 0|
    (#|nonuniform| + previous)
    (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + previous) 0 nonuniform ++ outer)
    (List.rev (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + previous) #|nonuniform| args)) [] [])
    as [[fields positions]|]; [|discriminate].
  cbn beta iota zeta.
  match goal with |- context [P.make_pred ?ctx ?position ?params ?indices ?value] =>
    destruct (P.make_pred ctx position params indices value) as [typed|]
  end; [|discriminate].
  cbn. intros [= <-]. apply it_sort_of_prod_relevance.
Qed.

(** Build the method context using instance agreement for recursive fields. *)
Lemma make_ctor_context_wf_from_instances {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    kn u mib s uniform nonuniform :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  wf Σ -> declared_minductive Σ kn mib ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  (forall i body, nth_error mib.(ind_bodies) i = Some body ->
    assumption_context (P.get_indices u body ++ nonuniform)) ->
  (forall i k ctor, In (i, k, ctor) (P.constructors mib) ->
    All (fun d => d.(decl_body) = None -> recursive_field_checks Σ kn mib u d.(decl_type))
      (subst_instance u ctor.(cstr_args))) ->
  forall constructors ctx result,
  (forall i k ctor, In (i, k, ctor) constructors -> In (i, k, ctor) (P.constructors mib)) ->
  wf_local Σ (ctx ++ preds ++ uniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform preds constructors #|ctx| ctx = Some result ->
  wf_local Σ (result ++ preds ++ uniform).
Proof.
  intros preds wfΣ declared instance partition count assumptions instances constructors.
  induction constructors as [|[[i k] ctor] constructors ih]; intros ctx result members local generated.
  - cbn in generated. injection generated as <-. exact local.
  - cbn [P.make_ctor_context] in generated.
    destruct (P.make_type_ctor kn u mib s i k ctor uniform nonuniform #|ctx|
      (ctx ++ preds ++ uniform)) as [ty|] eqn:made; [|discriminate].
    assert (member : In (i, k, ctor) (P.constructors mib)) by (apply members; now left).
    destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:selected.
    2:{ exfalso. destruct (constructors_member mib i k ctor member) as [body [found _]].
        rw selected in found. discriminate. }
    assert (constructor : declared_constructor Σ (mkInd kn i, k) mib component ctor).
    { destruct (constructors_member mib i k ctor member) as [body [found constructed]].
      rw selected in found. injection found as <-. split; [split|]; assumption. }
    pose proof (make_type_ctor_typing Σ kn i k u mib s uniform nonuniform ctx
      component ctor ty
      wfΣ constructor instance partition count assumptions local
      (recursive_head_instances_insert Σ kn mib u _ _ _ (instances i k ctor member)) made) as typed.
    apply (ih (vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1 :: ctx)
      result); [| |exact generated].
    + intros i' k' ctor' member'. apply members. now right.
    + cbn [app]. apply All_local_env_snoc; [exact local|].
      split; [exact tt|]. exists ty.2. split; [exact typed|]. constructor. split; [reflexivity|].
      cbn [decl_name vass binder_relevance].
      exact (make_type_ctor_relevance kn u mib s i k ctor uniform nonuniform #|ctx|
        (ctx ++ preds ++ uniform) ty made).
Qed.

End ConstructorMethodTyping.

(** ** 5.1. Assemble type correctness *)
Module TypeChecking.

(** Motive, method and return-type typing share the outer context with
    the eventual fixpoint-body typing proof. *)
Section ContextTyping.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : GuardCheckerCorrect} (Σ : global_env_ext) (mib : mutual_inductive_body) (kn : kername)
  (u : Instance.t) (s : sort).
Context (wfΣ : wf Σ)
  (declared : declared_minductive Σ kn mib)
  (formed : on_inductive (lift_typing typing)
    (Σ.1, mib.(ind_universes)) kn mib)
    (source_parameter_lets : parameters_without_lets (count_uniform_parameters kn mib) (List.rev
      mib.(ind_params)) = true)
    (source_index_lets : indices_without_lets mib = true)
    (source_recursive_instances : recursive_instances_are_abstract kn mib)
  (instance : consistent_instance_ext Σ mib.(ind_universes) u)
  (sorted : wf_sort Σ s).

(** Parameter splitting is an actual partition of a typed context, not
    merely a partition of its number of arguments. *)
Local Lemma get_params_sep_wf uniform nonuniform :
  get_params_sep (count_uniform_parameters kn mib)
    mib u = (uniform, nonuniform) ->
  wf_local Σ (nonuniform ++ uniform) × wf_local Σ uniform.
Proof using wfΣ declared formed instance gcc.
  intro split.
  assert (lookup : lookup_env Σ.1 kn = Some (InductiveDecl mib)).
  { pose proof declared as h. unshelve eapply declared_minductive_to_gen in h; tea. }
  assert (parameters : wf_local Σ (subst_instance u mib.(ind_params))).
  { eapply wf_local_subst_instance_decl; [exact wfΣ|exact lookup| |exact instance].
    exact (onParams formed). }
  rw (get_params_sep_partition _ _ _ _ _ split) in parameters.
  split; [exact parameters|exact (All_local_env_app_inv parameters).1].
Qed.

(** Assemble the typed motive declarations into a well-formed context. *)
Lemma make_pred_context_wf uniform nonuniform :
  get_params_sep (count_uniform_parameters kn mib)
    mib u = (uniform, nonuniform) ->
  wf_local Σ (P.make_pred_context kn u mib s uniform nonuniform ++ uniform).
Proof using wfΣ declared formed instance sorted gcc.
  intro split.
  pose proof (get_params_sep_wf _ _ split).2 as parameters.
  unfold P.make_pred_context. apply wf_local_rev_mapi; [exact parameters|].
  intros i component extra selected count local.
  cbn beta zeta. rw -count.
  eapply make_type_pred_decl; try eassumption.
  - split; [exact declared|]. cbn. now rw count.
  - exact (get_params_sep_partition _ _ _ _ _ split).
Qed.

(** Assemble the generated constructor methods into a well-formed context. *)
Lemma make_ctor_context_wf
    uniform nonuniform ctors :
  get_params_sep (count_uniform_parameters kn mib)
    mib u = (uniform, nonuniform) ->
  wf_local Σ (P.make_pred_context kn u mib s uniform nonuniform ++ uniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform)
    (P.constructors mib) 0 [] = Some ctors ->
  wf_local Σ (ctors ++ P.make_pred_context kn u mib s uniform nonuniform ++ uniform).
Proof using wfΣ declared formed source_parameter_lets source_index_lets source_recursive_instances
  instance sorted gcc.
  intros split local generated.
  eapply (make_ctor_context_wf_from_instances Σ kn u mib s uniform nonuniform) with
    (ctx := []);
    try eassumption.
  - exact (get_params_sep_partition _ _ _ _ _ split).
  - destruct (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
      (count_uniform_parameters_bound _ _) split) as [count _]. exact count.
  - intros i body selected. apply assumption_context_of_boolean.
    unfold P.get_indices. rw assumption_context_app assumption_context_instance.
    destruct (get_params_sep_shape _ _ _ _ _ (local_parameter_count formed)
      (source_parameter_lets) split) as [nonuniform_assumptions _].
    rw nonuniform_assumptions.
    pose proof (indices_without_lets_component _ _ (source_index_lets)
      selected) as indices.
    now rw indices.
  - intros i k ctor member. exact (constructor_fields_recursive_checks Σ wfΣ kn mib u declared formed
    source_recursive_instances instance i k ctor member).
  - intros i k ctor member. exact member.
Qed.

(** The generated return type inhabits its computed sort. *)
Lemma make_return_type_typing uniform nonuniform ctors i component result :
  get_params_sep (count_uniform_parameters kn mib)
    mib u = (uniform, nonuniform) ->
  nth_error mib.(ind_bodies) i = Some component ->
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let outer := ctors ++ preds ++ uniform in
  wf_local Σ outer ->
  P.make_return_type kn u i component s uniform nonuniform
    #|preds| #|ctors| outer = Some result ->
  typing Σ outer result.1 (tSort result.2).
Proof using wfΣ declared instance gcc.
  intros split selected preds outer local returned.
  unfold P.make_return_type in returned.
  set (Δ := P.make_return_context kn u i component uniform nonuniform (#|preds| + #|ctors|)) in *.
  destruct (P.make_pred (Δ ++ outer) _ _ _ _) as [out|] eqn:applied;
    [|discriminate].
  injection returned as <-.
  apply close_prods_typing; [exact wfΣ|].
  assert (local_args : wf_local Σ (Δ ++ outer)).
  { assert (extra : wf_local Σ ((ctors ++ preds) ++ uniform)).
    { now rw -app_assoc. }
    pose proof (make_return_context_wf Σ kn mib i component u uniform nonuniform
      (ctors ++ preds) wfΣ (conj declared selected) instance
      (get_params_sep_partition _ _ _ _ _ split) extra) as typed.
    rw length_app in typed.
    replace (#|ctors| + #|preds|) with (#|preds| + #|ctors|) in typed by lia.
    now rw -!app_assoc in typed. }
  unfold P.make_pred in applied.
  assert (arguments : to_extended_list Δ =
    context_arguments nonuniform (S #|P.get_indices u component|) ++
    context_arguments (P.get_indices u component) 1 ++ [tRel 0]).
  { apply eliminator_argument_context_arguments. }
  rw -arguments in applied.
  assert (position : #|nonuniform| + #|P.get_indices u component| + 1 + #|ctors| +
    (#|preds| - S i) = #|Δ| + #|ctors| + (#|mib.(ind_bodies)| - S i)).
  { unfold Δ, preds. rw make_return_context_length make_pred_context_length. lia. }
  rw position in applied.
  exact (apply_return_motive_typing Σ kn u mib s uniform nonuniform ctors i component out
    wfΣ selected local_args applied).
Qed.
End ContextTyping.

(** Assemble the typed parameter, motive, method and return telescopes. *)
Theorem eliminator_type_checks {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    mib ind u s ty :
  wf Σ ->
  declared_minductive Σ ind.(inductive_mind) mib ->
  on_inductive (lift_typing typing)
    (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets (count_uniform_parameters ind.(inductive_mind) mib) (List.rev mib.(ind_params))
    = true ->
  indices_without_lets mib = true ->
  recursive_instances_are_abstract ind.(inductive_mind) mib ->
    consistent_instance_ext Σ mib.(ind_universes) u ->
  wf_sort Σ s ->
  P.gen_elim_type mib ind u s = Some ty ->
  ∑ r, typing Σ [] ty (tSort r).
Proof.
  intros wfΣ declared formed source_parameter_lets source_index_lets source_recursive_instances instance
    sorted generated.
  rewrite P.gen_elim_type_equation in generated. unfold P.make_shared_context in generated.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|]
    eqn:selected; [|discriminate].
  destruct (get_params_sep
    (count_uniform_parameters ind.(inductive_mind) mib) mib u)
    as [uniform nonuniform] eqn:params.
  destruct (P.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|]
    eqn:constructed; [|discriminate].
  destruct (P.make_return_type _ _ _ _ _ _ _ _ _ _) as [result|]
    eqn:returned; [|discriminate].
  injection generated as <-.
  exists (close_prods
    (ctors ++ P.make_pred_context ind.(inductive_mind) u mib s uniform nonuniform ++ uniform)
    result.2 result.1).2.
  apply close_prods_typing; [exact wfΣ|].
  rw app_nil_r.
  eapply make_return_type_typing; try eassumption.
  eapply make_ctor_context_wf; try eassumption.
  eapply make_pred_context_wf; eassumption.
Qed.

End TypeChecking.

(** * 6. Typing the generated eliminator body *)
Module BodyTyping.

(** ** 6.1. Shared typing contexts *)
Module Export Contexts.
(** Typed outer contexts, mutual signatures, and variable lookup. *)

Lemma generated_return_types_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn u mib s uniform nonuniform ctors types :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let outer := ctors ++ preds ++ uniform in
  wf Σ -> declared_minductive Σ kn mib ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  wf_local Σ outer ->
  map_option_out (mapi (fun i component =>
    P.make_return_type kn u i component s uniform nonuniform #|mib.(ind_bodies)| #|ctors| outer)
    mib.(ind_bodies)) = Some types ->
  All (fun ty => typing Σ outer ty.1 (tSort ty.2) ×
    (relevance_of_sort ty.2 = relevance_of_sort s)) types.
Proof.
  intros preds outer wfΣ declared instance split local generated.
  destruct (sequence_options_spec _ _ generated) as [size lookup].
  apply forall_nth_error_All. intros i ty found.
  specialize (lookup i). rw nth_error_mapi found in lookup.
  destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:selected;
    [|discriminate lookup]. cbn [option_map] in lookup.
  injection lookup as returned. split.
  - eapply TypeChecking.make_return_type_typing; try eassumption.
    unfold preds. now rw make_pred_context_length.
  - unfold P.make_return_type in returned.
    destruct (P.make_pred _ _ _ _ _) as [result|]; [|discriminate].
    injection returned as <-. cbn [close_prods snd].
    apply it_sort_of_prod_relevance.
Qed.

(** The generated mutual signatures form a well-formed fixpoint context. *)
Lemma generated_fix_context_wf {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ s types :
  wf Σ -> wf_local Σ Γ ->
  All (fun ty => typing Σ Γ ty.1 (tSort ty.2) ×
    (relevance_of_sort ty.2 = relevance_of_sort s)) types ->
  wf_local Σ (generated_fix_context s types ++ Γ).
Proof.
  intros wfΣ local types_typed. unfold generated_fix_context.
  apply wf_local_rev_mapi; [exact local|].
  intros i ty extra selected count extra_local.
  pose proof (nth_error_all selected types_typed) as [typed relevance].
  split; [exact tt|]. exists ty.2. split.
  - subst i. exact (weakening Σ Γ extra ty.1 (tSort ty.2) wfΣ extra_local typed).
  - constructor. split; [reflexivity|]. cbn [decl_name vass binder_relevance].
    now rw relevance.
Qed.

(** Locate a generated recursive function signature by component index. *)
Lemma generated_fix_context_lookup s types i ty :
  nth_error types i = Some ty ->
  nth_error (generated_fix_context s types) (#|types| - S i) =
    Some (vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) ty.2 (lift0 i ty.1)).
Proof.
  intro selected. unfold generated_fix_context.
  pose proof (nth_error_Some_length selected) as bound.
  assert (mapped : nth_error (mapi (fun k ty =>
    vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) ty.2 (lift0 k ty.1)) types) i =
    Some (vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) ty.2 (lift0 i ty.1))).
  { now rw nth_error_mapi selected. }
  rw (nth_error_rev (mapi (fun k ty =>
    vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) ty.2 (lift0 k ty.1)) types)
    i ltac:(now rw mapi_length)) mapi_length in mapped.
  exact mapped.
Qed.

(** Successful method generation extends the incoming context. *)
Local Lemma make_ctor_context_extension kn u mib s uniform nonuniform preds
    constructors previous ctx result :
  P.make_ctor_context kn u mib s uniform nonuniform preds constructors previous ctx = Some result ->
  ∑ added, (result = added ++ ctx) × (#|added| = #|constructors|).
Proof.
  induction constructors as [|[[i k] ctor] constructors ih] in previous, ctx |- *;
    intro generated; cbn [P.make_ctor_context] in generated.
  - injection generated as <-. exists []. split; reflexivity.
  - destruct (P.make_type_ctor kn u mib s i k ctor uniform nonuniform previous
      (ctx ++ preds ++ uniform)) as [ty|] eqn:made; [|discriminate].
    destruct (ih _ _ generated) as [added [partition size]].
    exists (added ++ [vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1]).
    split.
    + now rw -app_assoc.
    + rw length_app size. cbn [length]. lia.
Qed.

(** Look up a constructor method in the generated context. *)
Lemma make_ctor_context_lookup kn u mib s uniform nonuniform preds
    constructors previous ctx result q i k ctor :
  #|ctx| = previous ->
  P.make_ctor_context kn u mib s uniform nonuniform preds constructors previous ctx = Some result ->
  nth_error constructors q = Some (i, k, ctor) ->
  ∑ before after ty,
    (result = after ++ vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1 :: before) ×
    (#|before| = (previous + q)%nat) ×
    (#|after| = #|constructors| - S q) ×
    (P.make_type_ctor kn u mib s i k ctor uniform nonuniform (previous + q)
      (before ++ preds ++ uniform) = Some ty).
Proof.
  induction constructors as [|[[i' k'] ctor'] constructors ih]
    in previous, ctx, q |- *; intros size generated selected.
  - destruct q; discriminate selected.
  - cbn [P.make_ctor_context] in generated.
    destruct (P.make_type_ctor kn u mib s i' k' ctor' uniform nonuniform previous
      (ctx ++ preds ++ uniform)) as [ty|] eqn:made; [|discriminate].
    destruct q as [|q].
    + cbn in selected. injection selected as <- <- <-.
      destruct (make_ctor_context_extension _ _ _ _ _ _ _ _ _ _ _ generated)
        as [added [partition count]].
      exists ctx, added, ty. split; [exact partition|].
      split; [cbn; lia|]. split; [cbn; lia|]. now rw Nat.add_0_r.
    + cbn in selected.
      destruct (ih (S previous)
        (vass (mkBindAnn (nNamed ctor'.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1 :: ctx)
        q ltac:(cbn; lia) generated selected) as [before [after [found [partition [count [later made']]]]]].
      exists before, after, found. split; [exact partition|].
      split; [lia|]. split; [cbn; lia|].
      replace (previous + S q) with (S previous + q) by lia. exact made'.
Qed.

(** Instantiate declaration caches with canonical parameters from the context. *)
Lemma instantiated_declaration_self_context md u Ξ offset :
  closed_ctx (subst_instance u md.(ind_params)) ->
  closedn_ctx #|subst_instance u md.(ind_params)| (subst_instance u Ξ) ->
  inst_case_context (context_arguments (subst_instance u md.(ind_params)) offset) u
    (expand_lets_ctx md.(ind_params) Ξ) =
  lift_context offset 0
    (inst_context (unfold_local_definitions (subst_instance u md.(ind_params)))
      (subst_instance u Ξ)).
Proof.
  intros parameters_closed fields_closed.
  pose proof (closed_context_arguments_substitution _ offset parameters_closed) as values.
  assert (count : context_assumptions md.(ind_params) =
    #|context_arguments (subst_instance u md.(ind_params)) offset|).
  { rw context_arguments_length context_assumptions_subst_instance. reflexivity. }
  pose proof (subst_context_params_expand_lets_gen u md Ξ _ _ count values) as same.
  unfold inst_case_context. rw -same.
  now apply subst_context_unfold_uniform_lift.
Qed.

(** Expose the declaration caches stored by a successfully generated case. *)
Lemma generated_case_cache_shape kn u mib s i component uniform nonuniform nctors shared Γ out :
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  exists p branches,
    out.(annotated_value) = tCase
      {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars);
         ci_relevance := relevance_of_sort s |} p (tRel 0) branches /\
    p.(pcontext) = ind_predicate_context (mkInd kn i) mib component /\
    p.(puinst) = u /\ p.(psort) = s /\
    (forall j br, nth_error branches j = Some br ->
      exists ctor, nth_error component.(ind_ctors) j = Some ctor /\
        br.(bcontext) = cstr_branch_context (mkInd kn i) mib ctor).
Proof.
  unfold P.make_case. intro generated.
  match type of generated with
  | context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [pred_return|]
  end; [|discriminate].
  match type of generated with
  | context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [branches|] eqn:branches_generated
  end; [|discriminate].
  match type of generated with
  | context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [result|]
  end; [|discriminate].
  injection generated as <-.
  eexists; exists branches. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros j br branch_at.
  destruct (sequence_options_spec _ _ branches_generated) as [_ branches_at].
  specialize (branches_at j). rw nth_error_mapi branch_at in branches_at.
  destruct (nth_error component.(ind_ctors) j) as [ctor|] eqn:ctor_at;
    [|discriminate]. cbn [option_map] in branches_at.
  match type of branches_at with
  | context [P.compute_args_fix ?kn ?mib ?n ?ctx ?shared_args ?off ?fields] =>
    destruct (P.compute_args_fix kn mib n ctx shared_args off fields) as [values|]
  end; [|discriminate].
  match type of branches_at with
  | context [apply_rel ?ctx ?pos ?args] =>
    destruct (apply_rel ctx pos args) as [result'|]
  end; [|discriminate].
  injection branches_at as <-. exists ctor. split; reflexivity.
Qed.

(** Commute lifting with instantiation of a closed case cache. *)
Lemma lift_instantiated_case_context_cut n k params u Ξ :
  closedn_ctx #|params| Ξ ->
  lift_context n k (inst_case_context params u Ξ) =
    inst_case_context (map (lift n k) params) u Ξ.
Proof.
  intro closed. unfold inst_case_context.
  rw distr_lift_subst_context List.length_rev map_rev.
  f_equal. apply closed_ctx_lift.
  rw closedn_subst_instance_context.
  eapply closedn_ctx_upwards; [exact closed|lia].
Qed.

(** Identify the scrutinee type in the generated return context. *)
Local Lemma return_context_scrutinee_type kn u i component uniform nonuniform extra :
  lift0 1 (P.make_ind kn u i uniform nonuniform (P.get_indices u component) extra) =
  tInd (mkInd kn i) u
    (context_arguments uniform (extra + #|nonuniform| + #|P.get_indices u component| + 1) ++
      context_arguments nonuniform (S #|P.get_indices u component|) ++
      context_arguments (P.get_indices u component) 1).
Proof.
  unfold P.make_ind. cbn [lift]. rw !map_app.
  rw !lift_context_arguments_above; try lia.
  replace (1 + (extra + #|nonuniform| + #|P.get_indices u component|))
    with (extra + #|nonuniform| + #|P.get_indices u component| + 1) by lia.
  reflexivity.
Qed.

(** Type the scrutinee variable in the generated return context. *)
Lemma return_context_scrutinee_typing {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn u i component uniform nonuniform extra outer :
  wf_local Σ (P.make_return_context kn u i component uniform nonuniform extra ++ outer) ->
  typing Σ (P.make_return_context kn u i component uniform nonuniform extra ++ outer)
    (tRel 0)
    (tInd (mkInd kn i) u
      (context_arguments uniform (extra + #|nonuniform| + #|P.get_indices u component| + 1) ++
       context_arguments nonuniform (S #|P.get_indices u component|) ++
       context_arguments (P.get_indices u component) 1)).
Proof.
  intro local. rw -return_context_scrutinee_type.
  exact (type_Rel Σ _ 0
    (vass (mkBindAnn (nNamed "x") component.(ind_relevance))
      (subst_instance_sort u component.(ind_sort))
      (P.make_ind kn u i uniform nonuniform (P.get_indices u component) extra))
    local eq_refl).
Qed.

End Contexts.

(** ** 6.2. Instantiation of return telescopes *)
Module Export Instantiation.
(** Context insertion and substitution for generated applications. *)

Local Lemma lift_context_insert_then_prefix extra cutoff offset ctx :
  lift_context extra (offset + cutoff) (lift_context offset 0 ctx) =
  lift_context offset 0 (lift_context extra cutoff ctx).
Proof.
  rw !lift_context_alt !mapi_compose. apply mapi_ext. intros i d.
  unfold lift_decl. rw !compose_map_decl. apply map_decl_ext. intro t.
  rw !mapi_length.
  replace (Nat.pred #|ctx| - i + (offset + cutoff)) with
    ((Nat.pred #|ctx| - i + cutoff) + offset) by lia.
  symmetry. apply permute_lift. lia.
Qed.

(** Split canonical arguments around an inserted block of binders. *)
Lemma context_arguments_split_lift uniform nonuniform offset extra :
  map (lift extra (offset + #|nonuniform|))
    (context_arguments (nonuniform ++ uniform) offset) =
  context_arguments uniform (extra + offset + #|nonuniform|) ++
    context_arguments nonuniform offset.
Proof.
  rw context_arguments_app map_app.
  rw (lift_context_arguments_above uniform (offset + #|nonuniform|) extra
    (offset + #|nonuniform|) ltac:(lia)).
  rw (lift_context_arguments_below nonuniform offset extra
    (offset + #|nonuniform|) ltac:(lia)).
  f_equal. f_equal. lia.
Qed.

(** Express an instantiated declaration using the uniform parameter partition. *)
Local Lemma instantiated_declaration_split_context md u Ξ uniform nonuniform extra offset :
  subst_instance u md.(ind_params) = nonuniform ++ uniform ->
  closed_ctx (subst_instance u md.(ind_params)) ->
  closedn_ctx #|subst_instance u md.(ind_params)| (subst_instance u Ξ) ->
  inst_case_context
    (context_arguments uniform (extra + offset + #|nonuniform|) ++
      context_arguments nonuniform offset) u
    (expand_lets_ctx md.(ind_params) Ξ) =
  lift_context offset 0
    (lift_context extra #|nonuniform|
      (inst_context (unfold_local_definitions (subst_instance u md.(ind_params)))
        (subst_instance u Ξ))).
Proof.
  intros partition parameters_closed fields_closed.
  assert (expanded_closed : closedn_ctx (context_assumptions md.(ind_params))
    (expand_lets_ctx md.(ind_params) Ξ)).
  { apply (PCUICClosed.closedn_ctx_expand_lets 0 md.(ind_params) Ξ).
    - rw closedn_subst_instance_context in parameters_closed. exact parameters_closed.
    - rw subst_instance_length closedn_subst_instance_context in fields_closed. exact fields_closed. }
  pose proof (instantiated_declaration_self_context md u Ξ offset parameters_closed fields_closed)
    as self.
  pose proof (lift_instantiated_case_context_cut extra (offset + #|nonuniform|)
    (context_arguments (subst_instance u md.(ind_params)) offset) u
    (expand_lets_ctx md.(ind_params) Ξ)) as inserted.
  rw context_arguments_length context_assumptions_subst_instance in inserted.
  specialize (inserted expanded_closed).
  rw self in inserted.
  rw partition context_arguments_split_lift in inserted.
  rw -inserted partition. apply lift_context_insert_then_prefix.
Qed.

(** Insert matching declarations into related contexts. *)
Lemma conv_ctx_rel_insert {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) base near left right extra :
  wf Σ ->
  wf_local Σ (near ++ base) ->
  wf_local Σ (left ++ near ++ base) ->
  wf_local Σ (right ++ near ++ base) ->
  wf_local Σ (extra ++ base) ->
  conv_ctx_rel (Σ := Σ) (near ++ base) left right ->
  conv_ctx_rel (Σ := Σ) (lift_context #|extra| 0 near ++ extra ++ base)
    (lift_context #|extra| #|near| left) (lift_context #|extra| #|near| right).
Proof.
  intros wfΣ near_local left_local right_local extra_local related.
  pose proof (All_local_env_app_inv near_local).1 as base_local.
  pose proof (conv_ctx_rel_reflexive Σ base near near_local) as near_related.
  pose proof (conv_subst_app2 (wfΣ := wfΣ) near near base_local near_local near_local
    near_related (conv_subst_shift Σ base extra extra_local)) as shifted.
  pose proof (conv_ctx_rel_inst (wfΣ := wfΣ) left right near_local left_local right_local
    related shifted) as inserted.
  rw inst_context_shift !inst_context_upshift in inserted. exact inserted.
Qed.

(** Relate the declaration cache to the generated split context by conversion. *)
Lemma instantiated_declaration_split_conversion {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) md u Ξ uniform nonuniform extra prefix :
  wf Σ ->
  subst_instance u md.(ind_params) = nonuniform ++ uniform ->
  wf_local Σ (subst_instance u Ξ ++ nonuniform ++ uniform) ->
  wf_local Σ (extra ++ uniform) ->
  wf_local Σ (prefix ++ lift_context #|extra| 0 nonuniform ++ extra ++ uniform) ->
  let Γ := prefix ++ lift_context #|extra| 0 nonuniform ++ extra ++ uniform in
  let canonical := inst_case_context
    (context_arguments uniform (#|extra| + #|prefix| + #|nonuniform|) ++
      context_arguments nonuniform #|prefix|) u
    (expand_lets_ctx md.(ind_params) Ξ) in
  let working := lift_context #|prefix| 0
    (lift_context #|extra| #|nonuniform| (subst_instance u Ξ)) in
  wf_local Σ (canonical ++ Γ) × conv_ctx_rel (Σ := Σ) Γ canonical working.
Proof.
  intros wfΣ partition source extra_local ambient Γ canonical working.
  set (fields := subst_instance u Ξ) in *.
  set (unfolded := inst_context (unfold_local_definitions (nonuniform ++ uniform)) fields).
  assert (parameters_local : wf_local Σ (nonuniform ++ uniform)).
  { exact (All_local_env_app_inv source).1. }
  destruct (unfold_uniform_telescope_conversion Σ (nonuniform ++ uniform) fields wfΣ source)
    as [unfolded_local [related backwards]].
  fold unfolded in unfolded_local, related.
  assert (inserted_left : wf_local Σ
    (lift_context #|extra| #|nonuniform| unfolded ++
      lift_context #|extra| 0 nonuniform ++ extra ++ uniform)).
  { pose proof (weakening_wf_local (wfΣ := wfΣ) (Γ := uniform)
      (Γ' := unfolded ++ nonuniform) (Γ'' := extra)) as weakened.
    rw app_context_assoc in weakened.
    specialize (weakened unfolded_local extra_local).
    unfold app_context in weakened. rw lift_context_app in weakened.
    cbn [Nat.add] in weakened. rw Nat.add_0_r -!app_assoc in weakened. exact weakened. }
  assert (inserted_right : wf_local Σ
    (lift_context #|extra| #|nonuniform| fields ++
      lift_context #|extra| 0 nonuniform ++ extra ++ uniform)).
  { pose proof (weakening_wf_local (wfΣ := wfΣ) (Γ := uniform)
      (Γ' := fields ++ nonuniform) (Γ'' := extra)) as weakened.
    rw app_context_assoc in weakened.
    specialize (weakened source extra_local).
    unfold app_context in weakened. rw lift_context_app in weakened.
    cbn [Nat.add] in weakened. rw Nat.add_0_r -!app_assoc in weakened. exact weakened. }
  pose proof (conv_ctx_rel_insert Σ uniform nonuniform unfolded fields extra
    wfΣ parameters_local unfolded_local source extra_local related) as inserted.
  pose proof (conv_ctx_rel_weaken Σ
    (lift_context #|extra| 0 nonuniform ++ extra ++ uniform)
    _ _ prefix wfΣ inserted_left inserted_right ambient inserted) as prefixed.
  assert (canonical_shape : canonical = lift_context #|prefix| 0
    (lift_context #|extra| #|nonuniform| unfolded)).
  { unfold canonical, unfolded, fields.
    pose proof (closed_wf_local wfΣ source) as closed.
    rw closedn_ctx_app in closed. move/andP: closed => [params_closed fields_closed].
    cbn [Nat.add] in fields_closed.
    pose proof (instantiated_declaration_split_context md u Ξ uniform nonuniform
      #|extra| #|prefix| partition) as equal.
    rw partition in equal. specialize (equal params_closed fields_closed). exact equal. }
  split.
  - rw canonical_shape. unfold Γ. eapply weakening_wf_local; [exact inserted_left|exact ambient].
  - unfold Γ, working. now rw canonical_shape.
Qed.

(** Cancel the binders introduced by context insertion during substitution. *)
Lemma subst_after_context_insertion values n t :
  subst0 values (lift n #|values| t) =
    inst (subst_consn values (shiftk n)) t.
Proof.
  rw subst0_inst lift_rename rename_inst inst_assoc. apply inst_ext. intro i.
  unfold subst_compose, ren, lift_renaming.
  destruct (Nat.leb_spec #|values| i) as [above|below]; cbn [inst].
  - rw (subst_consn_ge (l := values) (i := n + i) (σ := ids) ltac:(lia)).
    rw (subst_consn_ge (l := values) (i := i) (σ := shiftk n) above).
    change (tRel (n + i - #|values|) = tRel (n + (i - #|values|))).
    f_equal. lia.
  - unfold subst_consn. destruct (nth_error values i) as [value|] eqn:found;
      [reflexivity|]. apply nth_error_None in found. lia.
Qed.

(** Substitute the canonical arguments of a lifted telescope application. *)
Lemma substitute_lifted_canonical_spine values n Δ Ξ position s args :
  #|values| = #|Δ| -> context_subst Δ args values ->
  subst0 values (lift n #|values|
    (mkApps (tRel (#|values| + position))
      (app_spine (lift_context #|values| 0 Ξ) (Sort.super s) (tSort s) (to_extended_list Δ)))) =
  mkApps (tRel (n + position))
    (app_spine (lift_context n 0 Ξ) (Sort.super s) (tSort s) args).
Proof.
  intros size substituted.
  rw subst_after_context_insertion inst_mkApps inst_app_spine.
  rw inst_context_insert_cancel.
  assert (arguments : map (inst (subst_consn values (shiftk n))) (to_extended_list Δ) = args).
  { transitivity (map (subst0 values) (to_extended_list Δ)).
    - apply map_ext_in. intros t member. apply inst_consn_closed.
      rw size. pose proof (closedn_to_extended_list Δ) as closed.
      change (forallb (closedn #|Δ|) (to_extended_list Δ) = true) in closed.
      rw forallb_forall in closed. now apply closed.
    - exact (context_subst_subst_to_extended_list_k substituted). }
  rw arguments. cbn [inst].
  rw (subst_consn_ge (l := values) (i := #|values| + position) (σ := shiftk n) ltac:(lia)).
  replace (#|values| + position - #|values|) with position by lia.
  reflexivity.
Qed.

(** Expose the application under a generated lambda telescope. *)
Lemma decompose_closed_spine ctx s t :
  isApp t = true ->
  decompose_prod_decls (it_mkProd_or_LetIn ctx s t)
    (it_sort_of_prod ctx s) = (ctx, t, s).
Proof.
  induction ctx using rev_ind.
  - destruct t; cbn; intros app; try discriminate; reflexivity.
  - intro app. rw it_mkProd_or_LetIn_app it_sort_of_prod_app.
    destruct x as [na [b|] A sd]; cbn [it_mkProd_or_LetIn it_sort_of_prod
      fold_left mkProd_or_LetIn sort_of_prod_or_LetIn decl_body decl_name decl_sort decl_type fst snd
      decompose_prod_decls]; rw (IHctx app); reflexivity.
Qed.

(** Decompose the generated return type after lifting. *)
Lemma make_return_type_lift_decompose kn u i component s uniform nonuniform ninds nctors outer ret n :
  let ctx := P.make_return_context kn u i component uniform nonuniform (ninds + nctors) in
  P.make_return_type kn u i component s uniform nonuniform ninds nctors outer = Some ret ->
  ∑ result,
    (P.make_pred (ctx ++ outer)
      (#|nonuniform| + #|P.get_indices u component| + 1 + nctors + (ninds - S i))
      (context_arguments nonuniform (S #|P.get_indices u component|))
      (context_arguments (P.get_indices u component) 1) (tRel 0) = Some result) ×
    (ret = close_prods ctx s result.(annotated_value)) ×
    (decompose_prod_decls (lift0 n ret.1) ret.2 =
      (lift_context n 0 ctx, lift n #|ctx| result.(annotated_value), s)).
Proof.
  intros ctx returned. unfold P.make_return_type in returned. fold ctx in returned.
  destruct (P.make_pred (ctx ++ outer)
    (#|nonuniform| + #|P.get_indices u component| + 1 + nctors + (ninds - S i))
    (context_arguments nonuniform (S #|P.get_indices u component|))
    (context_arguments (P.get_indices u component) 1) (tRel 0)) as [result|] eqn:made;
    [|discriminate].
  injection returned as <-. exists result. split; [reflexivity|]. split; [reflexivity|].
  pose proof (decompose_prod_decls_lift (close_prods ctx s result.(annotated_value)).1
    (close_prods ctx s result.(annotated_value)).2 n 0) as lifted.
  cbn [close_prods fst snd] in lifted.
  rw (decompose_closed_spine _ _ _ (make_pred_isApp _ _ _ _ _ _ made)) in lifted.
  now rw Nat.add_0_r in lifted.
Qed.

(** Expose a generated motive application in a context with additional declarations. *)
Lemma make_pred_spine_in_context kn u mib s uniform nonuniform prefix suffix i component params indices
  value out :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Γ := prefix ++ preds ++ suffix in
  let Ξ := eliminator_argument_context kn u i component uniform nonuniform
    (#|prefix| + #|mib.(ind_bodies)|) nAnon in
  nth_error mib.(ind_bodies) i = Some component ->
  P.make_pred Γ (#|prefix| + (#|mib.(ind_bodies)| - S i)) params indices value = Some out ->
  out.(annotated_value) = mkApps (tRel (#|prefix| + (#|mib.(ind_bodies)| - S i)))
    (app_spine Ξ (Sort.super s) (tSort s) (params ++ indices ++ [value])).
Proof.
  intros preds Γ Ξ selected generated.
  set (position := #|prefix| + (#|mib.(ind_bodies)| - S i)) in *.
  set (ty := P.make_type_pred kn u i component s uniform nonuniform i).
  set (d := vass (mkBindAnn (nNamed "P") Relevant) ty.2 ty.1).
  assert (found : nth_error Γ position = Some d).
  { unfold Γ, position. rw (nth_error_app_ge prefix (preds ++ suffix)
      (#|prefix| + (#|mib.(ind_bodies)| - S i)) ltac:(lia)).
    replace (#|prefix| + (#|mib.(ind_bodies)| - S i) - #|prefix|)
      with (#|mib.(ind_bodies)| - S i) by lia.
    apply nth_error_app_left. exact (make_pred_context_nth _ _ _ _ _ _ _ _ selected). }
  assert (offset : S position + i = #|prefix| + #|mib.(ind_bodies)|).
  { pose proof (nth_error_Some_length selected). unfold position. lia. }
  assert (decomposed : decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) =
    (Ξ, tSort s, Sort.super s)).
  { pose proof (make_type_pred_lift_decompose kn u i component s uniform nonuniform i (S position)) as lifted.
    now rw offset in lifted. }
  unfold P.make_pred, apply_rel in generated. fold position in generated.
  rw found decomposed in generated.
  destruct (apply_telescope_spine _ _ _ _ _ _ _ generated) as [sub [made [result typed]]].
  exact result.
Qed.

(** Recover the annotated application spine of a generated motive. *)
Lemma make_pred_spine kn u mib s uniform nonuniform prefix i component params indices value out :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Γ := prefix ++ preds ++ uniform in
  let Ξ := eliminator_argument_context kn u i component uniform nonuniform
    (#|prefix| + #|mib.(ind_bodies)|) nAnon in
  nth_error mib.(ind_bodies) i = Some component ->
  P.make_pred Γ (#|prefix| + (#|mib.(ind_bodies)| - S i)) params indices value = Some out ->
  out.(annotated_value) = mkApps (tRel (#|prefix| + (#|mib.(ind_bodies)| - S i)))
    (app_spine Ξ (Sort.super s) (tSort s) (params ++ indices ++ [value])).
Proof. exact (make_pred_spine_in_context kn u mib s uniform nonuniform
  prefix uniform i component params indices value out). Qed.

(** Express the generated return expression as a motive application. *)
Lemma return_expression_spine kn u mib s uniform nonuniform ctors i component raw :
  let Δ := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  nth_error mib.(ind_bodies) i = Some component ->
  P.make_pred (Δ ++ ctors ++ P.make_pred_context kn u mib s uniform nonuniform ++ uniform)
    (#|nonuniform| + #|P.get_indices u component| + 1 + #|ctors| + (#|mib.(ind_bodies)| - S i))
    (context_arguments nonuniform (S #|P.get_indices u component|))
    (context_arguments (P.get_indices u component) 1) (tRel 0) = Some raw ->
  raw.(annotated_value) =
    mkApps (tRel (#|Δ| + (#|ctors| + (#|mib.(ind_bodies)| - S i))))
      (app_spine (lift_context #|Δ| 0
        (eliminator_argument_context kn u i component uniform nonuniform
          (#|ctors| + #|mib.(ind_bodies)|) nAnon))
        (Sort.super s) (tSort s) (to_extended_list Δ)).
Proof.
  intros Δ selected raw_generated.
  pose proof (make_pred_spine kn u mib s uniform nonuniform (Δ ++ ctors)
      i component (context_arguments nonuniform (S #|P.get_indices u component|))
      (context_arguments (P.get_indices u component) 1) (tRel 0) raw selected) as canonical.
    cbn beta zeta in canonical. rw length_app -!app_assoc in canonical.
    assert (count : #|Δ| = #|nonuniform| + #|P.get_indices u component| + 1).
    { unfold Δ. rw make_return_context_length. lia. }
    replace (#|Δ| + #|ctors| + (#|mib.(ind_bodies)| - S i)) with
      (#|nonuniform| + #|P.get_indices u component| + 1 + #|ctors| + (#|mib.(ind_bodies)| - S i))
      in canonical by lia.
    specialize (canonical raw_generated). rw canonical.
    rw eliminator_argument_context_lift.
    replace (#|Δ| + (#|ctors| + #|mib.(ind_bodies)|)) with
      (#|Δ| + #|ctors| + #|mib.(ind_bodies)|) by lia.
    replace (#|Δ| + (#|ctors| + (#|mib.(ind_bodies)| - S i))) with
      (#|nonuniform| + #|P.get_indices u component| + 1 + #|ctors| + (#|mib.(ind_bodies)| - S i)) by lia.
    f_equal. f_equal.
    change (to_extended_list (eliminator_argument_context kn u i component uniform nonuniform
      (#|mib.(ind_bodies)| + #|ctors|) (nNamed "x"))) with (to_extended_list Δ).
    symmetry. apply eliminator_argument_context_arguments.
Qed.

End Instantiation.

(** ** 6.3. Typing recursive calls *)
Module Export RecursiveCalls.
(** Typing recursive calls at their generated return types. *)

(** A shared telescope without lets contributes its variables unchanged. *)
Local Lemma ctx_inst_renaming {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ f args Ξ :
  wf Σ -> wf_local Σ Δ -> renaming_closed Γ Δ f ->
  ctx_inst (typing Σ) Γ args Ξ ->
  ctx_inst (typing Σ) Δ (map (rename f) args) (rename_telescope f Ξ).
Proof.
  intros wfΣ target embedding spine.
  induction spine as [|na sd A value rest Ξ typed spine ih|na sd value A rest Ξ spine ih].
  - constructor.
  - rw rename_telescope_cons. cbn [rename_decl map_decl]. constructor.
    + exact (typing_rename (wfΣ := wfΣ) target embedding typed).
    + rw -(rename_subst_telescope f [value] Ξ). exact ih.
  - rw rename_telescope_cons. cbn [rename_decl map_decl]. constructor.
    rw -(rename_subst_telescope f [value] Ξ). exact ih.
Qed.

(** Type canonical context arguments at a shifted offset. *)
Lemma ctx_inst_context_arguments_at {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ prefix :
  wf Σ -> wf_local Σ (prefix ++ Δ ++ Γ) ->
  ctx_inst (typing Σ) (prefix ++ Δ ++ Γ) (context_arguments Δ #|prefix|)
    (List.rev (lift_context (#|prefix| + #|Δ|) 0 Δ)).
Proof.
  intros wfΣ local.
  pose proof (All_local_env_app_inv local).1 as source.
  pose proof (ctx_inst_self (wfΣ := wfΣ) (Γ := Γ) (Δ := Δ) source) as self.
  assert (embedding : renaming_closed (Δ ++ Γ) (prefix ++ Δ ++ Γ)
    (lift_renaming #|prefix| 0)).
  { apply (weakening_renaming_P (closedP #|Δ ++ Γ| xpredT) (Δ ++ Γ) [] prefix). }
  pose proof (ctx_inst_renaming Σ (Δ ++ Γ) (prefix ++ Δ ++ Γ)
    (lift_renaming #|prefix| 0) _ _ wfΣ local embedding self) as shifted.
  rw -rename_context_telescope rename_context_lift_context lift_context_add_same_cutoff in shifted.
  unfold to_extended_list in shifted. rw -context_arguments_extended in shifted.
  assert (mapped : map (rename (lift_renaming #|prefix| 0)) (context_arguments Δ 0) =
    map (lift0 #|prefix|) (context_arguments Δ 0)).
  { apply map_ext. intro t. symmetry. apply lift_rename. }
  rw mapped in shifted.
  rw (lift_context_arguments_above Δ 0 #|prefix| 0 ltac:(lia)) Nat.add_0_r in shifted.
  exact shifted.
Qed.

(** Unfolding definitions acts identically on an assumption-only context. *)
Lemma unfold_assumptions_identity ctx :
  assumption_context ctx -> unfold_local_definitions ctx ≐1 ids.
Proof.
  induction 1; intro j; [reflexivity|].
  destruct j; [reflexivity|].
  change (inst (shiftk 1) (unfold_local_definitions Γ j) = tRel (S j)).
  now rw IHassumption_context.
Qed.

(** The recursive call can live in any ambient context, including one ending
    in the mutual fixpoint context. Only the uniform arguments and their
    offset enter the spine for the remaining arguments. *)
Lemma inductive_spine_complete_assumptions {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ kn u i component uniform nonuniform
    offset args value name :
  let suffix := P.get_indices u component ++ nonuniform in
  closed_ctx uniform -> closedn_ctx #|uniform| suffix -> assumption_context uniform ->
  firstn (context_assumptions uniform) args = context_arguments uniform offset ->
  ctx_inst (typing Σ) Γ args (List.rev (suffix ++ uniform)) ->
  typing Σ Γ value (tInd (mkInd kn i) u args) ->
  ctx_inst (typing Σ) Γ (skipn (context_assumptions uniform) args ++ [value])
    (List.rev (eliminator_argument_context kn u i component uniform nonuniform offset name)).
Proof.
  intros suffix parameters_closed indices_closed assumptions parameters spine typed.
  pose proof (ctx_inst_uniform_prefix_inv Σ Γ uniform suffix args offset
    parameters_closed parameters spine) as remaining.
  have unchanged : inst_context (unfold_local_definitions uniform) suffix = suffix.
  { rewrite (inst_context_ext _ _ (unfold_assumptions_identity _ assumptions)
      suffix suffix eq_refl). apply inst_context_identity. }
  rw (subst_context_unfold_uniform_lift uniform suffix offset indices_closed) unchanged in remaining.
  eapply eliminator_argument_spine; [exact remaining|].
  rw -(firstn_skipn (context_assumptions uniform) args) parameters in typed.
  exact typed.
Qed.

(** Saturating a recursive function first supplies the enclosing shared
    variables, then the arguments specific to this component. *)
Local Lemma ctx_inst_shared_return {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) F shared prefix tail args :
  let Γ := prefix ++ shared ++ F in
  wf Σ -> wf_local Σ Γ -> assumption_context shared ->
  closed_ctx shared -> closedn_ctx #|shared| tail ->
  ctx_inst (typing Σ) Γ args (List.rev (lift_context #|prefix| 0 tail)) ->
  ctx_inst (typing Σ) Γ (context_arguments shared #|prefix| ++ args)
    (List.rev (tail ++ shared)).
Proof.
  intros Γ wfΣ local assumptions shared_closed tail_closed tail_inst.
  pose proof (ctx_inst_context_arguments_at Σ F shared prefix wfΣ local) as shared_inst.
  rw (closed_ctx_lift _ _ _ shared_closed) in shared_inst.
  rw List.rev_app_distr. apply (ctx_inst_app shared_inst).
  pose proof (context_subst_fun (ctx_inst_context_subst shared_inst)
    (closed_context_arguments_substitution shared #|prefix| shared_closed)) as substitution.
  have unchanged : inst_context (unfold_local_definitions shared) tail = tail.
  { rewrite (inst_context_ext _ _ (unfold_assumptions_identity _ assumptions)
      tail tail eq_refl). apply inst_context_identity. }
  now rw substitution subst_telescope_subst_context
    (subst_context_unfold_uniform_lift shared tail #|prefix| tail_closed) unchanged.
Qed.

(** Substituting shared variables back into the return telescope only shifts
    their indices by the branch depth. This includes the return expression
    beneath the final scrutinee binder. *)
Local Lemma subst_shared_return shared tail result s offset :
  assumption_context shared ->
  closedn_ctx #|shared| (vass (mkBindAnn nAnon Relevant) s result :: tail) ->
  subst_context (map (lift0 offset) (unfolded_context_entries shared)) 0 tail =
    lift_context offset 0 tail /\
  subst (map (lift0 offset) (unfolded_context_entries shared)) #|tail| result =
    lift offset #|tail| result.
Proof.
  intros assumptions closed.
  set (ctx := vass (mkBindAnn nAnon Relevant) s result :: tail) in *.
  have unchanged : inst_context (unfold_local_definitions shared) ctx = ctx.
  { rewrite (inst_context_ext _ _ (unfold_assumptions_identity _ assumptions)
      ctx ctx eq_refl). apply inst_context_identity. }
  pose proof (subst_context_unfold_uniform_lift shared ctx offset closed) as agreement.
  rw unchanged /ctx subst_context_snoc lift_context_snoc in agreement.
  cbn [map_decl vass decl_body decl_type decl_sort Nat.add] in agreement.
  injection agreement as result_same tail_same. split; [exact tail_same|now rw Nat.add_0_r in result_same].
Qed.

(** Separate the shared and component arguments of a generated recursive call. *)
Local Lemma full_call_result_split shared tail result s offset args head out :
  assumption_context shared -> closed_ctx shared ->
  closedn_ctx #|shared| (vass (mkBindAnn nAnon Relevant) s result :: tail) ->
  apply_telescope (List.rev (tail ++ shared)) result s head []
    (context_arguments shared offset ++ args) = Some out ->
  ∑ values, context_subst (lift_context offset 0 tail) args values ×
    (out.(annotated_type) = subst0 values (lift offset #|tail| result)) ×
    (out.(annotated_sort) = s).
Proof.
  intros assumptions shared_closed closed applied.
  destruct (apply_telescope_spine _ _ _ _ _ _ _ applied) as [sub [made [_ result_type]]].
  pose proof (make_context_subst_spec _ _ _ made) as full. rw List.rev_involutive in full.
  destruct (context_subst_app full) as [residual prefix].
  have size := context_arguments_length shared offset.
  rw -size firstn_app firstn_all Nat.sub_diag /= app_nil_r in prefix.
  rw -size skipn_app skipn_all Nat.sub_diag /= in residual.
  pose proof (context_subst_fun prefix
    (closed_context_arguments_substitution shared offset shared_closed)) as same.
  destruct (subst_shared_return shared tail result s offset assumptions closed) as [tail_eq result_eq].
  rw same tail_eq in residual.
  exists (firstn #|tail| sub). split; [exact residual|]. split.
  - rw result_type -{1}(firstn_skipn #|tail| sub) subst_app_simpl same.
    rw -(context_subst_length residual) lift_context_length. now rw result_eq.
  - exact (apply_telescope_sort _ _ _ _ _ _ _ applied).
Qed.

(** The full call and the induction hypothesis apply the same motive after
    the shared variables have been supplied to the recursive function. *)
Local Lemma full_call_result_motive kn u mib s uniform nonuniform ctors F prefix i component
    params indices value head raw call motive :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let outer := ctors ++ preds ++ uniform in
  let Γ := prefix ++ outer ++ F in
  let Δ := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  nth_error mib.(ind_bodies) i = Some component ->
  assumption_context outer -> closed_ctx outer ->
  closedn_ctx #|outer| (vass (mkBindAnn nAnon Relevant) s raw.(annotated_value) :: Δ) ->
  P.make_pred (Δ ++ outer)
    (#|nonuniform| + #|P.get_indices u component| + 1 + #|ctors| + (#|mib.(ind_bodies)| - S i))
    (context_arguments nonuniform (S #|P.get_indices u component|))
    (context_arguments (P.get_indices u component) 1) (tRel 0) = Some raw ->
  apply_telescope (List.rev (Δ ++ outer)) raw.(annotated_value) s head []
    (context_arguments outer #|prefix| ++ params ++ indices ++ [value]) = Some call ->
  P.make_pred Γ (#|prefix| + #|ctors| + (#|mib.(ind_bodies)| - S i))
    params indices value = Some motive ->
  (call.(annotated_type) = motive.(annotated_value)) × (call.(annotated_sort) = s).
Proof.
  intros preds outer Γ Δ selected assumptions outer_closed closed returned called made.
  destruct (full_call_result_split outer Δ raw.(annotated_value) s #|prefix|
    (params ++ indices ++ [value]) head call assumptions outer_closed closed called)
    as [values [residual [result sorted]]].
  split; [|exact sorted]. rw result.
  have raw_spine := return_expression_spine kn u mib s uniform nonuniform ctors i component raw
    selected returned. fold Δ in raw_spine. rw raw_spine.
  have size := context_subst_length residual. rw lift_context_length in size.
  have arguments : to_extended_list (lift_context #|prefix| 0 Δ) = to_extended_list Δ.
  { unfold to_extended_list. now rw -!context_arguments_extended context_arguments_lift. }
  rw -arguments size.
  rw (substitute_lifted_canonical_spine values #|prefix| (lift_context #|prefix| 0 Δ)
    (eliminator_argument_context kn u i component uniform nonuniform
      (#|ctors| + #|mib.(ind_bodies)|) nAnon)
    (#|ctors| + (#|mib.(ind_bodies)| - S i)) s (params ++ indices ++ [value])
    (eq_sym (context_subst_length residual)) residual) eliminator_argument_context_lift.
  pose proof (make_pred_spine_in_context kn u mib s uniform nonuniform (prefix ++ ctors)
    (uniform ++ F) i component params indices value motive selected) as spine.
  cbn beta zeta in spine. rw length_app -!app_assoc in spine. unfold Γ, outer, preds in made.
  rw -!app_assoc in made. rw (spine made).
  f_equal; [f_equal; lia|]. f_equal. f_equal. lia.
Qed.

(** Type the generated recursive call used as an induction hypothesis. *)
Lemma make_rec_call_proof_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    kn u mib s uniform nonuniform
    ctors types prefix position d locals i component args r hyp proof :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let outer := ctors ++ preds ++ uniform in
  let full := map (fun ty => close_prods outer ty.2 ty.1) types in
  let functions := generated_fix_context s full in
  let Γ := prefix ++ outer ++ functions in
  wf Σ -> declared_minductive Σ kn mib ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib ->
  assumption_context uniform -> assumption_context outer -> wf_local Σ outer ->
    consistent_instance_ext Σ mib.(ind_universes) u -> wf_sort Σ s ->
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  map_option_out (mapi (fun j body =>
    P.make_return_type kn u j body s uniform nonuniform #|mib.(ind_bodies)| #|ctors| outer)
    mib.(ind_bodies)) = Some types ->
  nth_error mib.(ind_bodies) i = Some component ->
  wf_local Σ Γ -> nth_error Γ position = Some d ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) =
    (locals, tInd (mkInd kn i) u args, r) ->
  All (fun a => trivial_parameter_lifts Σ a = true)
    (firstn (context_assumptions uniform) args) ->
  map annotation_skeleton (firstn (context_assumptions uniform) args) =
    map annotation_skeleton (context_arguments uniform (#|locals| + #|prefix| + #|ctors| + #|preds|)) ->
  P.make_rec_call_hyp kn mib s (context_assumptions uniform) Γ
    (#|prefix| + #|ctors|) position
    (lift0 (S position) d.(decl_type)) d.(decl_sort) = Some (Some hyp) ->
  P.make_rec_call_proof kn mib (context_assumptions uniform) Γ (context_arguments outer #|prefix|)
    (#|prefix| + #|outer|) position
    (lift0 (S position) d.(decl_type)) d.(decl_sort) = Some (Some proof) ->
  typing Σ Γ proof hyp.1.
Proof.
  intros preds outer full functions Γ wfΣ declared formed uniform_assumptions outer_assumptions
    outer_local instance sorted split returns selected
    local found decomposed trivial parameters hyp_generated proof_generated.
  unfold P.make_rec_call_hyp in hyp_generated. rw decomposed in hyp_generated.
  cbn [inductive_mind inductive_ind] in hyp_generated. rw eqb_refl selected in hyp_generated.
  destruct (apply_source_rel (locals ++ Γ) (position + #|locals|)
    (context_arguments locals 0)) as [field|] eqn:field_applied; [|discriminate].
  destruct (P.make_pred (locals ++ Γ)
    (#|prefix| + #|ctors| + (#|mib.(ind_bodies)| - S i) + #|locals|)
    (skipn (context_assumptions uniform) (firstn mib.(ind_npars) args))
    (skipn mib.(ind_npars) args) field.(annotated_value)) as [motive|] eqn:motive_applied;
    [|discriminate].
  cbn in hyp_generated. injection hyp_generated as <-.
  unfold P.make_rec_call_proof in proof_generated. rw decomposed in proof_generated.
  cbn [inductive_mind inductive_ind] in proof_generated.
  rw eqb_refl selected field_applied in proof_generated.
  set (positionF := #|prefix| + #|outer| + (#|mib.(ind_bodies)| - S i) + #|locals|).
  set (prefix' := locals ++ prefix).
  set (varying := skipn (context_assumptions uniform) args ++ [field.(annotated_value)]).
  have shared_lift : map (lift0 #|locals|) (context_arguments outer #|prefix|) =
    context_arguments outer #|prefix'|.
  { unfold prefix'. rw length_app. apply lift_context_arguments_above. lia. }
  fold positionF varying in proof_generated. rw shared_lift in proof_generated.
  destruct (apply_rel (locals ++ Γ) positionF (context_arguments outer #|prefix'| ++ varying))
    as [call|] eqn:called; [|discriminate].
  cbn in proof_generated. injection proof_generated as <-.
  destruct (sequence_options_spec _ _ returns) as [types_size returns_at].
  rw mapi_length in types_size.
  assert (functions_size : #|functions| = #|mib.(ind_bodies)|).
  { unfold functions, full. now rw generated_fix_context_length length_map. }
  specialize (returns_at i). rw nth_error_mapi selected in returns_at.
  destruct (nth_error types i) as [ret|] eqn:ret_at; [|discriminate returns_at].
  cbn [option_map] in returns_at. injection returns_at as returned.
  pose proof (get_params_sep_partition _ _ _ _ _ split) as partition.
  destruct (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
    (count_uniform_parameters_bound _ _) split) as [uniform_count _].
  assert (bound : context_assumptions uniform <= mib.(ind_npars)).
  { rw uniform_count. apply count_uniform_parameters_bound. }
  destruct (apply_recursive_field_typing Σ Γ position d locals (mkInd kn i) u args r field
    wfΣ local found decomposed field_applied)
    as [mib' [component' [declared' [instance' [spine field_typed]]]]].
  assert (same : mib' = mib /\ component' = component).
  { assert (chosen : declared_inductive Σ (mkInd kn i) mib component)
      by (split; [exact declared|exact selected]).
    pose proof declared' as other.
    unshelve eapply declared_inductive_to_gen in chosen; tea.
    unshelve eapply declared_inductive_to_gen in other; tea.
    exact (declared_inductive_inj chosen other). }
  destruct same as [-> ->].
  assert (telescope : wf_local Σ ((P.get_indices u component ++ nonuniform) ++ uniform)).
  { pose proof (conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) (u := u)
      localenv_nil declared' instance).1 as wellformed.
    rw app_context_nil_l
      (ind_telescope_parameter_partition mib component u uniform nonuniform partition) in wellformed.
    exact wellformed. }
  rw (ind_telescope_parameter_partition mib component u uniform nonuniform partition) in spine.
  have ambient : prefix' ++ outer ++ functions = locals ++ Γ.
  { unfold prefix', Γ. now rw -app_assoc. }
  have scoped := closed_wf_local wfΣ telescope.
  rw closedn_ctx_app in scoped. move/andP: scoped => [uniform_closed indices_closed].
  set (depth := #|prefix'| + #|ctors| + #|preds|).
  set (above := prefix' ++ ctors ++ preds).
  set (n := context_assumptions uniform).
  set (shared := context_arguments uniform depth).
  set (corrected := shared ++ skipn n args).
  have above_depth : #|above| = depth.
  { unfold above, depth. now rw !length_app. }
  have view : All2 (fun a a' => (∑ i, (annotation_skeleton a = tRel i) × (a' = tRel i)))
    (firstn n args) (to_extended_list_k uniform #|above|).
  { apply uniform_skeleton_agreement. rw -context_arguments_extended above_depth.
    unfold depth, prefix'. now rw length_app. }
  have parent : locals ++ Γ = functions ,,, uniform ,,, above.
  { unfold above, outer, app_context in *. rw -ambient. now rw -!app_assoc. }
  have walks : ctx_inst (typing Σ) (locals ++ Γ)
      corrected (List.rev ((P.get_indices u component ++ nonuniform) ++ uniform)) ×
    conv_ctx_inst (convSpec0 typing Σ) (locals ++ Γ) args corrected
      (List.rev ((P.get_indices u component ++ nonuniform) ++ uniform)).
  { rewrite parent in spine |- *.
    have local_parent := typing_wf_local field_typed.
    rw parent in local_parent.
    unfold corrected, shared. rw context_arguments_extended -above_depth.
    exact (replace_uniform_prefix wfΣ
      functions uniform (P.get_indices u component ++ nonuniform) above args local_parent telescope spine
        trivial view). }
  destruct walks as [new_spine conversion].
  have canonical_field : typing Σ (locals ++ Γ) field.(annotated_value) (tInd (mkInd kn i) u corrected).
  { eapply (retype_recursive_field_parameters wfΣ declared' field_typed).
    now rw (ind_telescope_parameter_partition mib component u uniform nonuniform partition). }
  have shared_count : #|shared| = n by apply context_arguments_length.
  have new_prefix : firstn n corrected = shared.
  { unfold corrected. now rw -shared_count firstn_app_left. }
  have new_suffix : skipn n corrected = skipn n args.
  { unfold corrected. now rw -{1}shared_count skipn_app skipn_all Nat.sub_diag. }
  pose proof (inductive_spine_complete_assumptions Σ (locals ++ Γ) kn u i component
    uniform nonuniform depth corrected field.(annotated_value) (nNamed "x")
    uniform_closed indices_closed uniform_assumptions new_prefix new_spine canonical_field) as local_spine.
  fold n in local_spine. rw new_suffix in local_spine.
  set (Δ := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|)).
  have varying_spine : ctx_inst (typing Σ) (locals ++ Γ) varying (List.rev (lift_context #|prefix'| 0 Δ)).
  { change Δ with (eliminator_argument_context kn u i component uniform nonuniform
      (#|mib.(ind_bodies)| + #|ctors|) (nNamed "x")).
    rw eliminator_argument_context_lift. unfold depth, preds in local_spine.
    rw make_pred_context_length in local_spine. unfold varying.
    replace (#|prefix'| + (#|mib.(ind_bodies)| + #|ctors|))
      with (#|prefix'| + #|ctors| + #|mib.(ind_bodies)|) by lia. exact local_spine. }
  set (closed_type := close_prods outer ret.2 ret.1).
  have closed_at : nth_error full i = Some closed_type.
  { unfold full, closed_type. now rw nth_error_map ret_at. }
  set (declF := vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) closed_type.2 (lift0 i closed_type.1)).
  have func_at : nth_error (locals ++ Γ) positionF = Some declF.
  { rw -ambient. unfold positionF. rw nth_error_app_ge; [unfold prefix'; rw length_app; lia|].
    rw nth_error_app_ge; [unfold prefix'; rw length_app; lia|].
    unfold prefix'. rw length_app.
    replace (#|prefix| + #|outer| + (#|mib.(ind_bodies)| - S i) + #|locals| -
      (#|locals| + #|prefix|) - #|outer|) with (#|mib.(ind_bodies)| - S i) by lia.
    apply (generated_fix_context_lookup s) in closed_at. unfold full in closed_at. now rw length_map
      types_size in closed_at. }
  have outer_closed := closed_wf_local wfΣ outer_local.
  have returned' := returned. rw -(make_pred_context_length kn u mib s uniform nonuniform) in returned'.
  have ret_typed := TypeChecking.make_return_type_typing (gcc := gcc) Σ mib kn u s wfΣ declared instance
    uniform nonuniform ctors i component ret split selected outer_local returned'.
  have ret_closed := subject_closed (wfΣ := wfΣ) ret_typed.
  have closed0 : closedn 0 closed_type.1.
  { unfold closed_type, close_prods. cbn [fst]. rw closedn_it_mkProd_or_LetIn outer_closed.
    exact ret_closed. }
  have function_type : lift0 (S positionF) declF.(decl_type) = closed_type.1.
  { unfold declF. cbn [decl_type vass]. now rw !lift_closed. }
  destruct (make_return_type_lift_decompose kn u i component s uniform nonuniform
    #|mib.(ind_bodies)| #|ctors| outer ret 0 returned)
    as [raw [raw_generated [ret_shape _]]]. fold Δ in raw_generated, ret_shape.
  have closed_tel : closedn_ctx #|outer| (vass (mkBindAnn nAnon Relevant) s raw.(annotated_value) :: Δ).
  { rw ret_shape in ret_closed. cbn [close_prods fst] in ret_closed.
    rw closedn_it_mkProd_or_LetIn in ret_closed. now rw closedn_ctx_cons. }
  have closed_tail : closedn_ctx #|outer| Δ.
  { rw closedn_ctx_cons in closed_tel. now move/andP: closed_tel => []. }
  have full_spine := ctx_inst_shared_return (gcc := gcc) Σ functions outer prefix' Δ varying wfΣ.
  cbn beta zeta in full_spine. rw ambient in full_spine.
  specialize (full_spine (typing_wf_local field_typed) outer_assumptions outer_closed closed_tail
    varying_spine).
  have canonical : closed_type.1 = it_mkProd_or_LetIn (Δ ++ outer) s raw.(annotated_value).
  { unfold closed_type. rw ret_shape. cbn [close_prods fst snd]. now rw it_mkProd_or_LetIn_app. }
  have function_sort : declF.(decl_sort) = it_sort_of_prod (Δ ++ outer) s.
  { unfold declF, closed_type. rw ret_shape. cbn [close_prods decl_sort vass fst snd].
    now rw it_sort_of_prod_app. }
  have decomposed_call : decompose_prod_decls (lift0 (S positionF) declF.(decl_type)) declF.(decl_sort) =
    (Δ ++ outer, raw.(annotated_value), s).
  { rw function_type canonical function_sort. apply decompose_closed_spine.
    exact (make_pred_isApp _ _ _ _ _ _ raw_generated). }
  destruct (annotated_typing_boundary (wfΣ := wfΣ)
    (type_Rel Σ _ _ _ (typing_wf_local field_typed) func_at)) as [r' sortedF].
  rw function_type canonical in sortedF.
  pose proof (apply_rel_typing Σ _ _ _ _ _ _ _ _ _ wfΣ (typing_wf_local field_typed)
    func_at decomposed_call ltac:(now rw function_type canonical) sortedF full_spine called) as call_typed.
  pose proof called as applied. unfold apply_rel in applied. rw func_at decomposed_call in applied.
  have partition_args := skipn_firstn_partition args (context_assumptions uniform) mib.(ind_npars) bound.
  unfold varying in applied. rw -partition_args -app_assoc in applied.
  have motive_at : P.make_pred (prefix' ++ outer ++ functions)
    (#|prefix'| + #|ctors| + (#|mib.(ind_bodies)| - S i))
    (skipn (context_assumptions uniform) (firstn mib.(ind_npars) args)) (skipn mib.(ind_npars) args)
    field.(annotated_value) = Some motive.
  { rw ambient. unfold prefix'. rw length_app.
    replace (#|locals| + #|prefix| + #|ctors| + (#|mib.(ind_bodies)| - S i))
      with (#|prefix| + #|ctors| + (#|mib.(ind_bodies)| - S i) + #|locals|) by lia.
    exact motive_applied. }
  destruct (full_call_result_motive kn u mib s uniform nonuniform ctors functions prefix' i component
    _ _ _ _ _ _ _ selected outer_assumptions outer_closed closed_tel raw_generated applied motive_at)
    as [call_type call_sort].
  have motive_spine : ctx_inst (typing Σ) (locals ++ Γ) varying
    (List.rev (eliminator_argument_context kn u i component uniform nonuniform depth nAnon)).
  { eapply ctx_inst_same_types; [exact local_spine|]. apply All2_rev. apply
    eliminator_argument_context_names. }
  have motive_checked := apply_motive_typing_in_context (gcc := gcc) Σ kn u mib s uniform nonuniform
    (prefix' ++ ctors) (uniform ++ functions) i component varying motive wfΣ selected.
  cbn beta zeta in motive_checked. rw length_app -!app_assoc in motive_checked.
  unfold outer, preds in ambient, motive_at. rw -!app_assoc in ambient, motive_at.
  rw ambient in motive_checked, motive_at.
  unfold P.make_pred in motive_at. rw app_assoc partition_args in motive_at.
  have motive_typed : typing Σ (locals ++ Γ) motive.(annotated_value) (tSort s).
  { apply motive_checked; [exact (typing_wf_local field_typed)| |exact motive_at].
    unfold depth, preds in motive_spine. now rw make_pred_context_length in motive_spine. }
  have call_sorted : typing Σ (locals ++ Γ) call.(annotated_type) (tSort call.(annotated_sort)).
  { now rw call_type call_sort. }
  pose proof (close_lambdas_typing_prod Σ Γ locals call wfΣ call_typed call_sorted) as closed.
  cbn [close_lambdas annotated_value] in closed. now rw call_type call_sort in closed.
Qed.

End RecursiveCalls.

(** ** 6.4. Shape of generated definitions *)
Module Export Definitions.
(** Lookup and shape of generated mutual definitions. *)

Lemma elimination_permissions_completed mib s :
  forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s)
    mib.(ind_bodies) = true ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies).
Proof.
  intro permitted. eapply All_impl; [exact (forallb_All _ _ permitted)|].
  intros component allowed missing.
  change (is_allowed_ind_elimination component.(ind_kelim) s = true) in allowed.
  rw missing in allowed. discriminate.
Qed.

(** Recover the absence of eta records for every mutual component. *)
Lemma non_eta_components mib (source_no_eta : forallb (fun component => negb (eta_record component))
  mib.(ind_bodies) = true) :
  All (fun component => eta_record component = false) mib.(ind_bodies).
Proof.
  eapply All_impl; [exact (forallb_All _ _ (source_no_eta))|].
  intros component checked. apply negb_true_iff. exact checked.
Qed.

(** Expose a selected definition from successful mutual body generation. *)
Lemma body_definition_entry kn u mib s uniform nonuniform ctors types defs i component ty :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let shared := lift_context #|mib.(ind_bodies)| 0 outer in
  let full := map (fun ty => close_prods outer ty.2 ty.1) types in
  body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  nth_error mib.(ind_bodies) i = Some component -> nth_error types i = Some ty ->
  ∑ out,
    (P.make_case kn u mib s i component uniform nonuniform #|ctors| shared
      (body_component_context kn u mib s uniform nonuniform ctors i component ++
       shared ++ generated_fix_context s full) = Some out) ×
    (nth_error defs i = Some
      {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
         dtype := (close_prods outer ty.2 ty.1).1; dsort := (close_prods outer ty.2 ty.1).2;
         dbody := (close_lambdas shared (close_lambdas
           (body_component_context kn u mib s uniform nonuniform ctors i component) out)).(annotated_value);
         rarg := context_assumptions outer + ((mib.(ind_npars) - count_uniform_parameters kn mib) +
           #|context_arguments component.(ind_indices) 0|) |}).
Proof.
  intros outer shared full generated selected type_at.
  destruct (sequence_options_spec _ _ generated) as [_ entries].
  specialize (entries i). rw nth_error_mapi selected in entries. cbn [option_map] in entries.
  rw nth_error_map type_at in entries.
  destruct (P.make_case _ _ _ _ _ _ _ _ _ _ _) as [out|] eqn:made.
  - exists out. split; [reflexivity|].
    destruct (nth_error defs i) as [d|] eqn:found; [|discriminate].
    cbn [option_map] in entries. injection entries as <-. reflexivity.
  - destruct (nth_error defs i); discriminate.
Qed.

(** Identify the recursive context of the generated mutual block. *)
Lemma body_definitions_fix_context kn u mib s uniform nonuniform ctors types defs :
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let shared := lift_context #|mib.(ind_bodies)| 0 outer in
  let full := map (fun ty => close_prods outer ty.2 ty.1) types in
  body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  fix_context defs = generated_fix_context s full.
Proof.
  intros returns outer shared full definitions.
  pose proof (return_types_length _ _ _ _ _ _ _ _ returns) as type_count.
  pose proof (definitions_length _ _ _ _ _ _ _ _ _ definitions) as def_count.
  change (List.rev (mapi (fun i d => vass d.(dname) d.(dsort) (lift0 i d.(dtype))) defs) =
    List.rev (mapi (fun i ty =>
      vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) ty.2 (lift0 i ty.1)) full)).
  f_equal. apply nth_error_ext. intro i. rw !nth_error_mapi /full nth_error_map.
  destruct (nth_error defs i) as [d|] eqn:def_at;
    destruct (nth_error types i) as [ty|] eqn:type_at; cbn [option_map]; [| | |reflexivity].
  - destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:selected.
    + destruct (body_definition_entry kn u mib s uniform nonuniform ctors types defs
        i component ty definitions selected type_at) as [out [_ found]].
      rw def_at in found. injection found as ->. reflexivity.
    + apply nth_error_None in selected.
      pose proof (nth_error_Some_length type_at). lia.
  - apply nth_error_None in type_at.
    pose proof (nth_error_Some_length def_at). lia.
  - apply nth_error_None in def_at.
    pose proof (nth_error_Some_length type_at). lia.
Qed.

(** Recover the type, body and recursive position of a generated definition. *)
Lemma body_definition_data kn u mib s uniform nonuniform ctors types defs i d :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let shared := lift_context #|mib.(ind_bodies)| 0 outer in
  let full := map (fun ty => close_prods outer ty.2 ty.1) types in
  body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  nth_error defs i = Some d ->
  ∑ component ty out,
    (nth_error mib.(ind_bodies) i = Some component) × (nth_error types i = Some ty) ×
    (P.make_case kn u mib s i component uniform nonuniform #|ctors| shared
      (body_component_context kn u mib s uniform nonuniform ctors i component ++
       shared ++ generated_fix_context s full) = Some out) ×
    (d = {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
         dtype := (close_prods outer ty.2 ty.1).1; dsort := (close_prods outer ty.2 ty.1).2;
         dbody := (close_lambdas shared (close_lambdas
           (body_component_context kn u mib s uniform nonuniform ctors i component) out)).(annotated_value);
         rarg := context_assumptions outer + ((mib.(ind_npars) - count_uniform_parameters kn mib) +
           #|context_arguments component.(ind_indices) 0|) |}).
Proof.
  intros outer shared full generated found.
  destruct (sequence_options_spec _ _ generated) as [_ entries].
  specialize (entries i). rw nth_error_mapi found in entries.
  destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:selected;
    [|discriminate]. cbn [option_map] in entries.
  rw nth_error_map in entries. destruct (nth_error types i) as [ty|] eqn:type_at; [|discriminate].
  destruct (P.make_case _ _ _ _ _ _ _ _ _ _ _) as [out|] eqn:made; [|discriminate].
  exists component, ty, out. repeat split; try reflexivity; try exact made.
  injection entries as <-. reflexivity.
Qed.


End Definitions.

(** ** 6.5. Case metadata and declaration contexts *)
Module Export CaseViews.
(** Generated case metadata and predicate contexts. *)

Lemma make_case_result kn u mib s i component uniform nonuniform nctors shared Γ out :
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  ∑ result,
    (P.make_pred Γ
      (#|nonuniform| + #|P.get_indices u component| + 1 + nctors +
        (#|mib.(ind_bodies)| - S i))
      (context_arguments nonuniform (S #|P.get_indices u component|))
      (context_arguments (P.get_indices u component) 1) (tRel 0) = Some result) ×
    (out.(annotated_type) = result.(annotated_value)) ×
    (out.(annotated_sort) = s).
Proof.
  unfold P.make_case. intro generated.
  match type of generated with
  | context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [pred_return|]
  end; [|discriminate].
  match type of generated with
  | context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [branches|]
  end; [|discriminate].
  match type of generated with
  | context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [result|] eqn:result_made
  end; [|discriminate].
  injection generated as <-. exists result. split; [reflexivity|]. split; reflexivity.
Qed.

(** Closing the case result recovers the generated component return type. *)
Lemma make_case_return_product kn u mib s uniform nonuniform ctors F i component ty out :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let ctx := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  P.make_return_type kn u i component s uniform nonuniform #|mib.(ind_bodies)| #|ctors| outer = Some ty ->
  P.make_case kn u mib s i component uniform nonuniform #|ctors| outer (ctx ++ outer ++ F) = Some out ->
  close_prods ctx out.(annotated_sort) out.(annotated_type) = ty.
Proof.
  intros outer ctx returned generated.
  unfold P.make_return_type in returned. fold ctx in returned.
  destruct (P.make_pred (ctx ++ outer) _ _ _ _) as [result|] eqn:made; [|discriminate].
  injection returned as <-.
  destruct (make_case_result _ _ _ _ _ _ _ _ _ _ _ _ generated)
    as [actual [found [type_eq sort_eq]]].
  unfold P.make_pred, apply_rel in made, found. rw app_assoc in found.
  match type of made with
  | context [nth_error ?Γ ?pos] =>
      destruct (nth_error Γ pos) as [d|] eqn:decl; [|discriminate];
      rewrite (@nth_error_app_left _ Γ F pos d decl) in found
  end.
  rw made in found. injection found as <-. now rw type_eq sort_eq.
Qed.

(** Substitute into a motive application while cancelling its lifted telescope. *)
Local Lemma substitute_motive_spine values Ξ position s args :
  subst0 values
    (mkApps (tRel (#|values| + position))
      (app_spine (lift_context #|values| 0 Ξ) (Sort.super s) (tSort s) args)) =
  mkApps (tRel position)
    (app_spine Ξ (Sort.super s) (tSort s) (map (subst0 values) args)).
Proof.
  rw subst0_inst inst_mkApps inst_app_spine.
  rw (inst_context_insert_cancel values 0 Ξ) lift0_context.
  cbn [inst].
  rw (subst_consn_ge (l := values) (i := #|values| + position) (σ := ids) ltac:(lia)).
  replace (#|values| + position - #|values|) with position by lia.
  f_equal. f_equal. apply map_ext. intro t. symmetry. apply subst0_inst.
Qed.

(** Expose the motive applications and cached metadata of a generated case. *)
Lemma generated_case_data kn u mib s i component uniform nonuniform nctors shared Γ out ci p branches :
  let indices := P.get_indices u component in
  let nindices := #|indices| in
  let ninds := #|mib.(ind_bodies)| in
  let extra := ninds + nctors in
  let depth := #|nonuniform| + nindices + 1 in
  let params := context_arguments uniform (extra + depth) ++
    context_arguments nonuniform (S nindices) in
  let pred_indices := PCUICEnvironment.lift_context (S nindices) 0
    (PCUICEnvironment.lift_context extra #|nonuniform| indices) in
  let pred_ctx := vass (mkBindAnn nAnon component.(ind_relevance))
    (subst_instance_sort u component.(ind_sort))
    (tInd (mkInd kn i) u (map (lift0 nindices) params ++
      context_arguments pred_indices 0)) :: pred_indices in
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  ∑ pred_return result,
    (ci = {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |}) ×
    (P.make_pred (pred_ctx ++ Γ)
      (depth + nctors + (ninds - S i) + S nindices)
      (context_arguments nonuniform (S nindices + S nindices))
      (context_arguments indices 1) (tRel 0) = Some pred_return) ×
    (p.(preturn) = pred_return.(annotated_value)) ×
    (p.(pparams) = params) × (p.(pindices) = context_arguments indices 1) ×
    (p.(puinst) = u) × (p.(psort) = s) ×
    (p.(pcontext) = ind_predicate_context (mkInd kn i) mib component) ×
    (P.make_pred Γ (depth + nctors + (ninds - S i))
      (context_arguments nonuniform (S nindices))
      (context_arguments indices 1) (tRel 0) = Some result) ×
    (out.(annotated_type) = result.(annotated_value)) × (out.(annotated_sort) = s).
Proof.
  intros indices nindices ninds extra depth params pred_indices pred_ctx generated shape.
  unfold P.make_case in generated. fold indices nindices ninds extra depth params pred_indices pred_ctx
    in generated.
  destruct (P.make_pred (pred_ctx ++ Γ)
    (depth + nctors + (ninds - S i) + S nindices)
    (context_arguments nonuniform (S nindices + S nindices))
    (context_arguments indices 1) (tRel 0)) as [pred_return|] eqn:predicate_made;
    [|discriminate].
  match type of generated with
  | context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [generated_branches|]
  end; [|discriminate].
  destruct (P.make_pred Γ (depth + nctors + (ninds - S i))
    (context_arguments nonuniform (S nindices))
    (context_arguments indices 1) (tRel 0)) as [result|] eqn:result_made;
    [|discriminate].
  injection generated as <-. cbn [annotated_value] in shape.
  injection shape as <- <- <-.
  exists pred_return, result. repeat split; reflexivity.
Qed.

(** Canonical case variables are fixed by their own instantiation. *)
Local Lemma case_variables_self_substitution indices :
  assumption_context indices ->
  let args := context_arguments indices 1 ++ [tRel 0] in
  (#|List.rev args| = S #|indices|) ×
  (map (subst0 (List.rev args)) args = args).
Proof.
  intros assumptions args.
  assert (count : context_assumptions indices = #|indices|).
  { induction assumptions; cbn; congruence. }
  assert (size : #|args| = S #|indices|).
  { unfold args. rw length_app context_arguments_length count. cbn [length]. lia. }
  split; [now rw List.length_rev|].
  set (Δ := vass (mkBindAnn nAnon Relevant) Sort.type0 (tSort Sort.type0) :: indices).
  assert (shape : to_extended_list Δ = args).
  { unfold Δ, to_extended_list. rw -context_arguments_extended context_arguments_cons.
    cbn [vass decl_body]. rw (lift_context_arguments_above indices 0 1 0 ltac:(lia)).
    reflexivity. }
  assert (assumptions' : assumption_context Δ) by (constructor; exact assumptions).
  pose proof (context_subst_assumption_context Δ args assumptions' ltac:(unfold Δ; cbn [length]; lia)) as
    substituted.
  pose proof (context_subst_subst_to_extended_list_k substituted) as identity.
  change (map (subst0 (List.rev args)) (to_extended_list Δ) = args) in identity.
  now rw shape in identity.
Qed.

(** Instantiate the generated case return expression. *)
Local Lemma generated_case_return_substitution kn u mib s i component uniform nonuniform nctors shared
  prefix suffix out ci p branches :
  let Γ := prefix ++ P.make_pred_context kn u mib s uniform nonuniform ++ suffix in
  nth_error mib.(ind_bodies) i = Some component ->
  #|prefix| = #|nonuniform| + #|P.get_indices u component| + 1 + nctors ->
  assumption_context (P.get_indices u component) ->
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  subst0 (List.rev (p.(pindices) ++ [tRel 0])) p.(preturn) = out.(annotated_type).
Proof.
  intros Γ selected prefix_size indices_assumptions generated shape.
  destruct (generated_case_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ generated shape)
    as [pred_return [result [ci_eq [predicate_made [return_eq [params_eq [indices_eq
      [instance_eq [sort_eq [cache_eq [result_made [type_eq out_sort]]]]]]]]]]]].
  rw return_eq indices_eq type_eq.
  set (indices := P.get_indices u component) in *.
  set (values := List.rev (context_arguments indices 1 ++ [tRel 0])).
  destruct (case_variables_self_substitution indices indices_assumptions) as [value_count self].
  fold values in value_count, self.
  match type of predicate_made with
  | P.make_pred (?fresh ++ Γ) _ _ _ _ = _ => set (fresh_ctx := fresh) in *
  end.
  assert (fresh_size : #|fresh_ctx| = S #|indices|).
  { unfold fresh_ctx. cbn [length]. rw !(lift_context_length _ _ _). reflexivity. }
  assert (predicate_spine : pred_return.(annotated_value) =
    mkApps (tRel (#|values| + (#|prefix| + (#|mib.(ind_bodies)| - S i))))
      (app_spine (lift_context #|values| 0
        (eliminator_argument_context kn u i component uniform nonuniform
          (#|prefix| + #|mib.(ind_bodies)|) nAnon))
        (Sort.super s) (tSort s)
        (context_arguments nonuniform (S #|indices| + S #|indices|) ++
          context_arguments indices 1 ++ [tRel 0]))).
  { pose proof (make_pred_spine_in_context kn u mib s uniform nonuniform
      (fresh_ctx ++ prefix) suffix i component
      (context_arguments nonuniform (S #|indices| + S #|indices|))
      (context_arguments indices 1) (tRel 0) pred_return selected) as applied.
    cbn beta zeta in applied.
    rw !length_app fresh_size in applied.
    assert (made : P.make_pred
      ((fresh_ctx ++ prefix) ++ P.make_pred_context kn u mib s uniform nonuniform ++ suffix)
      (S #|indices| + #|prefix| + (#|mib.(ind_bodies)| - S i))
      (context_arguments nonuniform (S #|indices| + S #|indices|))
      (context_arguments indices 1) (tRel 0) = Some pred_return).
    { rw -app_assoc. unfold Γ in predicate_made. rw prefix_size.
      replace (S #|indices| + (#|nonuniform| + #|indices| + 1 + nctors) +
        (#|mib.(ind_bodies)| - S i)) with
        (#|nonuniform| + #|indices| + 1 + nctors +
          (#|mib.(ind_bodies)| - S i) + S #|indices|) by lia.
      exact predicate_made. }
    specialize (applied made).
    rw value_count eliminator_argument_context_lift.
    replace (S #|indices| + (#|prefix| + (#|mib.(ind_bodies)| - S i))) with
      (S #|indices| + #|prefix| + (#|mib.(ind_bodies)| - S i)) by lia.
    replace (S #|indices| + (#|prefix| + #|mib.(ind_bodies)|)) with
      (S #|indices| + #|prefix| + #|mib.(ind_bodies)|) by lia.
    exact applied. }
  rw predicate_spine substitute_motive_spine map_app.
  rw self.
  replace (S #|indices| + S #|indices|) with (#|values| + S #|indices|) by lia.
  rw subst_context_arguments_outer.
  symmetry. apply (make_pred_spine_in_context kn u mib s uniform nonuniform prefix suffix i component
    (context_arguments nonuniform (S #|indices|)) (context_arguments indices 1) (tRel 0) result selected).
  unfold Γ in result_made. rw prefix_size. exact result_made.
Qed.

(** Universe instantiation preserves the assumption-only context property. *)
Lemma assumption_context_subst_instance u Δ :
  assumption_context Δ -> assumption_context (subst_instance u Δ).
Proof. induction 1; cbn [subst_instance]; constructor; assumption. Qed.

(** Identify the context substitution used by the generated case. *)
Local Lemma generated_case_context_substitution ind mib component p :
  assumption_context component.(ind_indices) ->
  p.(pcontext) = ind_predicate_context ind mib component ->
  p.(pindices) = context_arguments (P.get_indices p.(puinst) component) 1 ->
  context_subst (case_predicate_context ind mib component p)
    (p.(pindices) ++ [tRel 0]) (List.rev (p.(pindices) ++ [tRel 0])).
Proof.
  intros indices_assumptions cache indices_eq.
  assert (cached : eq_context_upto_names p.(pcontext) (ind_predicate_context ind mib component)).
  { rw cache. reflexivity. }
  apply context_subst_assumption_context.
  - rw (case_predicate_context_eq cached).
    unfold PCUICCases.inst_case_predicate_context, inst_case_context.
    apply assumption_context_subst_ctx. apply assumption_context_subst_instance.
    rw cache. unfold ind_predicate_context. constructor.
    unfold expand_lets_ctx, expand_lets_k_ctx.
    apply assumption_context_subst_ctx. now apply assumption_context_lift_context.
  - rw (case_predicate_context_eq cached).
    unfold PCUICCases.inst_case_predicate_context, inst_case_context.
    rw subst_context_length subst_instance_length cache ind_predicate_context_length.
    rw indices_eq length_app context_arguments_length.
    unfold P.get_indices. rw context_assumptions_subst_instance.
    assert (count : context_assumptions component.(ind_indices) = #|component.(ind_indices)|).
    { induction indices_assumptions; cbn; congruence. }
    rw count. cbn [length]. lia.
Qed.

(** Relate the generated case result to the instantiated predicate result. *)
Lemma generated_case_result_conversion {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn u mib s i component
    uniform nonuniform nctors shared prefix suffix out ci p branches :
  let Γ := prefix ++ P.make_pred_context kn u mib s uniform nonuniform ++ suffix in
  wf Σ -> declared_minductive Σ kn mib ->
  nth_error mib.(ind_bodies) i = Some component ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  assumption_context component.(ind_indices) ->
  assumption_context (P.get_indices u component ++ nonuniform) ->
  #|prefix| = #|nonuniform| + #|P.get_indices u component| + 1 + nctors ->
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  typing Σ (case_predicate_context ci.(ci_ind) mib component p ++ Γ) p.(preturn) (tSort s) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s mib component
    p.(pindices) (case_predicate_context ci.(ci_ind) mib component p) ->
  typing Σ Γ (tRel 0) (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  typing Σ Γ out.(annotated_type) (tSort s) ×
  convSpec0 typing Σ Γ
    (case_type (case_predicate_context ci.(ci_ind) mib component p) p p.(pindices) (tRel 0))
    out.(annotated_type) (tSort s).
Proof.
  intros Γ wfΣ declared selected partition raw_indices suffix_assumptions prefix_size generated shape
    predicate_typed side scrutinee_typed.
  destruct (generated_case_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ generated shape)
    as [pred_return [result [ci_eq [predicate_made [return_eq [params_eq [indices_eq
      [instance_eq [sort_eq [cache_eq [result_made [type_eq out_sort]]]]]]]]]]]].
  subst ci. cbn [ci_ind] in *.
  assert (indices_assumptions : assumption_context (P.get_indices u component)).
  { unfold P.get_indices. now apply assumption_context_subst_instance. }
  pose proof (generated_case_return_substitution kn u mib s i component uniform nonuniform
    nctors shared prefix suffix out _ p branches selected prefix_size indices_assumptions generated
      shape) as substituted_return.
  assert (substituted_context : context_subst (case_predicate_context (mkInd kn i) mib component p)
    (p.(pindices) ++ [tRel 0]) (List.rev (p.(pindices) ++ [tRel 0]))).
  { eapply generated_case_context_substitution; [exact raw_indices|exact cache_eq|].
    now rw instance_eq. }
  pose proof (case_type_beta (wfΣ := wfΣ)
    (ci := {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |})
    (md := mib) (id := component) (Γ := Γ) (p := p) (indices := p.(pindices)) (c := tRel 0) (ps := s)
    (τ := List.rev (p.(pindices) ++ [tRel 0]))
    (conj declared selected) predicate_typed side
    scrutinee_typed substituted_context) as beta.
  split; [|now rw substituted_return in beta].
  rw -substituted_return.
  pose proof (case_predicate_ctx_inst (wfΣ := wfΣ) (ci := {| ci_ind := mkInd kn i; ci_npar :=
    mib.(ind_npars); ci_relevance := relevance_of_sort s |}) (typing_wf_local scrutinee_typed)
    (conj declared selected) side scrutinee_typed) as instantiated.
  have values := context_subst_fun (ctx_inst_context_subst instantiated) substituted_context.
  have variables := ctx_inst_subslet (positivity_stable := syntactic_positivity_stable) (gcc := gcc) (wfΣ
    := wfΣ) (typing_wf_local predicate_typed) instantiated.
  rw values in variables.
  exact (substitution (Δ := []) (wfΣ := wfΣ) variables predicate_typed).
Qed.

(** Account for lifting the prefix of a generated inductive application. *)
Local Lemma make_ind_lift_prefix kn u i uniform nonuniform indices extra prefix :
  lift prefix #|indices| (P.make_ind kn u i uniform nonuniform indices extra) =
  tInd (mkInd kn i) u
    (context_arguments uniform (extra + #|nonuniform| + #|indices| + prefix) ++
      context_arguments nonuniform (#|indices| + prefix) ++
      context_arguments indices 0).
Proof.
  unfold P.make_ind. cbn [lift]. rw !map_app.
  rw (lift_context_arguments_above uniform (extra + #|nonuniform| + #|indices|)
    prefix #|indices| ltac:(lia)).
  rw (lift_context_arguments_above nonuniform #|indices| prefix #|indices| ltac:(lia)).
  rw (lift_context_arguments_below indices 0 prefix #|indices| ltac:(lia)).
  replace (prefix + (extra + #|nonuniform| + #|indices|)) with
    (extra + #|nonuniform| + #|indices| + prefix) by lia.
  replace (prefix + #|indices|) with (#|indices| + prefix) by lia.
  reflexivity.
Qed.

(** Type a generated inductive application under additional prefix declarations. *)
Local Lemma make_ind_typing_under_prefix {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn mib i component u
    uniform nonuniform extra prefix :
  wf Σ -> declared_inductive Σ (mkInd kn i) mib component ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  wf_local Σ (extra ++ uniform) ->
  wf_local Σ (prefix ++ lift_context #|extra| 0 nonuniform ++ extra ++ uniform) ->
  typing Σ
    (lift_context #|prefix| 0 (lift_context #|extra| #|nonuniform| (P.get_indices u component)) ++
      prefix ++ lift_context #|extra| 0 nonuniform ++ extra ++ uniform)
    (tInd (mkInd kn i) u
      (context_arguments uniform
        (#|extra| + #|nonuniform| + #|P.get_indices u component| + #|prefix|) ++
       context_arguments nonuniform (#|P.get_indices u component| + #|prefix|) ++
       context_arguments (P.get_indices u component) 0))
    (tSort (subst_instance_sort u component.(ind_sort))).
Proof.
  intros wfΣ declared instance partition extra_local ambient.
  pose proof (make_ind_typing Σ kn mib i component u uniform nonuniform extra
    wfΣ declared instance partition extra_local) as source.

  pose proof (weakening_typing (wfΣ := wfΣ)
    (Γ := lift_context #|extra| 0 nonuniform ++ extra ++ uniform)
    (Γ' := lift_context #|extra| #|nonuniform| (P.get_indices u component))
    (Γ'' := prefix) ambient source) as typed.
  rw lift_context_length make_ind_lift_prefix in typed.
  exact typed.
Qed.

(** Expanding context definitions preserves the canonical assumption arguments. *)
Local Lemma context_arguments_expanded_context params fields offset :
  context_arguments (expand_lets_ctx params fields) offset =
    context_arguments fields offset.
Proof.
  unfold expand_lets_ctx, expand_lets_k_ctx.
  rw !context_arguments_extended to_extended_list_k_subst.
  unfold to_extended_list_k, lift_context. apply reln_fold.
Qed.

(** Expose the canonical predicate context of a generated case. *)
Local Lemma canonical_predicate_context_shape {cf : checker_flags}
    (Σ : global_env_ext) ind mib component p :
  p.(pcontext) = ind_predicate_context ind mib component ->
  consistent_instance_ext Σ mib.(ind_universes) p.(puinst) ->
  context_assumptions mib.(ind_params) = #|p.(pparams)| ->
  case_predicate_context ind mib component p =
  vass (mkBindAnn (nNamed component.(ind_name)) component.(ind_relevance))
    (subst_instance_sort p.(puinst) component.(ind_sort))
    (tInd ind p.(puinst)
      (map (lift0 #|component.(ind_indices)|) p.(pparams) ++
       context_arguments (P.get_indices p.(puinst) component) 0)) ::
  inst_case_context p.(pparams) p.(puinst)
    (expand_lets_ctx mib.(ind_params) component.(ind_indices)).
Proof.
  intros cache instance count.
  assert (cached : eq_context_upto_names p.(pcontext)
    (ind_predicate_context ind mib component)).
  { rw cache. reflexivity. }
  rw (case_predicate_context_eq cached).
  unfold PCUICCases.inst_case_predicate_context. rw cache inst_case_ind_predicate_context.
  pose proof (subst_instance_id_mdecl Σ p.(puinst) mib instance) as same_instance.
  change (subst_instance_instance p.(puinst) (abstract_instance mib.(ind_universes)) = p.(puinst))
    in same_instance.
  rw (case_predicate_head_args count same_instance).
  rw expand_lets_ctx_length.
  f_equal. f_equal. f_equal. f_equal.
  unfold P.get_indices. rw context_arguments_extended.
  rw PCUICLiftSubst.map_subst_instance_to_extended_list_k.
  unfold to_extended_list.
  rw -!context_arguments_extended context_arguments_expanded_context.
  reflexivity.
Qed.

(** Relate generated and declared predicate contexts in both directions. *)
Lemma generated_predicate_context_conversion_both {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn mib i component u
    uniform nonuniform extra prefix p :
  wf Σ -> declared_inductive Σ (mkInd kn i) mib component ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  wf_local Σ (extra ++ uniform) ->
  wf_local Σ (prefix ++ lift_context #|extra| 0 nonuniform ++ extra ++ uniform) ->
  p.(pcontext) = ind_predicate_context (mkInd kn i) mib component ->
  p.(puinst) = u ->
  p.(pparams) = context_arguments uniform (#|extra| + #|prefix| + #|nonuniform|) ++
    context_arguments nonuniform #|prefix| ->
  let Γ := prefix ++ lift_context #|extra| 0 nonuniform ++ extra ++ uniform in
  let fresh := lift_context #|prefix| 0
    (lift_context #|extra| #|nonuniform| (P.get_indices u component)) in
  let working := vass (mkBindAnn nAnon component.(ind_relevance))
    (subst_instance_sort u component.(ind_sort))
    (tInd (mkInd kn i) u
      (map (lift0 #|component.(ind_indices)|) p.(pparams) ++
       context_arguments fresh 0)) :: fresh in
  let canonical := case_predicate_context (mkInd kn i) mib component p in
  wf_local Σ (canonical ++ Γ) ×
    (wf_local Σ (working ++ Γ) × conv_ctx_rel (Σ := Σ) Γ canonical working).
Proof.
  intros wfΣ declared instance partition extra_local ambient cache universe parameters
    Γ fresh working canonical.
  assert (index_source : wf_local Σ
    (P.get_indices u component ++ nonuniform ++ uniform)).
  { pose proof (conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) (u := u)
      localenv_nil declared instance).1 as local.
    rw app_context_nil_l in local.
    unfold ind_telescope, app_context in local.
    change (wf_local Σ (map (subst_instance u) (component.(ind_indices) ++ mib.(ind_params)))) in local.
    rw map_app in local.
    change (wf_local Σ (subst_instance u component.(ind_indices) ++
      subst_instance u mib.(ind_params))) in local.
    now rw partition in local. }
  destruct (instantiated_declaration_split_conversion Σ mib u component.(ind_indices)
    uniform nonuniform extra prefix wfΣ partition index_source extra_local ambient)
    as [canonical_indices_local indices_related].
  set (canonical_indices := inst_case_context
    (context_arguments uniform (#|extra| + #|prefix| + #|nonuniform|) ++
      context_arguments nonuniform #|prefix|) u
    (expand_lets_ctx mib.(ind_params) component.(ind_indices))) in *.
  change (wf_local Σ (canonical_indices ++ Γ)) in canonical_indices_local.
  change (conv_ctx_rel (Σ := Σ) Γ canonical_indices fresh) in indices_related.
  set (node := tInd (mkInd kn i) u
    (map (lift0 #|component.(ind_indices)|) p.(pparams) ++
      context_arguments fresh 0)).
  assert (node_right : typing Σ (fresh ++ Γ) node
    (tSort (subst_instance_sort u component.(ind_sort)))).
  { pose proof (make_ind_typing_under_prefix Σ kn mib i component u uniform nonuniform
      extra prefix wfΣ declared instance partition extra_local ambient) as head.
    fold fresh Γ in head.
    unfold node. rw parameters map_app.
    rw !lift_context_arguments_above; try lia.
    unfold fresh. rw !context_arguments_lift.
    replace (#|component.(ind_indices)|) with (#|P.get_indices u component|)
      by (unfold P.get_indices; apply subst_instance_length).
    replace (#|P.get_indices u component| + (#|extra| + #|prefix| + #|nonuniform|))
      with (#|extra| + #|nonuniform| + #|P.get_indices u component| + #|prefix|) by lia.
    rw -app_assoc. exact head. }
  assert (node_left : typing Σ (canonical_indices ++ Γ) node
    (tSort (subst_instance_sort u component.(ind_sort)))).
  { eapply context_conversion_typing; [|exact canonical_indices_local|exact node_right].
    exact (conv_ctx_rel_to_conv_ctx Σ Γ _ _ ambient indices_related). }
  assert (canonical_shape : canonical =
    vass (mkBindAnn (nNamed component.(ind_name)) component.(ind_relevance))
      (subst_instance_sort u component.(ind_sort)) node :: canonical_indices).
  { unfold canonical, node, canonical_indices.
    assert (count : context_assumptions mib.(ind_params) = #|p.(pparams)|).
    { rw parameters length_app !context_arguments_length.
      pose proof (f_equal context_assumptions partition) as counts.
      rw context_assumptions_subst_instance context_assumptions_app in counts. lia. }
    assert (p_instance : consistent_instance_ext Σ mib.(ind_universes) p.(puinst)).
    { now rw universe. }
    rw (canonical_predicate_context_shape Σ _ _ _ _ cache p_instance count).
    rw universe parameters. f_equal. f_equal. f_equal. f_equal.
    unfold fresh. rw !context_arguments_lift. reflexivity. }
  rw canonical_shape. split.
  - constructor; [exact canonical_indices_local|].
    split; [exact tt|]. exists (subst_instance_sort u component.(ind_sort)).
    split; [exact node_left|]. constructor. split; [reflexivity|]. apply relevance_subst.
    exact (ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) declared).2).
  - split.
    + unfold working. fold node. constructor; [exact (typing_wf_local node_right)|].
      split; [exact tt|]. exists (subst_instance_sort u component.(ind_sort)).
      split; [exact node_right|]. constructor. split; [reflexivity|]. apply relevance_subst.
      exact (ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) declared).2).
    + unfold working. fold node. constructor; [exact indices_related|].
      eapply all_decls_alpha_vass; [reflexivity|reflexivity|].
      split; [split; [apply conv_Refl; exact node_left|exact node_left]|exact node_left].
Qed.

(** Recover typed inductive arguments from an inductive application derivation. *)
Lemma typed_inductive_arguments {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ ind u args value mib component :
  wf Σ -> declared_inductive Σ ind mib component ->
  typing Σ Γ value (tInd ind u args) ->
  consistent_instance_ext Σ mib.(ind_universes) u ×
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mib component u)).
Proof.
  intros wfΣ declared typed.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [r sorted].
  destruct (inversion_tInd sorted) as [mib' [component' [local [other [instance spine]]]]].
  assert (same : mib' = mib /\ component' = component).
  { pose proof declared as chosen.
    unshelve eapply declared_inductive_to_gen in chosen; tea.
    unshelve eapply declared_inductive_to_gen in other; tea.
    exact (declared_inductive_inj chosen other). }
  destruct same as [-> ->]. exact (instance, spine).
Qed.

(** Relate declaration names before and after context expansion. *)
Local Lemma forget_types_expanded_context parameters fields :
  forget_types (expand_lets_ctx parameters fields) = forget_types fields.
Proof.
  unfold expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
  now rw !forget_types_fold_context_k.
Qed.

(** A correctly sized declaration cache satisfies predicate well-formedness. *)
Lemma declaration_cache_wf_predicate mib component p ind :
  p.(pcontext) = ind_predicate_context ind mib component ->
  #|p.(pparams)| = mib.(ind_npars) -> wf_predicate mib component p.
Proof.
  intros cache count. unfold wf_predicate, wf_predicate_gen. split; [exact count|].
  rw cache. unfold ind_predicate_context. cbn -[expand_lets_ctx].
  pose proof (forget_types_expanded_context mib.(ind_params) component.(ind_indices)) as names.
  unfold forget_types in names. rw names. constructor; [reflexivity|].
  unfold forget_types. generalize component.(ind_indices) as indexContext. intro indexContext.
  induction indexContext; constructor; auto.
Qed.

(** Successful case generation exposes the case node and preserves constructor count. *)
Local Lemma generated_case_shape kn u mib s i component uniform nonuniform nctors shared Γ out :
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  ∑ p branches, out.(annotated_value) = tCase
    {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |}
    p (tRel 0) branches × #|branches| = #|component.(ind_ctors)|.
Proof.
  unfold P.make_case. intro generated.
  match type of generated with
  | context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [pred_return|]
  end; [|discriminate].
  match type of generated with
  | context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [brs|] eqn:branches_generated
  end; [|discriminate].
  match type of generated with
  | context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [result|]
  end; [|discriminate].
  injection generated as <-. eexists; exists brs.
  split; [reflexivity|].
  destruct (sequence_options_spec _ _ branches_generated) as [count _].
  now rw mapi_length in count.
Qed.

(** Expose the case node produced by successful generation. *)
Lemma generated_case_view kn u mib s i component uniform nonuniform nctors shared Γ out :
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  ∑ p branches, out.(annotated_value) = tCase
    {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |}
    p (tRel 0) branches.
Proof.
  intro generated.
  destruct (generated_case_shape _ _ _ _ _ _ _ _ _ _ _ _ generated)
    as [p [branches [shape count]]].
  exists p, branches. exact shape.
Qed.

(** A generated case has one branch per constructor. *)
Lemma generated_case_branches_length kn u mib s i component uniform nonuniform nctors shared Γ out p
  branches :
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  out.(annotated_value) = tCase
    {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |}
    p (tRel 0) branches ->
  #|branches| = #|component.(ind_ctors)|.
Proof.
  intros generated shape.
  destruct (generated_case_shape _ _ _ _ _ _ _ _ _ _ _ _ generated)
    as [actual_predicate [actual_branches [actual_shape count]]].
  rw shape in actual_shape. injection actual_shape as _ same.
  now rw same.
Qed.

(** The stored constructor cache satisfies branch well-formedness. *)
Lemma declaration_branch_wf ind mib ctor :
  wf_branch ctor {| bcontext := cstr_branch_context ind mib ctor; bbody := tRel 0 |}.
Proof.
  unfold wf_branch, wf_branch_gen. cbn [bcontext].
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
  rw !forget_types_fold_context_k.
  induction ctor.(cstr_args) as [|d ds ih]; cbn [forget_types]; constructor; auto.
Qed.

(** All generated branches carry well-formed declaration caches. *)
Lemma generated_case_wf_branches kn u mib s i component uniform nonuniform nctors shared Γ out p branches :
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  out.(annotated_value) = tCase
    {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |}
    p (tRel 0) branches ->
  wf_branches component branches.
Proof.
  intros generated shape.
  destruct (generated_case_cache_shape _ _ _ _ _ _ _ _ _ _ _ _ generated)
    as [p' [branches' [same [_ [_ [_ caches]]]]]].
  rw shape in same. injection same as <- <-.
  assert (metadata : All2 (fun ctor br =>
    br.(bcontext) = cstr_branch_context (mkInd kn i) mib ctor) component.(ind_ctors) branches).
  { apply All2_from_nth_error.
    - symmetry. eapply generated_case_branches_length; eassumption.
    - intros j ctor br bound ctor_at branch_at.
      destruct (caches j br branch_at) as [ctor' [selected cache]].
      rw ctor_at in selected. injection selected as <-. exact cache. }
  unfold wf_branches. apply (All2_Forall2 metadata).
  intros ctor br cache. unfold wf_branch. rw cache.
  exact (declaration_branch_wf (mkInd kn i) mib ctor).
Qed.

End CaseViews.

(** ** 6.6. Typed substitutions for constructor fields *)
Module Export FieldSubstitutions.

(** Only source fields already ending at a saturated inductive are covered.
    Substituting an unrecognized relative head may expose new binders. *)
Lemma apply_source_type_inst_at_ind σ ty signature s f values args out :
  recursive_signature ty = Some signature ->
  apply_source_type ty s f values args = Some out ->
  apply_source_type (inst (⇑^#|values| σ) ty) s (inst σ f)
    (map (inst σ) values) (map (inst σ) args) = Some (inst_annotated_term σ out).
Proof.
  induction ty using term_forall_list_ind in signature, s, f, values, args, out |- *;
    cbn [recursive_signature]; intros found generated; try discriminate.
  - destruct args as [|arg args]; [discriminate|].
    cbn [apply_source_type] in generated.
    specialize (IHty2 signature sB _ (arg :: values) args out found generated).
    cbn [inst apply_source_type map length].
    cbn [inst map length] in IHty2.
    rw inst_subst0 !up_Upn inst_subst -!Upn_Upn in IHty2.
    rw !up_Upn -!Upn_Upn. exact IHty2.
  - cbn [apply_source_type] in generated.
    specialize (IHty3 signature s f (subst values 0 ty1 :: values) args out found generated).
    cbn [inst apply_source_type map length].
    cbn [inst map length] in IHty3.
    rw inst_subst0 in IHty3.
    rw !up_Upn -!Upn_Upn. exact IHty3.
  - destruct args; [|discriminate].
    cbn [apply_source_type] in generated. injection generated as <-.
    unfold inst_annotated_term. cbn [inst apply_source_type map subst annotated_value annotated_type
      annotated_sort].
    do 3 f_equal. rw !map_map. apply map_ext. intro t. symmetry. apply inst_subst0.
  - cbn [inst apply_source_type] in *. eapply IHty; eassumption.
Qed.

(** Substitution in a singleton context acts on its sole declaration. *)
Lemma inst_context_singleton σ d :
  inst_context σ [d] = [map_decl (inst σ) d].
Proof.
  change ([map_decl (inst (⇑^0 σ)) d] = [map_decl (inst σ) d]).
  f_equal. apply map_decl_ext. intro t. apply inst_ext. exact (Upn_0 σ).
Qed.

(** Combine one lifted substitution with a block of additional binders. *)
Local Lemma iterate_up_one m σ :
  (⇑^m (up 1 σ)) ≐1 (⇑^(m + 1) σ).
Proof. intro i. rw up_Upn -Upn_Upn. reflexivity. Qed.

(** Substitution preserves a decomposed inductive head and instantiates its telescope. *)
Lemma decompose_prod_decls_inst_at_ind ty sd σ locals ind u args r :
  decompose_prod_decls ty sd = (locals, tInd ind u args, r) ->
  decompose_prod_decls (inst σ ty) sd =
    (inst_context σ locals,
     tInd ind u (map (inst (⇑^#|locals| σ)) args), r).
Proof.
  induction ty using term_forall_list_ind in sd, σ, locals, ind, u, args, r |- *;
    cbn [decompose_prod_decls]; intro decomposed; try discriminate.
  - destruct (decompose_prod_decls ty2 sB) as [[ctx head] r'] eqn:body.
    injection decomposed as locals_eq head_eq r_eq. subst locals head r.
    specialize (IHty2 sB (up 1 σ) ctx ind u args r' body).
    cbn [inst decompose_prod_decls]. rw IHty2.
    rw (inst_app_context σ [vass n sA ty1] ctx).
    rw (inst_context_singleton σ (vass n sA ty1)).
    rw length_app. cbn [length].
    change ((inst_context (up 1 σ) ctx ++ [vass n sA (inst σ ty1)],
      tInd ind u (map (inst (⇑^#|ctx| (up 1 σ))) args), r') =
      (inst_context (up 1 σ) ctx ++ [vass n sA (inst σ ty1)],
      tInd ind u (map (inst (⇑^(#|ctx| + 1) σ)) args), r')).
    do 3 f_equal. apply map_ext. intro t. apply inst_ext.
    exact (iterate_up_one #|ctx| σ).
  - destruct (decompose_prod_decls ty3 sd) as [[ctx head] r'] eqn:body.
    injection decomposed as locals_eq head_eq r_eq. subst locals head r.
    specialize (IHty3 sd (up 1 σ) ctx ind u args r' body).
    cbn [inst decompose_prod_decls]. rw IHty3.
    rw (inst_app_context σ [vdef n sB ty1 ty2] ctx).
    rw (inst_context_singleton σ (vdef n sB ty1 ty2)).
    rw length_app. cbn [length].
    change ((inst_context (up 1 σ) ctx ++ [vdef n sB (inst σ ty1) (inst σ ty2)],
      tInd ind u (map (inst (⇑^#|ctx| (up 1 σ))) args), r') =
      (inst_context (up 1 σ) ctx ++ [vdef n sB (inst σ ty1) (inst σ ty2)],
      tInd ind u (map (inst (⇑^(#|ctx| + 1) σ)) args), r')).
    do 3 f_equal. apply map_ext. intro t. apply inst_ext.
    exact (iterate_up_one #|ctx| σ).
  - inversion decomposed; subst. cbn [inst decompose_prod_decls length].
    do 3 f_equal. apply map_ext. intro t. symmetry. apply inst_ext. exact (Upn_0 σ).
  - cbn [inst decompose_prod_decls]. eapply IHty; exact decomposed.
Qed.

(** A typed argument walk together with its complete substitution, including lets. *)
Definition typed_telescope_substitution {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ n Δ args sub :=
  (ctx_inst (typing Σ) Γ args (List.rev (lift_context n 0 Δ))) ×
  (context_subst (lift_context n 0 Δ) args sub).

(** Extend a typed telescope substitution with an assumption. *)
Local Lemma typed_telescope_substitution_ass {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ n Δ args sub na sd A value :
  typed_telescope_substitution Σ Γ n Δ args sub ->
  typing Σ Γ value (inst (subst_consn sub (shiftk n)) A) ->
  typed_telescope_substitution Σ Γ n (vass na sd A :: Δ) (args ++ [value]) (value :: sub).
Proof.
  intros [spine substituted] typed.
  pose proof (context_subst_length substituted) as size. rw lift_context_length in size.
  pose proof (context_subst_fun (ctx_inst_context_subst spine) substituted) as agrees.
  unfold typed_telescope_substitution. rw lift_context_snoc. cbn [map_decl]. rw Nat.add_0_r.
  split.
  - apply (ctx_inst_append_assumption Σ Γ args (lift_context n 0 Δ) spine na sd (lift n #|Δ| A) value).
    rw agrees size subst_after_context_insertion. exact typed.
  - constructor. exact substituted.
Qed.

(** Extend a typed telescope substitution with a local definition. *)
Local Lemma typed_telescope_substitution_def {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ n Δ args sub na sd A value :
  typed_telescope_substitution Σ Γ n Δ args sub ->
  typed_telescope_substitution Σ Γ n (vdef na sd value A :: Δ) args
    (inst (subst_consn sub (shiftk n)) value :: sub).
Proof.
  intros [spine substituted].
  pose proof (context_subst_length substituted) as size. rw lift_context_length in size.
  pose proof (context_subst_fun (ctx_inst_context_subst spine) substituted) as agrees.
  unfold typed_telescope_substitution. rw lift_context_snoc. cbn [map_decl]. rw Nat.add_0_r.
  split.
  - cbn [List.rev]. rw -(app_nil_r args).
    apply (PCUICCaseInstantiation.ctx_inst_app spine
      [vdef na sd (lift n #|Δ| value) (lift n #|Δ| A)] []).
    cbn [subst_telescope mapi mapi_rec map_decl]. constructor. constructor.
  - replace (inst (subst_consn sub (shiftk n)) value) with
      (subst0 sub (lift n #|Δ| value)) by (rw size; apply subst_after_context_insertion).
    constructor. exact substituted.
Qed.

(** Extend the source projection across a new assumption field. *)
Local Lemma field_projection_add_assumption positions depth σ value :
  (ren (field_renaming (0 :: map S positions) (S depth)) ∘s (value ⋅ σ)) ≐1
    (value ⋅ (ren (field_renaming positions depth) ∘s σ)).
Proof.
  intro i. unfold subst_compose, ren. rw field_renaming_add_field.
  destruct i; reflexivity.
Qed.

(** Extend the source projection across a new induction hypothesis. *)
Local Lemma field_projection_add_hypothesis positions depth σ value :
  (ren (field_renaming (map S positions) (S depth)) ∘s (value ⋅ σ)) ≐1
    (ren (field_renaming positions depth) ∘s σ).
Proof.
  intro i. unfold subst_compose, ren. rw field_renaming_add_hypothesis. reflexivity.
Qed.

(** Interpretation of the already visited original fields, copied parameters,
    and the ambient method context in the fixed branch context. *)
Definition branch_source_projection (fields : context) nindices nparams insertion processed : substitutionT :=
  fun j =>
    if j <? processed then
      inst (unfold_local_definitions fields) (tRel (#|fields| - processed + j))
    else if j - processed <? nparams then
      tRel (#|fields| + S nindices + (j - processed))
    else tRel (insertion + (j - processed - nparams)).

(** Instantiate a source field using the branch projection. *)
Lemma branch_source_field_instantiation fields nindices nparams insertion processed
    extra source_extra positions depth σ t :
  processed <= #|fields| ->
  insertion + source_extra = #|fields| + nparams + S nindices + extra ->
  (ren (field_renaming positions depth) ∘s σ) ≐1
    branch_source_projection fields nindices nparams insertion processed ->
  inst σ (P.relocate_fields positions depth (lift source_extra (nparams + processed) t)) =
  inst (unfold_local_definitions fields)
    (lift (#|fields| - processed) 0
      (lift (S nindices) processed (lift extra (nparams + processed) t))).
Proof.
  intros count insertion_eq projection.
  rw relocate_fields_rename !lift_rename !rename_inst !inst_assoc.
  apply inst_ext. intro j.
  change ((ren (field_renaming positions depth) ∘s σ)
    (lift_renaming source_extra (nparams + processed) j) =
    unfold_local_definitions fields
      (lift_renaming (#|fields| - processed) 0
        (lift_renaming (S nindices) processed (lift_renaming extra (nparams + processed) j)))).
  rw projection. unfold branch_source_projection, lift_renaming.
  repeat nat_compare_specs; try lia.
  all: try solve [f_equal; lia].
  all: try reflexivity.
  all: rw unfold_local_definitions_external; [lia|f_equal; lia].
Qed.

(** Retype a term at its type with local definitions unfolded. *)
Lemma typing_at_unfolded_local_type {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ f T :
  wf Σ -> typing Σ (Δ ++ Γ) f T ->
  typing Σ (Δ ++ Γ) f (inst (unfold_local_definitions Δ) T).
Proof.
  intros wfΣ typed.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  pose proof (unfold_local_definitions_conversion (wfΣ := wfΣ) (Γ := Γ) (Δ := Δ)
    (typing_wf_local typed)) as substitution.
  pose proof (typing_subst_congr (wfΣ := wfΣ) sorted _ _ _ _ _ substitution) as converted.
  rw subst_ids in converted.
  eapply type_Conv; [exact typed| |].
  - exact (conv_typing wfΣ _ _ _ _ converted).1.
  - now apply conv_Sym.
Qed.

(** Expose the projection for a context extended by one field. *)
Local Lemma branch_source_projection_cons fields nindices nparams insertion processed :
  processed < #|fields| ->
  branch_source_projection fields nindices nparams insertion (S processed) ≐1
    ((inst (unfold_local_definitions fields) (tRel (#|fields| - S processed))) ⋅
      branch_source_projection fields nindices nparams insertion processed).
Proof.
  intros count [|j].
  - unfold branch_source_projection. cbn [Nat.ltb subst_cons].
    now rw Nat.add_0_r.
  - unfold branch_source_projection. cbn [subst_cons].
    repeat nat_compare_specs; try lia.
    all: try reflexivity.
    all: f_equal; f_equal; lia.
Qed.
(** Identify the substitution into the method context with the projection back to source fields. *)
Definition method_source_projection branch_fields nindices nparams insertion positions depth sub processed :=
  (ren (field_renaming positions depth) ∘s (sub ⋅n shiftk insertion)) ≐1
    branch_source_projection branch_fields nindices nparams insertion processed.

(** List instantiated constructor fields in order, inserting each recursive field's hypothesis
    immediately after it. *)
Fixpoint instantiated_field_arguments kn (field_value hyp_value : nat -> term) start (fields : context) :
  list term :=
  match fields with
  | [] => []
  | d :: fields =>
    let rest := instantiated_field_arguments kn field_value hyp_value (S start) fields in
    match d.(decl_body) with
    | Some _ => rest
    | None => field_value start ::
        (if recursive_field kn d =? 1 then hyp_value start :: rest else rest)
    end
  end.

(** Interleaving fields and hypotheses extends the incoming method context. *)
Local Lemma make_args_and_rec_calls_extension kn mib s nuniform offset base fields ctx positions result
  result_positions :
  P.make_args_and_rec_calls kn mib s nuniform offset base fields ctx positions = Some (result,
    result_positions) ->
  ∑ added, result = added ++ ctx.
Proof.
  induction fields as [|d fields ih] in ctx, positions |- *; intro generated.
  - cbn in generated. injection generated as <- <-. exists []. reflexivity.
  - rw make_args_and_rec_calls_cons in generated; cbn zeta in generated.
    set (target := map_decl (P.relocate_fields positions #|ctx|) d) in *.
    destruct target.(decl_body) as [value|].
    + destruct (ih _ _ generated) as [added partition].
      exists (added ++ [target]). now rw -app_assoc.
    + destruct (P.make_rec_call_hyp kn mib s nuniform (target :: ctx ++ base)
        (offset + S #|ctx|) 0 (lift0 1 target.(decl_type)) target.(decl_sort)) as [[hyp|]|];
        [| |discriminate].
      * destruct (ih _ _ generated) as [added partition].
        exists (added ++ [vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1; target]).
        now rw -app_assoc.
      * destruct (ih _ _ generated) as [added partition].
        exists (added ++ [target]). now rw -app_assoc.
Qed.

(** Extend the method projection with one source field. *)
Local Lemma method_source_projection_add_field branch_fields nindices nparams insertion positions depth
  sub processed value :
  method_source_projection branch_fields nindices nparams insertion positions depth sub processed ->
  processed < #|branch_fields| ->
  value = inst (unfold_local_definitions branch_fields) (tRel (#|branch_fields| - S processed)) ->
  method_source_projection branch_fields nindices nparams insertion
    (0 :: map S positions) (S depth) (value :: sub) (S processed).
Proof.
  intros projected bound value_eq j. unfold method_source_projection in projected.
  setoid_rewrite subst_consn_subst_cons.
  change ((ren (field_renaming (0 :: map S positions) (S depth)) ∘s
    (value ⋅ (sub ⋅n shiftk insertion))) j =
    branch_source_projection branch_fields nindices nparams insertion (S processed) j).
  rw field_projection_add_assumption (branch_source_projection_cons _ _ _ _ _ bound).
  destruct j; cbn [subst_cons]; [exact value_eq|apply projected].
Qed.

(** Update the method projection when inserting an induction hypothesis. *)
Local Lemma method_source_projection_add_hypothesis branch_fields nindices nparams insertion positions
  depth sub processed value :
  method_source_projection branch_fields nindices nparams insertion positions depth sub processed ->
  method_source_projection branch_fields nindices nparams insertion
    (map S positions) (S depth) (value :: sub) processed.
Proof.
  intros projected j. unfold method_source_projection in projected.
  setoid_rewrite subst_consn_subst_cons.
  change ((ren (field_renaming (map S positions) (S depth)) ∘s
    (value ⋅ (sub ⋅n shiftk insertion))) j =
    branch_source_projection branch_fields nindices nparams insertion processed j).
  rw field_projection_add_hypothesis. apply projected.
Qed.

(** Preserve well-formedness while interleaving fields and hypotheses. *)
Local Lemma make_args_and_rec_calls_source_wf {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib s nuniform offset base fields ctx positions result result_positions :
  P.make_args_and_rec_calls kn mib s nuniform offset base fields ctx positions = Some (result,
    result_positions) ->
  wf_local Σ (result ++ base) -> wf_local Σ (ctx ++ base).
Proof.
  intros generated local. destruct (make_args_and_rec_calls_extension _ _ _ _ _ _ _ _ _ _ _ generated)
    as [added partition]. rw partition -app_assoc in local.
  exact (All_local_env_app_inv local).1.
Qed.

(** The generated field projection is a typed telescope substitution. *)
Lemma make_args_and_rec_calls_typed_substitution {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn mib s nuniform offset
    parameters source_outer targetΓ insertion original branch_fields nindices
    (field_value hyp_value : nat -> term) :
  #|original| = #|branch_fields| ->
  (forall q, q < #|branch_fields| -> field_value q =
    inst (unfold_local_definitions branch_fields) (tRel (#|branch_fields| - S q))) ->
  (forall prefix d rest ctx positions args sub,
    original = prefix ++ d :: rest ->
    #|positions| = #|prefix| -> Forall (fun p => p < #|ctx|) positions ->
    typed_telescope_substitution Σ targetΓ insertion (ctx ++ parameters) args sub ->
    method_source_projection branch_fields nindices #|parameters| insertion positions #|ctx| sub #|prefix| ->
    wf_local Σ (ctx ++ parameters ++ source_outer) ->
    d.(decl_body) = None ->
    typing Σ targetΓ (field_value #|prefix|)
      (inst (sub ⋅n shiftk insertion) (P.relocate_fields positions #|ctx| d.(decl_type)))) ->
  (forall prefix d rest ctx positions args sub b,
    original = prefix ++ d :: rest ->
    #|positions| = #|prefix| -> Forall (fun p => p < #|ctx|) positions ->
    typed_telescope_substitution Σ targetΓ insertion (ctx ++ parameters) args sub ->
    method_source_projection branch_fields nindices #|parameters| insertion positions #|ctx| sub #|prefix| ->
    d.(decl_body) = Some b ->
    inst (sub ⋅n shiftk insertion) (P.relocate_fields positions #|ctx| b) = field_value #|prefix|) ->
  (forall prefix d rest ctx positions args sub hyp,
    let target := map_decl (P.relocate_fields positions #|ctx|) d in
    original = prefix ++ d :: rest -> d.(decl_body) = None ->
    #|positions| = #|prefix| -> Forall (fun p => p < #|ctx|) positions ->
    typed_telescope_substitution Σ targetΓ insertion ((target :: ctx) ++ parameters) args sub ->
    method_source_projection branch_fields nindices #|parameters| insertion
      (0 :: map S positions) (S #|ctx|) sub (S #|prefix|) ->
    P.make_rec_call_hyp kn mib s nuniform (target :: ctx ++ parameters ++ source_outer)
      (offset + S #|ctx|) 0 (lift0 1 target.(decl_type)) target.(decl_sort) = Some (Some hyp) ->
    wf_local Σ (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 :: target :: ctx ++ parameters
      ++ source_outer) ->
    typing Σ targetΓ (hyp_value #|prefix|) (inst (sub ⋅n shiftk insertion) hyp.1)) ->
  (forall d ctx positions result,
    d.(decl_body) = None ->
    let target := map_decl (P.relocate_fields positions #|ctx|) d in
    P.make_rec_call_hyp kn mib s nuniform (target :: ctx ++ parameters ++ source_outer)
      (offset + S #|ctx|) 0 (lift0 1 target.(decl_type)) target.(decl_sort) = Some result ->
    match result with Some _ => recursive_field kn d = 1 | None => recursive_field kn d = 0 end) ->
  forall remaining prefix ctx positions args sub result result_positions,
  original = prefix ++ remaining ->
  #|positions| = #|prefix| -> Forall (fun p => p < #|ctx|) positions ->
  typed_telescope_substitution Σ targetΓ insertion (ctx ++ parameters) args sub ->
  method_source_projection branch_fields nindices #|parameters| insertion positions #|ctx| sub #|prefix| ->
  P.make_args_and_rec_calls kn mib s nuniform offset (parameters ++ source_outer)
    remaining ctx positions = Some (result, result_positions) ->
  wf_local Σ (result ++ parameters ++ source_outer) ->
  ∑ sub',
    typed_telescope_substitution Σ targetΓ insertion (result ++ parameters)
      (args ++ instantiated_field_arguments kn field_value hyp_value #|prefix| remaining) sub' ×
    method_source_projection branch_fields nindices #|parameters| insertion result_positions #|result|
      sub' #|original|.
Proof.
  intros total field_spec field_typed field_definition hypothesis_typed presence remaining.
  induction remaining as [|d remaining ih];
    intros prefix ctx positions args sub result result_positions partition count bounded current
      projected generated final_wf.
  - cbn in generated. injection generated as <- <-.
    exists sub. split.
    + cbn [instantiated_field_arguments]. now rw app_nil_r.
    + rw app_nil_r in partition. now subst original.
  - assert (processed_bound : #|prefix| < #|branch_fields|).
    { rw -total partition length_app. cbn. lia. }
    pose proof (make_args_and_rec_calls_source_wf Σ kn mib s nuniform offset
      (parameters ++ source_outer) (d :: remaining) ctx positions result result_positions generated final_wf)
      as source_current.
    assert (next_partition : original = (prefix ++ [d]) ++ remaining).
    { rw -app_assoc. exact partition. }
    assert (next_count : #|0 :: map S positions| = #|prefix ++ [d]|).
    { cbn [length]. rw length_map length_app. cbn [length]. lia. }
    assert (next_bounded : Forall (fun p => p < S #|ctx|) (0 :: map S positions)).
    { constructor; [lia|]. now apply field_positions_shift. }
    assert (prefix_length : #|prefix ++ [d]| = S #|prefix|).
    { rw length_app. cbn [length]. lia. }
    destruct d as [na [value|] A sd].
    + rw make_args_and_rec_calls_cons in generated; cbn [map_decl decl_body option_map] in generated.
      set (target := vdef na sd (P.relocate_fields positions #|ctx| value)
        (P.relocate_fields positions #|ctx| A)) in *.
      pose proof (typed_telescope_substitution_def Σ targetΓ insertion (ctx ++ parameters) args sub
        na sd (P.relocate_fields positions #|ctx| A) (P.relocate_fields positions #|ctx| value) current)
        as next_substitution.
      pose proof (field_definition prefix (vdef na sd value A) remaining ctx positions args sub value
        partition count bounded current projected eq_refl) as value_eq.
      rw value_eq in next_substitution.
      assert (next_projected : method_source_projection branch_fields nindices #|parameters| insertion
        (0 :: map S positions) (S #|ctx|) (field_value #|prefix| :: sub) (S #|prefix|)).
      { apply method_source_projection_add_field; [exact projected|exact processed_bound|].
        now apply field_spec. }
      destruct (ih (prefix ++ [vdef na sd value A]) (target :: ctx) (0 :: map S positions)
        args (field_value #|prefix| :: sub) result result_positions next_partition next_count next_bounded
        next_substitution ltac:(now rw prefix_length) generated final_wf) as [sub' [instantiated projected']].
      exists sub'. split; [|exact projected'].
      cbn [instantiated_field_arguments]. now rw prefix_length in instantiated.
    + rw make_args_and_rec_calls_cons in generated; cbn [map_decl decl_body option_map] in generated.
      set (target := vass na sd (P.relocate_fields positions #|ctx| A)) in *.
      pose proof (field_typed prefix (vass na sd A) remaining ctx positions args sub
        partition count bounded current projected source_current eq_refl) as value_typed.
      pose proof (typed_telescope_substitution_ass Σ targetΓ insertion (ctx ++ parameters) args sub
        na sd (P.relocate_fields positions #|ctx| A) (field_value #|prefix|) current value_typed)
        as field_substitution.
      assert (field_projected : method_source_projection branch_fields nindices #|parameters| insertion
        (0 :: map S positions) (S #|ctx|) (field_value #|prefix| :: sub) (S #|prefix|)).
      { apply method_source_projection_add_field; [exact projected|exact processed_bound|].
        now apply field_spec. }
      change (match P.make_rec_call_hyp kn mib s nuniform (target :: ctx ++ parameters ++ source_outer)
          (offset + S #|ctx|) 0 (lift0 1 target.(decl_type)) target.(decl_sort) with
        | Some (Some hyp) => P.make_args_and_rec_calls kn mib s nuniform offset (parameters ++ source_outer)
            remaining (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 :: target :: ctx)
            (map S (0 :: map S positions))
        | Some None => P.make_args_and_rec_calls kn mib s nuniform offset (parameters ++ source_outer)
            remaining (target :: ctx) (0 :: map S positions)
        | None => None end = Some (result, result_positions)) in generated.
      destruct (P.make_rec_call_hyp kn mib s nuniform (target :: ctx ++ parameters ++ source_outer)
        (offset + S #|ctx|) 0 (lift0 1 target.(decl_type)) target.(decl_sort)) as [[hyp|]|] eqn:made;
        [| |discriminate].
      * pose proof (presence (vass na sd A) ctx positions (Some hyp) eq_refl made) as flag.
        pose proof (make_args_and_rec_calls_source_wf Σ kn mib s nuniform offset
          (parameters ++ source_outer) remaining
          (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 :: target :: ctx)
          (map S (0 :: map S positions)) result result_positions generated final_wf) as source_hypothesis.
        pose proof (hypothesis_typed prefix (vass na sd A) remaining ctx positions
          (args ++ [field_value #|prefix|]) (field_value #|prefix| :: sub) hyp
          partition eq_refl count bounded field_substitution field_projected made source_hypothesis)
          as proof_typed.
        pose proof (typed_telescope_substitution_ass Σ targetΓ insertion
          ((target :: ctx) ++ parameters) (args ++ [field_value #|prefix|])
          (field_value #|prefix| :: sub) (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1
          (hyp_value #|prefix|) field_substitution proof_typed) as hypothesis_substitution.
        pose proof (method_source_projection_add_hypothesis _ _ _ _ _ _ _ _
          (hyp_value #|prefix|) field_projected) as hypothesis_projected.
        destruct (ih (prefix ++ [vass na sd A])
          (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 :: target :: ctx)
          (map S (0 :: map S positions)) ((args ++ [field_value #|prefix|]) ++ [hyp_value #|prefix|])
          (hyp_value #|prefix| :: field_value #|prefix| :: sub) result result_positions next_partition
          ltac:(now rw length_map) (field_positions_shift _ _ next_bounded)
          hypothesis_substitution ltac:(now rw prefix_length) generated final_wf)
          as [sub' [instantiated projected']].
        exists sub'. split; [|exact projected'].
        cbn [instantiated_field_arguments]. rw flag. cbn [Nat.eqb].
        rw prefix_length -!app_assoc in instantiated. exact instantiated.
      * pose proof (presence (vass na sd A) ctx positions None eq_refl made) as flag.
        destruct (ih (prefix ++ [vass na sd A]) (target :: ctx) (0 :: map S positions)
          (args ++ [field_value #|prefix|]) (field_value #|prefix| :: sub) result result_positions
          next_partition next_count next_bounded field_substitution ltac:(now rw prefix_length)
          generated final_wf) as [sub' [instantiated projected']].
        exists sub'. split; [|exact projected'].
        cbn [instantiated_field_arguments]. rw flag. cbn [Nat.eqb].
        rw prefix_length -!app_assoc in instantiated. exact instantiated.
Qed.


(** Canonical arguments of an assumption context list all bound variables. *)
Local Lemma assumption_context_arguments_ids Δ :
  assumption_context Δ -> List.rev (context_arguments Δ 0) = idsn #|Δ|.
Proof.
  induction Δ as [|[na [value|] A sd] Δ ih]; intro assumptions; [reflexivity| |].
  - pose proof (assumption_context_hd _ _ assumptions). discriminate.
  - rw context_arguments_cons. cbn [vass decl_body].
    rw List.rev_app_distr.
    change (tRel 0 :: List.rev (map (lift0 1) (context_arguments Δ 0)) = idsn (S #|Δ|)).
    rw -map_rev (ih (assumption_context_tl _ _ assumptions)). apply observer_idsn_cons.
Qed.

(** List all assumption variables at an arbitrary offset. *)
Lemma assumption_context_arguments_offset_ids Δ offset :
  assumption_context Δ -> List.rev (context_arguments Δ offset) = map (lift0 offset) (idsn #|Δ|).
Proof.
  intro assumptions.
  pose proof (lift_context_arguments_above Δ 0 offset 0 ltac:(lia)) as lifted.
  rw Nat.add_0_r in lifted. rw -lifted -map_rev assumption_context_arguments_ids; auto.
Qed.

(** Initialize the source projection before traversing constructor fields. *)
Lemma method_source_projection_initial fields nindices insertion parameters :
  assumption_context parameters ->
  method_source_projection fields nindices #|parameters| insertion [] 0
    (List.rev (context_arguments parameters (#|fields| + S nindices))) 0.
Proof.
  intros assumptions j. unfold method_source_projection, branch_source_projection.
  rw assumption_context_arguments_offset_ids; [exact assumptions|].
  assert (zero : (j <? 0) = false) by (apply Nat.ltb_ge; lia).
  rw zero !Nat.sub_0_r. unfold field_renaming. rw subst_consn_nil.
  change ((map (lift0 (#|fields| + S nindices)) (idsn #|parameters|) ⋅n shiftk insertion) j =
    (if j <? #|parameters| then tRel (#|fields| + S nindices + j)
     else tRel (insertion + (j - #|parameters|)))).
  destruct (Nat.ltb_spec j #|parameters|) as [bound|bound].
  - unfold subst_consn. rw nth_error_map (idsn_lt bound). reflexivity.
  - rw subst_consn_ge; [now rw length_map idsn_length|now rw length_map idsn_length].
Qed.

(** Preserve the exact pairing between fields and generated recursive calls. *)
Fixpoint field_call_arguments (fields : list (nat * context_decl)) (calls : list (option term)) : list term :=
  match fields, calls with
  | (i, d) :: fields, call :: calls =>
    let rest := field_call_arguments fields calls in
    match d.(decl_body) with
    | Some _ => rest
    | None => tRel i :: match call with Some proof => proof :: rest | None => rest end
    end
  | _, _ => []
  end.

(** Record the call generated for an assumption field, with no call for a let-in. *)
Definition field_call_equation kn mib nuniform Γ shared_args offset (entry : nat * context_decl) (call :
  option term) :=
  match entry.2.(decl_body) with
  | Some _ => call = None
  | None => P.make_rec_call_proof kn mib nuniform Γ shared_args offset entry.1
      (lift0 (S entry.1) entry.2.(decl_type)) entry.2.(decl_sort) = Some call
  end.

(** Recover the generated recursive call associated with each constructor field. *)
Lemma compute_args_fix_trace kn mib nuniform Γ shared_args offset fields values :
  P.compute_args_fix kn mib nuniform Γ shared_args offset fields = Some values ->
  ∑ calls, All2 (field_call_equation kn mib nuniform Γ shared_args offset) fields calls ×
    (values = field_call_arguments fields calls).
Proof.
  induction fields as [|[i d] fields ih] in values |- *; cbn [P.compute_args_fix].
  - intros [= <-]. exists []. split; [constructor|reflexivity].
  - destruct (P.compute_args_fix kn mib nuniform Γ shared_args offset fields) as [rest|] eqn:tail;
      [|discriminate].
    destruct (ih rest eq_refl) as [calls [equations result]].
    destruct d.(decl_body) as [value|] eqn:body.
    + intros [= <-]. exists (None :: calls). split.
      * constructor; [unfold field_call_equation; cbn; now rw body|exact equations].
      * cbn [field_call_arguments]. now rw body result.
    + destruct (P.make_rec_call_proof kn mib nuniform Γ shared_args offset i
        (lift0 (S i) d.(decl_type)) d.(decl_sort)) as [call|] eqn:made; [|discriminate].
      intros [= <-]. exists (call :: calls). split.
      * constructor; [unfold field_call_equation; cbn; now rw body|exact equations].
      * cbn [field_call_arguments]. rw body result. reflexivity.
Qed.

(** Recognizing a recursive field determines whether an induction hypothesis is emitted. *)
Local Lemma make_rec_call_hyp_count kn mib s nuniform Γ offset position ty sd hyp :
  P.make_rec_call_hyp kn mib s nuniform Γ offset position ty sd = Some hyp ->
  (match hyp with Some _ => 1 | None => 0 end) =
    recursive_field kn (vass (mkBindAnn nAnon Relevant) sd ty).
Proof.
  pose proof (recursive_signature_decompose ty sd) as signature.
  pose proof (decompose_prod_decls_head ty sd) as head_free.
  unfold P.make_rec_call_hyp.
  destruct (decompose_prod_decls ty sd) as [[locals head] r].
  destruct head; cbn [isProd] in head_free;
    try (exfalso; destruct head_free as [a b]; congruence).
  all: try (intros [= <-]; unfold recursive_field; cbn; rw -signature; reflexivity).
  destruct (eqb kn ind.(inductive_mind)) eqn:own.
  - destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [|discriminate].
    destruct (apply_source_rel _ _ _) as [value|]; [|discriminate].
    destruct (P.make_pred _ _ _ _ _) as [result|]; [|discriminate].
    intros [= <-]. unfold recursive_field. cbn. rw -signature. cbn [recursive_signature]. now rw own.
  - intros [= <-]. unfold recursive_field. cbn. rw -signature. cbn [recursive_signature]. now rw own.
Qed.

(** Recognizing a recursive field determines whether a recursive call is emitted. *)
Lemma make_rec_call_proof_count kn mib nuniform Γ shared_args offset position ty sd call :
  P.make_rec_call_proof kn mib nuniform Γ shared_args offset position ty sd = Some call ->
  (match call with Some _ => 1 | None => 0 end) =
    recursive_field kn (vass (mkBindAnn nAnon Relevant) sd ty).
Proof.
  pose proof (recursive_signature_decompose ty sd) as signature.
  pose proof (decompose_prod_decls_head ty sd) as head_free.
  unfold P.make_rec_call_proof.
  destruct (decompose_prod_decls ty sd) as [[locals head] r].
  destruct head; cbn [isProd] in head_free;
    try (exfalso; destruct head_free as [a b]; congruence).
  all: try (intros [= <-]; unfold recursive_field; cbn; rw -signature; reflexivity).
  destruct (eqb kn ind.(inductive_mind)) eqn:own.
  - destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [|discriminate].
    destruct (apply_source_rel _ _ _) as [value|]; [|discriminate].
    destruct (apply_rel _ _ _) as [result|]; [|discriminate].
    intros [= <-]. unfold recursive_field. cbn. rw -signature. cbn [recursive_signature]. now rw own.
  - intros [= <-]. unfold recursive_field. cbn. rw -signature. cbn [recursive_signature]. now rw own.
Qed.

(** Hypothesis generation and recursive-call generation agree on recursive fields. *)
Local Lemma rec_hyp_proof_presence kn mib s n n' Γ Γ' shared_args offset offset' position position' ty
  ty' sd sd' hyp call :
  recursive_signature ty = recursive_signature ty' ->
  P.make_rec_call_hyp kn mib s n Γ offset position ty sd = Some hyp ->
  P.make_rec_call_proof kn mib n' Γ' shared_args offset' position' ty' sd' = Some call ->
  (match hyp with Some _ => 1 | None => 0 end) = (match call with Some _ => 1 | None => 0 end).
Proof.
  intros signature made_hyp made_call.
  rw (make_rec_call_hyp_count _ _ _ _ _ _ _ _ _ _ made_hyp)
    (make_rec_call_proof_count _ _ _ _ _ _ _ _ _ _ made_call).
  unfold recursive_field. cbn. now rw signature.
Qed.

(** Locate corresponding source and generated fields through their lifts. *)
Lemma paired_constructor_field_lookup raw nparams source_extra extra nindices prefix d rest :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  List.rev (PCUICEnvironment.lift_context source_extra nparams raw) = prefix ++ d :: rest ->
  (#|prefix| < #|raw|) ×
  ∑ source target,
    (nth_error raw (#|raw| - S #|prefix|) = Some source) ×
    (d = map_decl (lift source_extra (nparams + #|prefix|)) source) ×
    (nth_error fields (#|raw| - S #|prefix|) = Some target) ×
    (target = map_decl (lift (S nindices) #|prefix|)
      (map_decl (lift extra (nparams + #|prefix|)) source)).
Proof.
  intros fields partition.
  assert (bound : #|prefix| < #|raw|).
  { pose proof (f_equal (@length context_decl) partition) as count.
    rw List.length_rev (lift_context_length _ _ _) length_app in count.
    cbn [length] in count. lia. }
  split; [exact bound|].
  assert (source_at : nth_error (PCUICEnvironment.lift_context source_extra nparams raw)
      (#|raw| - S #|prefix|) = Some d).
  { assert (found : nth_error (List.rev (PCUICEnvironment.lift_context source_extra nparams raw))
    #|prefix| = Some d).
    { rw partition nth_error_app_ge; [lia|]. now rw Nat.sub_diag. }
    rw (nth_error_rev (List.rev (PCUICEnvironment.lift_context source_extra nparams raw)) #|prefix|
      ltac:(rw List.length_rev (lift_context_length _ _ _); exact bound))
      List.rev_involutive List.length_rev (lift_context_length _ _ _) in found.
    exact found. }
  rw !lift_context_indexed in source_at. rw nth_error_mapi in source_at.
  destruct (nth_error raw (#|raw| - S #|prefix|)) as [source|] eqn:raw_at;
    [|discriminate]. cbn [option_map] in source_at.
  replace (nparams + #|raw| - S (#|raw| - S #|prefix|)) with
    (nparams + #|prefix|) in source_at by lia.
  injection source_at as <-.
  exists source, (map_decl (lift (S nindices) #|prefix|)
    (map_decl (lift extra (nparams + #|prefix|)) source)).
  repeat split; try reflexivity.
  unfold fields. rw !lift_context_indexed. rw !nth_error_mapi raw_at mapi_length. cbn [option_map Nat.add].
  replace (#|raw| - S (#|raw| - S #|prefix|)) with #|prefix| by lia.
  replace (nparams + #|raw| - S (#|raw| - S #|prefix|)) with (nparams + #|prefix|) by lia.
  reflexivity.
Qed.

(** Extend the typed branch substitution at an assumption field. *)
Lemma branch_field_callback {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ raw nparams source_extra extra nindices
    insertion prefix d rest positions depth σ :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  wf Σ ->
  List.rev (PCUICEnvironment.lift_context source_extra nparams raw) = prefix ++ d :: rest ->
  wf_local Σ (fields ++ Γ) ->
  insertion + source_extra = #|fields| + nparams + S nindices + extra ->
  (ren (field_renaming positions depth) ∘s σ) ≐1
    branch_source_projection fields nindices nparams insertion #|prefix| ->
  typing Σ (fields ++ Γ)
    (inst (unfold_local_definitions fields) (tRel (#|fields| - S #|prefix|)))
    (inst σ (P.relocate_fields positions depth d.(decl_type))).
Proof.
  intros fields wfΣ partition local insertion_eq projected.
  destruct (paired_constructor_field_lookup raw nparams source_extra extra nindices prefix d rest partition)
    as [bound [source [target [raw_at [type_eq [found target_eq]]]]]].
  assert (field_count : #|fields| = #|raw|).
  { unfold fields. now rw !(lift_context_length _ _ _). }
  rw type_eq. cbn [map_decl decl_type].
  rw (branch_source_field_instantiation fields nindices nparams insertion #|prefix|
    extra source_extra positions depth σ source.(decl_type) ltac:(lia) insertion_eq projected).
  assert (found' : nth_error (fields ++ Γ) (#|raw| - S #|prefix|) = Some target).
  { apply nth_error_app_left. exact found. }
  pose proof (type_Rel Σ _ _ _ local found') as typed.
  pose proof (unfold_local_definitions_conversion (wfΣ := wfΣ) (Γ := Γ) (Δ := fields) local) as unfolded.
  pose proof (type_inst (wfΣ := wfΣ) local (cs_left _ _ _ _ _ _ unfolded) typed) as instantiated.
  rw target_eq in instantiated. cbn [map_decl decl_type] in instantiated.
  rw field_count. replace (S (#|raw| - S #|prefix|)) with (#|raw| - #|prefix|) in instantiated by lia.
  exact instantiated.
Qed.

(** Extend the typed branch substitution at a local definition. *)
Lemma branch_definition_callback raw nparams source_extra extra nindices insertion prefix d rest
    positions depth σ value :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  List.rev (PCUICEnvironment.lift_context source_extra nparams raw) = prefix ++ d :: rest ->
  insertion + source_extra = #|fields| + nparams + S nindices + extra ->
  (ren (field_renaming positions depth) ∘s σ) ≐1
    branch_source_projection fields nindices nparams insertion #|prefix| ->
  d.(decl_body) = Some value ->
  inst σ (P.relocate_fields positions depth value) =
    inst (unfold_local_definitions fields) (tRel (#|fields| - S #|prefix|)).
Proof.
  intros fields partition insertion_eq projected defined.
  destruct (paired_constructor_field_lookup raw nparams source_extra extra nindices prefix d rest partition)
    as [bound [source [target [raw_at [type_eq [found target_eq]]]]]].
  assert (field_count : #|fields| = #|raw|).
  { unfold fields. now rw !(lift_context_length _ _ _). }
  rw type_eq in defined. cbn [map_decl decl_body] in defined.
  destruct source.(decl_body) as [body|] eqn:source_body; [|discriminate].
  cbn [option_map] in defined. injection defined as <-.
  rw (branch_source_field_instantiation fields nindices nparams insertion #|prefix|
    extra source_extra positions depth σ body ltac:(lia) insertion_eq projected).
  assert (target_body : target.(decl_body) =
      Some (lift (S nindices) #|prefix| (lift extra (nparams + #|prefix|) body))).
  { rw target_eq. cbn [map_decl decl_body]. now rw source_body. }
  pose proof (unfold_local_definitions_definition fields (#|raw| - S #|prefix|) target _
    found target_body) as definition.
  change (inst (unfold_local_definitions fields) (tRel (#|raw| - S #|prefix|)) =
    inst (unfold_local_definitions fields) (lift0 (S (#|raw| - S #|prefix|))
      (lift (S nindices) #|prefix| (lift extra (nparams + #|prefix|) body)))) in definition.
  rw field_count.
  replace (S (#|raw| - S #|prefix|)) with (#|raw| - #|prefix|) in definition by lia.
  symmetry. exact definition.
Qed.

(** Instantiate the parameter telescope before processing constructor fields. *)
Local Lemma initial_parameter_telescope_substitution {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ prefix nonuniform
    insertion source_extra actual_extra :
  wf Σ -> assumption_context nonuniform ->
  wf_local Σ (prefix ++ PCUICEnvironment.lift_context actual_extra 0 nonuniform ++ Γ) ->
  insertion + source_extra = #|prefix| + #|nonuniform| + actual_extra ->
  typed_telescope_substitution Σ (prefix ++ PCUICEnvironment.lift_context actual_extra 0 nonuniform ++ Γ)
    insertion (PCUICEnvironment.lift_context source_extra 0 nonuniform)
    (context_arguments nonuniform #|prefix|)
    (List.rev (context_arguments nonuniform #|prefix|)).
Proof.
  intros wfΣ assumptions local count.
  pose proof (ctx_inst_context_arguments_at Σ Γ (PCUICEnvironment.lift_context actual_extra 0 nonuniform)
    prefix wfΣ local) as spine.
  rw context_arguments_lift !lift_context_length
    lift_context_add_same_cutoff in spine.
  unfold typed_telescope_substitution.
  rw lift_context_add_same_cutoff count.
  split; [exact spine|].
  apply context_subst_assumption_context.
  - apply assumption_context_lift_context. exact assumptions.
  - rw lift_context_length.
    pose proof (f_equal (@length term)
      (assumption_context_arguments_offset_ids nonuniform #|prefix| assumptions)) as size.
    rw List.length_rev length_map idsn_length in size. lia.
Qed.

(** Extract the field argument and any recursive result from one branch entry. *)
Definition field_call_arguments_entry (entry : (nat * context_decl) * option term) : list term :=
  match entry.1.2.(decl_body) with
  | Some _ => []
  | None => tRel entry.1.1 :: match entry.2 with Some proof => [proof] | None => [] end
  end.

(** Recover interleaved field arguments from paired entries and recursive calls. *)
Local Lemma field_call_arguments_combine entries calls :
  field_call_arguments entries calls = flat_map field_call_arguments_entry (combine entries calls).
Proof.
  induction entries as [|[i d] entries ih] in calls |- *; destruct calls as [|call calls];
    cbn [field_call_arguments combine flat_map field_call_arguments_entry fst snd]; try reflexivity.
  unfold field_call_arguments_entry at 1. cbn [fst snd].
  destruct d.(decl_body); cbn; [exact (ih calls)|]. destruct call; cbn; now rw ih.
Qed.

(** Relate a source field to the corresponding branch entry and its optional recursive call. *)
Definition field_trace_matches kn (field_value hyp_value : nat -> term) q
    (source : context_decl) (entry : (nat * context_decl) * option term) : Prop :=
  (match source.(decl_body), entry.1.2.(decl_body) with
   | Some _, Some _ | None, None => True | _, _ => False end) /\
  ((match entry.2 with Some _ => 1 | None => 0 end) = recursive_field kn source) /\
  (source.(decl_body) = None -> field_value q = tRel entry.1.1) /\
  (forall proof, entry.2 = Some proof -> hyp_value q = proof).

(** Relate the instantiated method arguments to their recorded field trace. *)
Lemma instantiated_field_arguments_trace kn field_value hyp_value start source entries calls :
  All2i (field_trace_matches kn field_value hyp_value) start source (combine entries calls) ->
  instantiated_field_arguments kn field_value hyp_value start source = field_call_arguments entries calls.
Proof.
  intro related. rw field_call_arguments_combine.
  induction related as [start|start d [[i actual] call] source pairs properties related ih];
    cbn [instantiated_field_arguments flat_map field_call_arguments_entry fst snd].
  - reflexivity.
  - destruct properties as [kind [flag [field hyp]]].
    unfold field_call_arguments_entry at 1. cbn [fst snd].
    cbn [fst snd] in kind, flag, field, hyp.
    destruct d.(decl_body) as [value|] eqn:source_body;
      destruct actual.(decl_body) as [value'|] eqn:actual_body;
      cbn [field_trace_matches fst snd] in kind; try contradiction.
    + exact ih.
    + rw -flag (field eq_refl). destruct call as [proof|]; cbn [Nat.eqb]; [|exact (f_equal (cons (tRel
      i)) ih)].
      rw (hyp proof eq_refl) ih. reflexivity.
Qed.

(** Recover the corresponding induction hypothesis from a generated recursive call. *)
Lemma make_rec_call_hyp_of_proof kn mib s nuniform nparams Γ shared_args pred_offset fix_offset position
  ty sd d proof :
  block_arities kn mib -> nuniform + nparams = mib.(ind_npars) ->
  component_arities mib nparams Γ pred_offset -> recursive_arity_valid kn mib ty ->
  nth_error Γ position = Some d -> product_arity d.(decl_type) = product_arity ty ->
  P.make_rec_call_proof kn mib nuniform Γ shared_args fix_offset position ty sd = Some (Some proof) ->
  ∑ hyp, P.make_rec_call_hyp kn mib s nuniform Γ pred_offset position ty sd = Some (Some hyp).
Proof.
  intros metadata params motives valid found arity made.
  destruct (P.make_rec_call_hyp kn mib s nuniform Γ pred_offset position ty sd) as [[hyp|]|] eqn:generated.
  - exists hyp. reflexivity.
  - pose proof (rec_hyp_proof_presence kn mib s nuniform nuniform Γ Γ shared_args pred_offset fix_offset
      position position ty ty sd sd None (Some proof) eq_refl generated made) as presence.
    discriminate presence.
  - exfalso. destruct (make_rec_call_hyp_success kn mib s nuniform nparams Γ pred_offset position
      ty sd d metadata params motives valid found arity) as [hyp [success _]].
    rw generated in success. discriminate.
Qed.

(** Read a recursive result from the call trace, using a default when the entry is absent. *)
Definition trace_hypothesis (calls : list (option term)) q : term :=
  match nth_error calls q with Some (Some p) => p | _ => tRel 0 end.

(** Align source declarations with generated branch entries and their indices. *)
Lemma constructor_source_field_trace_data raw nparams source_extra extra nindices q d entry :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  nth_error (List.rev (PCUICEnvironment.lift_context source_extra nparams raw)) q = Some d ->
  nth_error (List.rev (mapi (fun j d => (j,d)) fields)) q = Some entry ->
  entry.1 = #|fields| - S q /\
  nth_error fields entry.1 = Some entry.2 /\
  (match d.(decl_body), entry.2.(decl_body) with Some _, Some _ | None, None => True | _,_ => False end) /\
  recursive_signature d.(decl_type) = recursive_signature entry.2.(decl_type) /\
  d.(decl_sort) = entry.2.(decl_sort).
Proof.
  intros fields source_at entry_at.
  destruct (nth_error_split _ _ source_at) as [prefix [rest [partition prefix_length]]].
  destruct (paired_constructor_field_lookup raw nparams source_extra extra nindices prefix d rest partition)
    as [bound [source [target [raw_at [type_eq [found target_eq]]]]]].
  assert (field_count : #|fields| = #|raw|).
  { unfold fields. now rw !(lift_context_length _ _ _). }
  assert (q_bound : q < #|fields|) by lia.
  rw (nth_error_rev_inv (mapi (fun j d => (j,d)) fields) q ltac:(rw mapi_length; exact q_bound))
    mapi_length in entry_at.
  rw nth_error_mapi field_count -prefix_length found in entry_at.
  cbn [option_map] in entry_at. injection entry_at as <-.
  cbn [fst snd]. split; [lia|]. split.
  - exact found.
  - rw type_eq target_eq. cbn [map_decl decl_type decl_body decl_sort].
    split; [now destruct source.(decl_body)|].
    split; [now rw !recursive_signature_lift|reflexivity].
Qed.

(** The generated recursive-call trace matches the source constructor fields. *)
Lemma constructor_source_trace_matching kn mib nuniform Γ shared_args offset raw nparams source_extra
  extra nindices calls :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  let entries := List.rev (mapi (fun j d => (j,d)) fields) in
  All2 (field_call_equation kn mib nuniform Γ shared_args offset) entries calls ->
  All2i (field_trace_matches kn
    (fun q => inst (unfold_local_definitions fields) (tRel (#|fields| - S q)))
    (trace_hypothesis calls)) 0
    (List.rev (PCUICEnvironment.lift_context source_extra nparams raw)) (combine entries calls).
Proof.
  intros fields entries trace.
  pose proof (All2_length trace) as trace_count.
  assert (source_count : #|List.rev (PCUICEnvironment.lift_context source_extra nparams raw)| = #|entries|).
  { unfold entries, fields. rw !List.length_rev mapi_length.
    now rw List.length_rev mapi_length !lift_context_length. }
  apply All2i_from_nth_error.
  - rw length_combine -trace_count Nat.min_id. exact source_count.
  - intros q d [entry call] source_at paired_at.
    destruct (nth_error_combine_Some _ _ _ _ _ paired_at) as [entry_at call_at].
    destruct (constructor_source_field_trace_data raw nparams source_extra extra nindices q d entry
      source_at entry_at) as [index_eq [actual_at [kind [signature sort_eq]]]].
    pose proof (All2_nth_error q entry call trace entry_at call_at) as made.
    unfold field_trace_matches. cbn [fst snd Nat.add].
    split; [exact kind|]. split.
    + unfold field_call_equation in made.
      destruct d.(decl_body) as [value|] eqn:source_body;
        destruct entry.2.(decl_body) as [value'|] eqn:actual_body; cbn in kind; try contradiction.
      * subst call. unfold recursive_field. now rw source_body.
      * pose proof (make_rec_call_proof_count _ _ _ _ _ _ _ _ _ _ made) as count.
        rw count. unfold recursive_field. cbn [vass decl_body decl_type].
        rw source_body recursive_signature_lift -signature. reflexivity.
    + split.
      * intro source_body. rw index_eq.
        apply unfold_local_definitions_assumption with (d:=entry.2).
        -- now rw -index_eq.
        -- rw source_body in kind. destruct entry.2.(decl_body); [contradiction|reflexivity].
      * intros proof same. unfold trace_hypothesis. now rw call_at same.
Qed.

(** Relocation preserves whether a source field contributes an induction hypothesis. *)
Lemma relocated_rec_call_hyp_presence kn mib s nuniform Γ offset position d positions depth result :
  d.(decl_body) = None ->
  let target := map_decl (P.relocate_fields positions depth) d in
  P.make_rec_call_hyp kn mib s nuniform Γ offset position
    (lift0 1 target.(decl_type)) target.(decl_sort) = Some result ->
  (match result with Some _ => 1 | None => 0 end) = recursive_field kn d.
Proof.
  intros body target generated.
  pose proof (make_rec_call_hyp_count _ _ _ _ _ _ _ _ _ _ generated) as count.
  rw count. unfold recursive_field. cbn [vass map_decl decl_type decl_body].
  rw body recursive_signature_lift recursive_signature_relocate. reflexivity.
Qed.

(** Locate the generated call for a selected recursive source field. *)
Lemma constructor_source_trace_recursive_call kn mib nuniform Γ shared_args offset raw nparams
  source_extra extra nindices
    calls prefix d rest :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  let entries := List.rev (mapi (fun j d => (j,d)) fields) in
  All2 (field_call_equation kn mib nuniform Γ shared_args offset) entries calls ->
  List.rev (PCUICEnvironment.lift_context source_extra nparams raw) = prefix ++ d :: rest ->
  d.(decl_body) = None -> recursive_field kn d = 1 ->
  ∑ actual,
    nth_error fields (#|fields| - S #|prefix|) = Some actual ×
    P.make_rec_call_proof kn mib nuniform Γ shared_args offset (#|fields| - S #|prefix|)
      (lift0 (S (#|fields| - S #|prefix|)) actual.(decl_type)) actual.(decl_sort) =
      Some (Some (trace_hypothesis calls #|prefix|)).
Proof.
  intros fields entries trace partition body recursive.
  pose proof (constructor_source_trace_matching kn mib nuniform Γ shared_args offset raw nparams
    source_extra extra
    nindices calls trace) as related.
  assert (source_at : nth_error (List.rev (PCUICEnvironment.lift_context source_extra nparams raw))
    #|prefix| = Some d).
  { rw partition nth_error_app_ge; [lia|]. now rw Nat.sub_diag. }
  destruct (All2i_nth_error_l _ _ _ _ _ _ related source_at)
    as [[entry call] [paired_at matched]].
  destruct (nth_error_combine_Some _ _ _ _ _ paired_at) as [entry_at call_at].
  destruct (constructor_source_field_trace_data raw nparams source_extra extra nindices #|prefix| d entry
    source_at entry_at) as [index_eq [actual_at [kind [signature sort_eq]]]].
  unfold field_trace_matches in matched. cbn [fst snd Nat.add] in matched.
  destruct matched as [_ [presence [field proof]]].
  rw recursive in presence. destruct call as [p|]; [|discriminate].
  exists entry.2. split; [now rw -index_eq|].
  pose proof (All2_nth_error _ _ _ trace entry_at call_at) as made.
  unfold field_call_equation in made. rw body in kind.
  destruct entry.2.(decl_body) as [value|] eqn:actual_body; [contradiction|].
  unfold trace_hypothesis. rw call_at -index_eq. exact made.
Qed.

(** Extend the initial parameter substitution to the return context. *)
Lemma initial_return_parameter_substitution {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) tail fields kn u i component uniform nonuniform
    extra insertion source_extra :
  let ctx := P.make_return_context kn u i component uniform nonuniform extra in
  let nindices := #|P.get_indices u component| in
  wf Σ -> assumption_context nonuniform ->
  wf_local Σ (fields ++ ctx ++ tail) ->
  insertion + source_extra = #|fields| + S nindices + #|nonuniform| + extra ->
  typed_telescope_substitution Σ (fields ++ ctx ++ tail) insertion
    (PCUICEnvironment.lift_context source_extra 0 nonuniform)
    (context_arguments nonuniform (#|fields| + S nindices))
    (List.rev (context_arguments nonuniform (#|fields| + S nindices))).
Proof.
  intros ctx nindices wfΣ assumptions local count.
  set (x := vass (mkBindAnn (nNamed "x") component.(ind_relevance))
    (subst_instance_sort u component.(ind_sort))
    (P.make_ind kn u i uniform nonuniform (P.get_indices u component) extra)).
  set (prefix := fields ++ x :: PCUICEnvironment.lift_context extra #|nonuniform| (P.get_indices u
    component)).
  assert (prefix_length : #|prefix| = #|fields| + S nindices).
  { unfold prefix. rw length_app. cbn [length]. rw (lift_context_length _ _ _). reflexivity. }
  assert (partition : fields ++ ctx ++ tail = prefix ++ PCUICEnvironment.lift_context extra 0 nonuniform
    ++ tail).
  { unfold ctx, P.make_return_context, prefix, x. rw -!app_assoc; cbn [app]; now rw -!app_assoc. }
  rw partition in local. rw -prefix_length in count.
  rw partition -prefix_length. exact (initial_parameter_telescope_substitution Σ tail prefix
    nonuniform insertion source_extra extra wfΣ assumptions local count).
Qed.

End FieldSubstitutions.

(** ** 6.7. Instantiating induction hypotheses *)
Module Export RecursiveHypotheses.
(** Agreement of recursive hypotheses under field projections. *)

Lemma recognized_recursive_hypothesis_data kn mib s nuniform Γ offset position ty sd
    locals ind u args r hyp :
  decompose_prod_decls ty sd = (locals, tInd ind u args, r) ->
  P.make_rec_call_hyp kn mib s nuniform Γ offset position ty sd = Some (Some hyp) ->
  ∑ component value motive,
    (eqb kn ind.(inductive_mind) = true) ×
    (nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component) ×
    (apply_source_rel (locals ++ Γ) (position + #|locals|)
      (context_arguments locals 0) = Some value) ×
    (P.make_pred (locals ++ Γ)
      (offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals|)
      (skipn nuniform (firstn mib.(ind_npars) args))
      (skipn mib.(ind_npars) args) value.(annotated_value) = Some motive) ×
    (hyp = close_prods locals s motive.(annotated_value)).
Proof.
  intros decomposed generated.
  unfold P.make_rec_call_hyp in generated. rw decomposed in generated.
  destruct (eqb kn ind.(inductive_mind)) eqn:own; [|discriminate].
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected;
    [|discriminate].
  destruct (apply_source_rel (locals ++ Γ) (position + #|locals|)
    (context_arguments locals 0)) as [value|] eqn:applied; [|discriminate].
  destruct (P.make_pred (locals ++ Γ)
    (offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals|)
    (skipn nuniform (firstn mib.(ind_npars) args))
    (skipn mib.(ind_npars) args) value.(annotated_value)) as [motive|] eqn:made;
    [|discriminate].
  injection generated as <-. exists component, value, motive. repeat split; assumption.
Qed.

(** Instantiate a recursive hypothesis under agreeing substitutions. *)
Local Lemma inst_recursive_hypothesis_agreement σ τ locals locals' s motive motive' :
  inst_context σ locals = inst_context τ locals' ->
  inst (⇑^#|locals| σ) motive = inst (⇑^#|locals'| τ) motive' ->
  inst σ (close_prods locals s motive).1 =
  inst τ (close_prods locals' s motive').1.
Proof.
  intros contexts returns. unfold close_prods. cbn [fst].
  now rw !inst_it_mkProd_or_LetIn contexts returns.
Qed.


(** Agreeing substitutions preserve a source-annotated field application. *)
Local Lemma apply_source_rel_inst_agreement σ τ Γ Γ' position position' d d'
    locals locals' signature signature' value value' :
  nth_error Γ position = Some d -> nth_error Γ' position' = Some d' ->
  d.(decl_sort) = d'.(decl_sort) ->
  recursive_signature (lift0 (S position) d.(decl_type)) = Some signature ->
  recursive_signature (lift0 (S position') d'.(decl_type)) = Some signature' ->
  inst σ (lift0 (S position) d.(decl_type)) =
    inst τ (lift0 (S position') d'.(decl_type)) ->
  inst_context σ locals = inst_context τ locals' ->
  σ position = τ position' ->
  apply_source_rel (locals ++ Γ) (position + #|locals|)
    (context_arguments locals 0) = Some value ->
  apply_source_rel (locals' ++ Γ') (position' + #|locals'|)
    (context_arguments locals' 0) = Some value' ->
  inst (⇑^#|locals| σ) value.(annotated_value) =
    inst (⇑^#|locals'| τ) value'.(annotated_value).
Proof.
  intros found found' sorts recognized recognized' types contexts variables applied applied'.
  assert (sizes : #|locals| = #|locals'|).
  { pose proof (f_equal (@length context_decl) contexts) as lengths.
    now rw !inst_context_length in lengths. }
  assert (arguments : context_arguments locals 0 = context_arguments locals' 0).
  { rw -(context_arguments_inst_context σ) contexts context_arguments_inst_context. reflexivity. }
  rw (source_rel_under_locals _ _ _ _ found) in applied.
  rw (source_rel_under_locals _ _ _ _ found') in applied'.
  pose proof (apply_source_type_inst_at_ind (⇑^#|locals| σ)
    (lift0 #|locals| (lift0 (S position) d.(decl_type))) signature _ _ [] _ _
    ltac:(unfold lift0; rw recursive_signature_lift; exact recognized) applied) as transformed.
  pose proof (apply_source_type_inst_at_ind (⇑^#|locals'| τ)
    (lift0 #|locals'| (lift0 (S position') d'.(decl_type))) signature' _ _ [] _ _
    ltac:(unfold lift0; rw recursive_signature_lift; exact recognized') applied') as transformed'.
  cbn [map length] in transformed, transformed'.
  rw Upn_0 inst_upn_lift in transformed.
  rw Upn_0 inst_upn_lift in transformed'.
  assert (variables' : inst (⇑^#|locals| σ) (tRel (position + #|locals|)) =
    inst (⇑^#|locals'| τ) (tRel (position' + #|locals'|))).
  { replace (position + #|locals|) with (#|locals| + position) by lia.
    replace (position' + #|locals'|) with (#|locals'| + position') by lia.
    change ((⇑^#|locals| σ) (#|locals| + position) = (⇑^#|locals'| τ) (#|locals'| + position')).
    change (((shiftk #|locals|) ∘s (⇑^#|locals| σ)) position =
      ((shiftk #|locals'|) ∘s (⇑^#|locals'| τ)) position').
    rw !shiftn_Upn. change (inst (shiftk #|locals|) (σ position) =
      inst (shiftk #|locals'|) (τ position')). now rw variables sizes. }
  assert (arguments' : map (inst (⇑^#|locals| σ)) (context_arguments locals 0) =
    map (inst (⇑^#|locals'| τ)) (context_arguments locals' 0)).
  { rw !context_arguments_extended. change (map (inst (⇑^#|locals| σ)) (to_extended_list locals) =
      map (inst (⇑^#|locals'| τ)) (to_extended_list locals')).
    rw !inst_to_extended_list. rw !context_arguments_extended in arguments. exact arguments. }
  rw types sorts variables' arguments' sizes in transformed.
  rw transformed' in transformed. injection transformed as result.
  rw sizes. symmetry. exact result.
Qed.

(** Relate argument contexts before and after inserting declarations. *)
Local Lemma inst_argument_context_insertion kn u i component uniform nonuniform
    values insertion depth outer :
  inst_context (⇑^depth (subst_consn values (shiftk insertion)))
    (eliminator_argument_context kn u i component uniform nonuniform
      (depth + #|values| + outer) nAnon) =
  eliminator_argument_context kn u i component uniform nonuniform
    (depth + insertion + outer) nAnon.
Proof.
  replace (depth + #|values| + outer) with (depth + (#|values| + outer)) by lia.
  rw -eliminator_argument_context_lift inst_context_upn_lift.
  rw -eliminator_argument_context_lift inst_context_insert_cancel.
  rw !eliminator_argument_context_lift. f_equal. lia.
Qed.

(** Relate argument contexts after unfolding local definitions. *)
Local Lemma inst_argument_context_unfold kn u i component uniform nonuniform fields depth outer :
  #|fields| <= outer ->
  inst_context (⇑^depth (unfold_local_definitions fields))
    (eliminator_argument_context kn u i component uniform nonuniform
      (depth + outer) nAnon) =
  eliminator_argument_context kn u i component uniform nonuniform
    (depth + outer) nAnon.
Proof.
  intro bound. rw -eliminator_argument_context_lift inst_context_upn_lift.
  replace outer with (#|fields| + (outer - #|fields|)) at 1 by lia.
  rw -eliminator_argument_context_lift inst_context_unfold_lift.
  rw !eliminator_argument_context_lift. f_equal. lia.
Qed.

(** Agreeing substitutions give the same instantiated motive spine. *)
Local Lemma inst_motive_spine_agreement σ τ Ξ Ξ' position position' s args args' :
  inst_context σ Ξ = inst_context τ Ξ' ->
  σ position = τ position' ->
  map (inst σ) args = map (inst τ) args' ->
  inst σ (mkApps (tRel position) (app_spine Ξ (Sort.super s) (tSort s) args)) =
  inst τ (mkApps (tRel position') (app_spine Ξ' (Sort.super s) (tSort s) args')).
Proof.
  intros contexts variables arguments. rw !inst_mkApps !inst_app_spine.
  cbn [inst]. now rw contexts variables arguments.
Qed.

(** Compare telescope decompositions under agreeing substitutions. *)
Lemma decompose_prod_decls_inst_agreement σ τ ty ty' sd locals locals' ind u args args' r r' :
  decompose_prod_decls ty sd = (locals, tInd ind u args, r) ->
  decompose_prod_decls ty' sd = (locals', tInd ind u args', r') ->
  inst σ ty = inst τ ty' ->
  (inst_context σ locals = inst_context τ locals') ×
  (map (inst (⇑^#|locals| σ)) args = map (inst (⇑^#|locals'| τ)) args').
Proof.
  intros decomposed decomposed' types.
  pose proof (decompose_prod_decls_inst_at_ind _ _ σ _ _ _ _ _ decomposed) as source.
  pose proof (decompose_prod_decls_inst_at_ind _ _ τ _ _ _ _ _ decomposed') as actual.
  rw types actual in source. injection source as contexts arguments sorts.
  split; symmetry; assumption.
Qed.

(** Compare recursive hypothesis types under agreeing substitutions. *)
Local Lemma recursive_hypothesis_inst_agreement kn u mib s uniform nonuniform
    prefix prefix' suffix' σ τ position position' d d' locals locals' i component args args' r r' hyp hyp' :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Γ := prefix ++ preds ++ uniform in
  let Γ' := prefix' ++ preds ++ suffix' in
  nth_error mib.(ind_bodies) i = Some component ->
  nth_error Γ position = Some d -> nth_error Γ' position' = Some d' ->
  d.(decl_sort) = d'.(decl_sort) ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) =
    (locals, tInd (mkInd kn i) u args, r) ->
  decompose_prod_decls (lift0 (S position') d'.(decl_type)) d'.(decl_sort) =
    (locals', tInd (mkInd kn i) u args', r') ->
  inst σ (lift0 (S position) d.(decl_type)) =
    inst τ (lift0 (S position') d'.(decl_type)) ->
  σ position = τ position' ->
  inst_context (⇑^#|locals| σ)
    (eliminator_argument_context kn u i component uniform nonuniform
      (#|locals ++ prefix| + #|mib.(ind_bodies)|) nAnon) =
  inst_context (⇑^#|locals'| τ)
    (eliminator_argument_context kn u i component uniform nonuniform
      (#|locals' ++ prefix'| + #|mib.(ind_bodies)|) nAnon) ->
  (⇑^#|locals| σ) (#|locals ++ prefix| + (#|mib.(ind_bodies)| - S i)) =
    (⇑^#|locals'| τ) (#|locals' ++ prefix'| + (#|mib.(ind_bodies)| - S i)) ->
  P.make_rec_call_hyp kn mib s (context_assumptions uniform) Γ #|prefix|
    position (lift0 (S position) d.(decl_type)) d.(decl_sort) = Some (Some hyp) ->
  P.make_rec_call_hyp kn mib s (context_assumptions uniform) Γ' #|prefix'|
    position' (lift0 (S position') d'.(decl_type)) d'.(decl_sort) = Some (Some hyp') ->
  inst σ hyp.1 = inst τ hyp'.1.
Proof.
  intros preds Γ Γ' selected found found' sorts decomposed decomposed' types variables templates heads
    made made'.
  assert (recognized : recursive_signature (lift0 (S position) d.(decl_type)) =
    Some (mkInd kn i, #|args|)).
  { pose proof (recursive_signature_decompose (lift0 (S position) d.(decl_type)) d.(decl_sort)) as shape.
    now rw decomposed in shape. }
  assert (recognized' : recursive_signature (lift0 (S position') d'.(decl_type)) =
    Some (mkInd kn i, #|args'|)).
  { pose proof (recursive_signature_decompose (lift0 (S position') d'.(decl_type)) d'.(decl_sort)) as shape.
    now rw decomposed' in shape. }
  assert (decomposed'' : decompose_prod_decls (lift0 (S position') d'.(decl_type)) d.(decl_sort) =
    (locals', tInd (mkInd kn i) u args', r')).
  { now rw sorts. }
  destruct (decompose_prod_decls_inst_agreement σ τ _ _ _ _ _ _ _ _ _ _ _
    decomposed decomposed'' types) as [contexts arguments].
  destruct (recognized_recursive_hypothesis_data kn mib s (context_assumptions uniform)
    Γ #|prefix| position (lift0 (S position) d.(decl_type)) d.(decl_sort)
    locals (mkInd kn i) u args r hyp decomposed made) as [component0 [value [motive [own [selected0
      [applied [pred_made hyp_eq]]]]]]].
  destruct (recognized_recursive_hypothesis_data kn mib s (context_assumptions uniform)
    Γ' #|prefix'| position' (lift0 (S position') d'.(decl_type)) d'.(decl_sort)
    locals' (mkInd kn i) u args' r' hyp' decomposed' made') as [component1 [value' [motive' [own'
      [selected1 [applied' [pred_made' hyp_eq']]]]]]].
  assert (values : inst (⇑^#|locals| σ) value.(annotated_value) =
      inst (⇑^#|locals'| τ) value'.(annotated_value)).
  { exact (apply_source_rel_inst_agreement σ τ Γ Γ' position position' d d'
      locals locals' _ _ value value' found found' sorts recognized recognized' types contexts variables
        applied applied'). }
  assert (pred_made0 : P.make_pred ((locals ++ prefix) ++ preds ++ uniform)
      (#|locals ++ prefix| + (#|mib.(ind_bodies)| - S i))
      (skipn (context_assumptions uniform) (firstn mib.(ind_npars) args))
      (skipn mib.(ind_npars) args) value.(annotated_value) = Some motive).
  { unfold Γ in pred_made. rw -app_assoc. replace (#|locals ++ prefix| + (#|mib.(ind_bodies)| - S i))
      with (#|prefix| + (#|mib.(ind_bodies)| - S i) + #|locals|) by (len; lia). exact pred_made. }
  assert (pred_made1 : P.make_pred ((locals' ++ prefix') ++ preds ++ suffix')
      (#|locals' ++ prefix'| + (#|mib.(ind_bodies)| - S i))
      (skipn (context_assumptions uniform) (firstn mib.(ind_npars) args'))
      (skipn mib.(ind_npars) args') value'.(annotated_value) = Some motive').
  { unfold Γ' in pred_made'. rw -app_assoc. replace (#|locals' ++ prefix'| + (#|mib.(ind_bodies)| - S i))
      with (#|prefix'| + (#|mib.(ind_bodies)| - S i) + #|locals'|) by (len; lia). exact pred_made'. }
  pose proof (make_pred_spine kn u mib s uniform nonuniform (locals ++ prefix) i component
    _ _ _ _ selected pred_made0) as motive_eq.
  pose proof (make_pred_spine_in_context kn u mib s uniform nonuniform (locals' ++ prefix') suffix' i
    component
    _ _ _ _ selected pred_made1) as motive_eq'.
  rw hyp_eq hyp_eq'. apply inst_recursive_hypothesis_agreement; [exact contexts|].
  rw motive_eq motive_eq'. apply inst_motive_spine_agreement;
    [exact templates|exact heads|].
  rw !map_app. cbn [map]. rw values. f_equal.
  - rw !map_skipn -!firstn_map. now rw arguments.
  - rw !map_skipn. now rw arguments.
Qed.

(** Evaluate a lifted substitution beyond its locally bound variables. *)
Local Lemma upn_external depth σ i :
  (⇑^depth σ) (depth + i) = lift0 depth (σ i).
Proof.
  change (((shiftk depth) ∘s (⇑^depth σ)) i = lift0 depth (σ i)).
  rw shiftn_Upn. change (inst (shiftk depth) (σ i) = lift0 depth (σ i)).
  symmetry. apply lift0_inst.
Qed.

(** Identify the images of motive variables after context insertion. *)
Local Lemma recursive_motive_insertion_images kn u mib i component uniform nonuniform
    (prefix prefix' : context) values fields insertion before depth :
  #|prefix| = #|values| + before ->
  #|prefix'| = insertion + before ->
  #|fields| <= #|prefix'| ->
  (inst_context (⇑^depth (subst_consn values (shiftk insertion)))
      (eliminator_argument_context kn u i component uniform nonuniform
        (depth + #|prefix| + #|mib.(ind_bodies)|) nAnon) =
   inst_context (⇑^depth (unfold_local_definitions fields))
      (eliminator_argument_context kn u i component uniform nonuniform
        (depth + #|prefix'| + #|mib.(ind_bodies)|) nAnon)) ×
  ((⇑^depth (subst_consn values (shiftk insertion)))
       (depth + #|prefix| + (#|mib.(ind_bodies)| - S i)) =
   (⇑^depth (unfold_local_definitions fields))
       (depth + #|prefix'| + (#|mib.(ind_bodies)| - S i))).
Proof.
  intros source_size actual_size bound. split.
  - rw source_size.
    replace (depth + (#|values| + before) + #|mib.(ind_bodies)|) with
      (depth + #|values| + (before + #|mib.(ind_bodies)|)) by lia.
    rw inst_argument_context_insertion.
    replace (depth + #|prefix'| + #|mib.(ind_bodies)|) with
      (depth + (#|prefix'| + #|mib.(ind_bodies)|)) by lia.
    rw (inst_argument_context_unfold kn u i component uniform nonuniform fields depth
      (#|prefix'| + #|mib.(ind_bodies)|) ltac:(lia)).
    f_equal. lia.
  - replace (depth + #|prefix| + (#|mib.(ind_bodies)| - S i)) with
      (depth + (#|prefix| + (#|mib.(ind_bodies)| - S i))) by lia.
    replace (depth + #|prefix'| + (#|mib.(ind_bodies)| - S i)) with
      (depth + (#|prefix'| + (#|mib.(ind_bodies)| - S i))) by lia.
    rw !upn_external. f_equal.
    rw (subst_consn_ge (l := values) (σ := shiftk insertion)
      (i := #|prefix| + (#|mib.(ind_bodies)| - S i)) ltac:(lia)).
    rw (unfold_local_definitions_external fields
      (#|prefix'| + (#|mib.(ind_bodies)| - S i)) ltac:(lia)).
    change (tRel (insertion + (#|prefix| + (#|mib.(ind_bodies)| - S i) - #|values|)) =
      tRel (#|prefix'| + (#|mib.(ind_bodies)| - S i))). f_equal. lia.
Qed.

(** Inserting declarations preserves the instantiated recursive hypothesis type. *)
Lemma recursive_hypothesis_insertion_agreement kn u mib s uniform nonuniform
    prefix prefix' suffix' values fields insertion before position position' d d' locals locals' i
      component args args' r r' hyp hyp' :
  let σ := subst_consn values (shiftk insertion) in
  let τ := unfold_local_definitions fields in
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Γ := prefix ++ preds ++ uniform in
  let Γ' := prefix' ++ preds ++ suffix' in
  nth_error mib.(ind_bodies) i = Some component ->
  nth_error Γ position = Some d -> nth_error Γ' position' = Some d' ->
  d.(decl_sort) = d'.(decl_sort) ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) =
    (locals, tInd (mkInd kn i) u args, r) ->
  decompose_prod_decls (lift0 (S position') d'.(decl_type)) d'.(decl_sort) =
    (locals', tInd (mkInd kn i) u args', r') ->
  inst σ (lift0 (S position) d.(decl_type)) =
    inst τ (lift0 (S position') d'.(decl_type)) ->
  σ position = τ position' ->
  #|prefix| = #|values| + before ->
  #|prefix'| = insertion + before ->
  #|fields| <= #|prefix'| ->
  P.make_rec_call_hyp kn mib s (context_assumptions uniform) Γ #|prefix|
    position (lift0 (S position) d.(decl_type)) d.(decl_sort) = Some (Some hyp) ->
  P.make_rec_call_hyp kn mib s (context_assumptions uniform) Γ' #|prefix'|
    position' (lift0 (S position') d'.(decl_type)) d'.(decl_sort) = Some (Some hyp') ->
  inst σ hyp.1 = inst τ hyp'.1.
Proof.
  intros σ τ preds Γ Γ' selected found found' sorts decomposed decomposed' types variables
    source_size actual_size bound made made'.
  assert (decomposed'' : decompose_prod_decls (lift0 (S position') d'.(decl_type)) d.(decl_sort) =
    (locals', tInd (mkInd kn i) u args', r')).
  { now rw sorts. }
  destruct (decompose_prod_decls_inst_agreement σ τ _ _ _ _ _ _ _ _ _ _ _
    decomposed decomposed'' types) as [contexts arguments].
  assert (sizes : #|locals| = #|locals'|).
  { pose proof (f_equal (@length context_decl) contexts) as lengths.
    now rw !inst_context_length in lengths. }
  destruct (recursive_motive_insertion_images kn u mib i component uniform nonuniform
    prefix prefix' values fields insertion before #|locals| source_size actual_size bound)
    as [templates heads].
  eapply (recursive_hypothesis_inst_agreement kn u mib s uniform nonuniform
    prefix prefix' suffix' σ τ position position' d d' locals locals' i component args args' r r' hyp hyp');
    try eassumption.
  - unfold σ, τ. rw !length_app. now rw -sizes.
  - unfold σ, τ. rw !length_app. now rw -sizes.
Qed.

(** Recover the uniform-prefix bound for a selected constructor field. *)
Lemma uniform_fields_nth_bound kn ninds npars refs fields position d count :
  nth_error fields position = Some d -> d.(decl_body) = None ->
  count <= uniform_fields kn ninds npars refs fields ->
  count <= uniform_field kn ninds npars
    (repeat None position ++ refs) d.(decl_type).
Proof.
  induction fields as [|head fields ih] in position, refs |- *;
    intros found assumption checked; [destruct position; discriminate|].
  destruct position as [|position].
  - cbn in found. injection found as <-.
    cbn [uniform_fields] in checked. rw assumption in checked.
    cbn [repeat app]. eapply Nat.le_trans; [exact checked|apply Nat.le_min_l].
  - cbn in found. rw -parameter_none_prefix_snoc.
    apply (ih (None :: refs) position found assumption).
    cbn [uniform_fields] in checked.
    destruct head.(decl_body); [exact checked|].
    eapply Nat.le_trans; [exact checked|apply Nat.le_min_r].
Qed.

(** Recursive calls in a branch retain the recognized uniform parameters. *)
Lemma constructor_branch_recursive_uniform_arguments kn mib component ctor u uniform nonuniform
    extra nindices position d locals ind instance args r :
  let raw := subst_instance u ctor.(cstr_args) in
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra
    #|nonuniform| raw) in
  In component mib.(ind_bodies) -> In ctor component.(ind_ctors) ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  nth_error fields position = Some d -> d.(decl_body) = None ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) =
    (locals, tInd ind instance args, r) ->
  eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? #|mib.(ind_bodies)|) ->
  map annotation_skeleton (firstn (context_assumptions uniform) args) =
    map annotation_skeleton (context_arguments uniform (#|locals| + #|fields| + S nindices +
      #|nonuniform| + extra)).
Proof.
  intros raw fields member constructor partition count found assumption decomposed recursive.
  set (Nrefs := parameter_references (List.rev nonuniform)
    (context_assumptions uniform) []).
  set (Urefs := parameter_references (List.rev uniform) 0 []).
  set (refs := Nrefs ++ repeat None extra ++ Urefs).
  assert (all_checked : context_assumptions uniform <=
      uniform_fields kn #|mib.(ind_bodies)| mib.(ind_npars)
        (repeat None (S nindices) ++ refs) (List.rev fields)).
  { unfold fields. rw rev_eliminator_lift_context.
    pose proof (uniform_fields_insert kn #|mib.(ind_bodies)| mib.(ind_npars)
      [] refs (S nindices) (List.rev (PCUICEnvironment.lift_context extra #|nonuniform| raw))) as inserted.
    cbn [app length Nat.add] in inserted. rw inserted.
    pose proof (uniform_fields_insert_instance kn #|mib.(ind_bodies)| mib.(ind_npars)
      Nrefs Urefs extra ctor.(cstr_args) u) as inner.
    unfold Nrefs in inner. rw parameter_references_length List.length_rev in inner.
    cbn [length Nat.add] in inner. rw Nat.add_0_r in inner. fold Nrefs in inner. unfold refs. rw inner.
    unfold Nrefs, Urefs. rw (parameter_references_instantiated_partition mib.(ind_params) u
      uniform nonuniform partition) count.
    exact (count_uniform_parameters_constructor kn mib component ctor member constructor). }
  assert (bound : position < #|fields|) by (eapply nth_error_Some_length; exact found).
  pose proof found as reversed. rw (nth_error_rev fields position bound) in reversed.
  pose proof (uniform_fields_nth_bound kn #|mib.(ind_bodies)| mib.(ind_npars)
    (repeat None (S nindices) ++ refs) (List.rev fields) (#|fields| - S position) d
    (context_assumptions uniform) reversed assumption all_checked) as checked.
  pose proof (uniform_field_insert kn #|mib.(ind_bodies)| mib.(ind_npars)
    [] (repeat None (#|fields| - S position) ++ repeat None (S nindices) ++ refs)
    (S position) d.(decl_type)) as lifted.
  cbn [app length] in lifted. rw -lifted in checked.
  assert (refeq : repeat None (S position) ++ repeat None (#|fields| - S position) ++
      repeat None (S nindices) ++ refs = repeat None (#|fields| + S nindices) ++ refs).
  { rw !app_assoc -!repeat_app.
    replace (S position + (#|fields| - S position) + S nindices) with (#|fields| + S nindices) by lia.
    reflexivity. }
  rw refeq in checked.
  pose proof (uniform_recursive_head kn #|mib.(ind_bodies)| mib.(ind_npars)
    (repeat None (#|fields| + S nindices) ++ refs) _ d.(decl_sort) locals ind instance args r
    (context_assumptions uniform) decomposed recursive checked) as head.
  rw app_assoc -repeat_app in head. unfold refs, Nrefs, Urefs in head.
  pose proof (uniform_prefix_split_inserted uniform nonuniform args mib.(ind_npars)
    (#|locals| + (#|fields| + S nindices)) extra head) as result.
  rw result. do 2 f_equal. lia.
Qed.

(** Recover recursive-head metadata for an actual generated field. *)
Lemma constructor_actual_field_metadata {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib u i component k ctor extra nparams nindices position d :
  let fields := PCUICEnvironment.lift_context (S nindices) 0
    (PCUICEnvironment.lift_context extra nparams (subst_instance u ctor.(cstr_args))) in
  wf Σ -> declared_minductive Σ kn mib ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib ->
  recursive_instances_are_abstract kn mib ->
    consistent_instance_ext Σ mib.(ind_universes) u ->
  nth_error mib.(ind_bodies) i = Some component ->
  nth_error component.(ind_ctors) k = Some ctor ->
  nth_error fields position = Some d -> d.(decl_body) = None ->
  recursive_field_checks Σ kn mib u (lift0 (S position) d.(decl_type)) /\
  recursive_arity_valid kn mib (lift0 (S position) d.(decl_type)).
Proof.
  intros fields wfΣ declared formed source_recursive_instances instance selected constructed found assumption.
  pose proof (constructor_fields_recursive_checks Σ wfΣ kn mib u declared formed source_recursive_instances
    instance i k ctor
    (nth_error_In _ _ (constructors_nth mib i component k ctor selected constructed))) as instances.
  pose proof (local_constructor_recursive_arities _ _ _ wfΣ declared formed _ _ _ _ selected constructed)
    as arities.
  assert (instances' : All (fun d => d.(decl_body) = None ->
      recursive_field_checks Σ kn mib u d.(decl_type)) fields).
  { unfold fields. now apply ConstructorMethodTyping.recursive_head_instances_lift, ConstructorMethodTyping.recursive_head_instances_lift. }
  assert (arities' : Forall (fun d => d.(decl_body) = None ->
      recursive_arity_valid kn mib d.(decl_type)) fields).
  { unfold fields. now apply fields_arities_lift, fields_arities_lift, fields_arities_instance. }
  split.
  - rw lift_rename. apply recursive_field_checks_rename.
    exact (nth_error_all found instances' assumption).
  - apply recursive_arity_valid_lift.
    apply (Forall_All (Q := fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type))
      _ (fun _ proof => proof)) in arities'.
    exact (nth_error_all found arities' assumption).
Qed.

End RecursiveHypotheses.

(** ** 6.8. Applying constructor methods *)
Module Export MethodApplications.
(** Typing constructor method applications and their arguments. *)

Lemma make_type_ctor_data kn u mib s i k ctor uniform nonuniform previous outer ty :
  let args := (P.get_args u ctor).1 in
  let indices := (P.get_args u ctor).2 in
  let extra := #|mib.(ind_bodies)| + previous in
  let nonuniform' := PCUICEnvironment.lift_context extra 0 nonuniform in
  let base := nonuniform' ++ outer in
  P.make_type_ctor kn u mib s i k ctor uniform nonuniform previous outer = Some ty ->
  ∑ fields positions,
    (P.make_args_and_rec_calls kn mib s #|context_arguments uniform 0|
      (#|nonuniform| + previous) base
      (List.rev (PCUICEnvironment.lift_context extra #|nonuniform| args)) [] [] = Some (fields, positions)) ×
    let depth := #|fields| in
    let params := context_arguments uniform (depth + #|nonuniform| + extra) ++
      context_arguments nonuniform depth in
    let values := List.rev (flat_map (fun di =>
      match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
      (combine args positions)) in
    let node := tConstruct (mkInd kn i) k u (params ++ values) in
    let indices' := map (fun t => P.relocate_fields positions depth
      (lift extra (#|args| + #|nonuniform|) t)) indices in
    ∑ result,
      (P.make_pred (fields ++ base)
        (depth + #|nonuniform| + previous + (#|mib.(ind_bodies)| - S i))
        (context_arguments nonuniform depth) indices' node = Some result) ×
      (ty = close_prods (fields ++ nonuniform') s result.(annotated_value)).
Proof.
  intros args indices extra nonuniform' base generated.
  unfold P.make_type_ctor, P.get_args in generated. cbn [fst snd] in generated.
  fold args indices extra nonuniform' base in generated.
  match type of generated with
  | context [P.make_args_and_rec_calls ?kn ?mib ?s ?nuniform ?offset ?base ?original ?ctx ?old_positions] =>
    destruct (P.make_args_and_rec_calls kn mib s nuniform offset base original ctx old_positions)
      as [[fields positions]|] eqn:walk
  end; [|discriminate].
  match type of generated with
  | context [P.make_pred ?Γ ?position ?params ?indices ?node] =>
    destruct (P.make_pred Γ position params indices node) as [result|] eqn:applied
  end; [|discriminate].
  injection generated as <-.
  exists fields, positions. split; [exact walk|].
  exists result. split; [exact applied|reflexivity].
Qed.

(** Expose the generated method application for a selected case branch. *)
Lemma generated_case_branch_data kn u mib s i component uniform nonuniform nctors shared Γ out
    ci p branches k ctor br :
  let indices := P.get_indices u component in
  let depth := #|nonuniform| + #|indices| + 1 in
  let extra := #|mib.(ind_bodies)| + nctors in
  let fields := PCUICEnvironment.lift_context (S #|indices|) 0
    (PCUICEnvironment.lift_context extra #|nonuniform| (P.get_args u ctor).1) in
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  nth_error component.(ind_ctors) k = Some ctor -> nth_error branches k = Some br ->
  ∑ values result,
    (P.compute_args_fix kn mib #|context_arguments uniform 0| (fields ++ Γ)
      (context_arguments shared (#|fields| + depth)) (#|fields| + depth + #|shared|) (List.rev (mapi (fun
        j d => (j, d)) fields)) = Some values) ×
    (apply_rel (fields ++ Γ)
      (#|fields| + depth +
        (nctors - S (constructor_offset mib i + k)))
      (context_arguments nonuniform (#|fields| + S #|indices|) ++ values) = Some result) ×
    (br.(bcontext) = cstr_branch_context (mkInd kn i) mib ctor) ×
    (br.(bbody) = result.(annotated_value)).
Proof.
  intros indices depth extra fields generated shape ctor_at branch_at.
  unfold P.make_case in generated. fold indices depth extra in generated.
  match type of generated with
  | context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [pred_return|]
  end; [|discriminate].
  match type of generated with
  | context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [generated_branches|] eqn:branches_generated
  end; [|discriminate].
  match type of generated with
  | context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [case_result|]
  end; [|discriminate].
  injection generated as <-. cbn [annotated_value] in shape.
  injection shape as <- <- <-.
  destruct (sequence_options_spec _ _ branches_generated) as [_ branch_generated].
  specialize (branch_generated k). rw nth_error_mapi ctor_at branch_at in branch_generated.
  cbn [option_map] in branch_generated. fold fields in branch_generated.
  destruct (P.compute_args_fix kn mib #|context_arguments uniform 0| (fields ++ Γ)
    (context_arguments shared (#|fields| + depth)) (#|fields| + depth + #|shared|) (List.rev (mapi (fun j
      d => (j, d)) fields)))
    as [values|] eqn:computed; [|discriminate].
  fold (constructor_offset mib i) in branch_generated.
  destruct (apply_rel (fields ++ Γ)
    (#|fields| + depth +
      (nctors - S (constructor_offset mib i + k)))
    (context_arguments nonuniform (#|fields| + S #|indices|) ++ values))
    as [result|] eqn:applied; [|discriminate].
  injection branch_generated as <-.
  exists values, result. split; [reflexivity|].
  split; [exact applied|]. split; reflexivity.
Qed.

(** Decompose a lifted method type into its telescope and conclusion. *)
Lemma closed_method_lift_decompose ctx s result n :
  isApp result = true ->
  decompose_prod_decls (lift0 n (close_prods ctx s result).1)
    (close_prods ctx s result).2 =
    (lift_context n 0 ctx, lift n #|ctx| result, s).
Proof.
  intro application.
  pose proof (decompose_prod_decls_lift (close_prods ctx s result).1
    (close_prods ctx s result).2 n 0) as lifted.
  cbn [close_prods fst snd] in lifted.
  rw (decompose_closed_spine ctx s result application) in lifted.
  now rw Nat.add_0_r in lifted.
Qed.

(** Instantiate an application spine while cancelling its enclosing lift. *)
Local Lemma instantiate_lifted_spine values n Ξ position s args :
  subst0 values (lift n #|values|
    (mkApps (tRel (#|values| + position))
      (app_spine (lift_context #|values| 0 Ξ) (Sort.super s) (tSort s) args))) =
  mkApps (tRel (n + position))
    (app_spine (lift_context n 0 Ξ) (Sort.super s) (tSort s)
      (map (inst (subst_consn values (shiftk n))) args)).
Proof.
  rw subst_after_context_insertion inst_mkApps inst_app_spine inst_context_insert_cancel.
  cbn [inst].
  rw (subst_consn_ge (l := values) (i := #|values| + position) (σ := shiftk n) ltac:(lia)).
  replace (#|values| + position - #|values|) with position by lia. reflexivity.
Qed.

(** Identify the instantiated result of the generated motive application. *)
Lemma make_pred_result_instantiated kn u mib s uniform nonuniform Δ before i component
    params indices value result sub n :
  #|sub| = #|Δ| -> nth_error mib.(ind_bodies) i = Some component ->
  P.make_pred (Δ ++ before ++ P.make_pred_context kn u mib s uniform nonuniform ++ uniform)
    (#|Δ| + #|before| + (#|mib.(ind_bodies)| - S i)) params indices value = Some result ->
  subst0 sub (lift n #|sub| result.(annotated_value)) =
  mkApps (tRel (n + (#|before| + (#|mib.(ind_bodies)| - S i))))
    (app_spine (lift_context n 0
      (eliminator_argument_context kn u i component uniform nonuniform
        (#|before| + #|mib.(ind_bodies)|) nAnon))
      (Sort.super s) (tSort s)
      (map (inst (subst_consn sub (shiftk n))) (params ++ indices ++ [value]))).
Proof.
  intros size selected generated.
  pose proof (make_pred_spine kn u mib s uniform nonuniform (Δ ++ before)
    i component params indices value result selected) as spine.
  cbn beta zeta in spine. rw length_app -!app_assoc in spine.
  specialize (spine generated). rw spine.
  replace (#|Δ| + #|before| + (#|mib.(ind_bodies)| - S i)) with
    (#|sub| + (#|before| + (#|mib.(ind_bodies)| - S i))) by lia.
  replace (#|Δ| + #|before| + #|mib.(ind_bodies)|) with
    (#|sub| + (#|before| + #|mib.(ind_bodies)|)) by lia.
  rw -(eliminator_argument_context_lift kn u i component uniform nonuniform
    (#|before| + #|mib.(ind_bodies)|) nAnon #|sub|).
  apply instantiate_lifted_spine.
Qed.

(** Recover sorting of the body of a closed product telescope. *)
Lemma closed_products_body_sorting {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ ctx s body :
  wf Σ ->
  typing Σ Γ (it_mkProd_or_LetIn ctx s body) (tSort (it_sort_of_prod ctx s)) ->
  typing Σ (ctx ++ Γ) body (tSort s).
Proof.
  intro wfΣ. revert Γ. induction ctx using rev_ind; intros Γ typed; [exact typed|].
  rw it_mkProd_or_LetIn_app it_sort_of_prod_app in typed.
  destruct x as [na [value|] A sd];
    cbn [it_mkProd_or_LetIn it_sort_of_prod fold_left mkProd_or_LetIn sort_of_prod_or_LetIn
      decl_body decl_name decl_sort decl_type fst snd] in typed.
  - destruct (annotated_let_body typed) as [_ tail].
    specialize (IHctx _ tail). now rw -app_assoc.
  - pose proof (inversion_Prod_codom typed) as tail.
    specialize (IHctx _ tail). now rw -app_assoc.
Qed.

(** Preserve the body sorting when instantiating a closed product telescope. *)
Lemma instantiate_closed_product_body_sorting {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) base prefix ctx s body args sub :
  wf Σ -> wf_local Σ (prefix ++ base) ->
  typing Σ base (it_mkProd_or_LetIn ctx s body) (tSort (it_sort_of_prod ctx s)) ->
  ctx_inst (typing Σ) (prefix ++ base) args (List.rev (lift_context #|prefix| 0 ctx)) ->
  context_subst (lift_context #|prefix| 0 ctx) args sub ->
  typing Σ (prefix ++ base) (subst0 sub (lift #|prefix| #|ctx| body)) (tSort s).
Proof.
  intros wfΣ target source spine substituted.
  pose proof (closed_products_body_sorting Σ base ctx s body wfΣ source) as sorted.
  pose proof (weakening_typing (wfΣ := wfΣ) target sorted) as lifted.
  pose proof (ctx_inst_subslet (wfΣ := wfΣ) (typing_wf_local lifted) spine) as substitution.
  pose proof (context_subst_fun (ctx_inst_context_subst spine) substituted) as agrees.
  rw agrees in substitution.
  pose proof (PCUICSubstitution.substitution (wfΣ := wfΣ) (Δ := []) substitution lifted) as result.
  exact result.
Qed.

(** Type the application of a method selected from a closed telescope. *)
Lemma apply_rel_closed_method_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ position na ctx s body args out :
  wf Σ -> wf_local Σ Γ -> isApp body = true ->
  nth_error Γ position = Some (vass na (it_sort_of_prod ctx s) (it_mkProd_or_LetIn ctx s body)) ->
  ctx_inst (typing Σ) Γ args (List.rev (lift_context (S position) 0 ctx)) ->
  apply_rel Γ position args = Some out ->
  typing Σ Γ out.(annotated_value) out.(annotated_type).
Proof.
  intros wfΣ local application found spine made.
  pose proof (closed_method_lift_decompose ctx s body (S position) application) as decomposed.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) (type_Rel Σ Γ position _ local found))
    as [U sorted].
  cbn [decl_type vass] in sorted. rw lift_it_mkProd_or_LetIn Nat.add_0_r in sorted.
  eapply (apply_rel_typing Σ Γ position args
    (vass na (it_sort_of_prod ctx s) (it_mkProd_or_LetIn ctx s body))
    (lift_context (S position) 0 ctx) (lift (S position) #|ctx| body) s out (tSort U));
    try exact wfΣ; try exact local; try exact found; try exact decomposed;
    try exact sorted; try exact spine; try exact made.
  cbn [decl_type vass]. now rw lift_it_mkProd_or_LetIn Nat.add_0_r.
Qed.

(** Restrict the source projection after traversing the field tail. *)
Local Lemma branch_source_projection_after_field_tail fields nindices nparams insertion
    positions depth σ processed :
  processed < #|fields| ->
  (ren (field_renaming (0 :: map S positions) (S depth)) ∘s σ) ≐1
    branch_source_projection fields nindices nparams insertion (S processed) ->
  (ren (field_renaming positions depth) ∘s (shiftk 1 ∘s σ)) ≐1
    branch_source_projection fields nindices nparams insertion processed.
Proof.
  intros bound projected i.
  specialize (projected (S i)).
  unfold subst_compose, ren in projected |- *.
  rw field_renaming_add_field in projected. cbn [inst] in projected.
  change (σ (S (field_renaming positions depth i)) =
    branch_source_projection fields nindices nparams insertion processed i).
  rw projected. unfold branch_source_projection.
  repeat nat_compare_specs; try lia.
  all: try solve [f_equal; lia].
  all: try solve [f_equal; f_equal; lia].
Qed.

(** Instantiate the lifted field type using the branch source projection. *)
Local Lemma branch_source_lifted_field_instantiation fields nindices nparams insertion processed
    extra source_extra positions depth σ t :
  processed < #|fields| ->
  insertion + source_extra = #|fields| + nparams + S nindices + extra ->
  (ren (field_renaming (0 :: map S positions) (S depth)) ∘s σ) ≐1
    branch_source_projection fields nindices nparams insertion (S processed) ->
  inst σ (lift0 1 (P.relocate_fields positions depth (lift source_extra (nparams + processed) t))) =
  inst (unfold_local_definitions fields)
    (lift (#|fields| - processed) 0
      (lift (S nindices) processed (lift extra (nparams + processed) t))).
Proof.
  intros bound insertion_eq projected.
  rw lift0_inst inst_assoc.
  eapply branch_source_field_instantiation; [lia|exact insertion_eq|].
  exact (branch_source_projection_after_field_tail _ _ _ _ _ _ _ _ bound projected).
Qed.

(** Expose the recursive component recognized by hypothesis generation. *)
Local Lemma make_rec_call_hyp_recognized kn mib s nuniform Γ offset position ty sd hyp :
  P.make_rec_call_hyp kn mib s nuniform Γ offset position ty sd = Some (Some hyp) ->
  ∑ locals ind instance args r component,
    decompose_prod_decls ty sd = (locals, tInd ind instance args, r) ×
    eqb kn ind.(inductive_mind) = true ×
    nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component.
Proof.
  intro made. unfold P.make_rec_call_hyp in made.
  destruct (decompose_prod_decls ty sd) as [[locals head] r] eqn:decomposed.
  destruct head; try discriminate.
  match goal with H : context [eqb kn (inductive_mind ?ind)] |- _ =>
    destruct (eqb kn ind.(inductive_mind)) eqn:own; [|discriminate]
  end.
  match goal with H : context [nth_error mib.(ind_bodies) (inductive_ind ?ind)] |- _ =>
    destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected; [|discriminate]
  end.
  eexists locals, _, _, _, r, component. repeat split; eassumption.
Qed.

(** Expose the recursive component recognized by call generation. *)
Lemma make_rec_call_proof_recognized kn mib nuniform Γ shared_args offset position ty sd proof :
  P.make_rec_call_proof kn mib nuniform Γ shared_args offset position ty sd = Some (Some proof) ->
  ∑ locals ind instance args r component,
    decompose_prod_decls ty sd = (locals, tInd ind instance args, r) ×
    eqb kn ind.(inductive_mind) = true ×
    nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component.
Proof.
  intro made. unfold P.make_rec_call_proof in made.
  destruct (decompose_prod_decls ty sd) as [[locals head] r] eqn:decomposed.
  destruct head; try discriminate.
  match goal with H : context [eqb kn (inductive_mind ?ind)] |- _ =>
    destruct (eqb kn ind.(inductive_mind)) eqn:own; [|discriminate]
  end.
  match goal with H : context [nth_error mib.(ind_bodies) (inductive_ind ?ind)] |- _ =>
    destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected; [|discriminate]
  end.
  eexists locals, _, _, _, r, component. repeat split; eassumption.
Qed.

(** Compare instantiated arguments of a decomposed inductive head. *)
Lemma decomposed_inductive_inst_agreement σ τ ty ty' sd locals locals' ind ind' u u' args args' r r' :
  decompose_prod_decls ty sd = (locals, tInd ind u args, r) ->
  decompose_prod_decls ty' sd = (locals', tInd ind' u' args', r') ->
  inst σ ty = inst τ ty' -> (ind = ind') × (u = u').
Proof.
  intros decomposed decomposed' types.
  pose proof (decompose_prod_decls_inst_at_ind _ _ σ _ _ _ _ _ decomposed) as source.
  pose proof (decompose_prod_decls_inst_at_ind _ _ τ _ _ _ _ _ decomposed') as actual.
  rw types actual in source. injection source. intros. split; congruence.
Qed.

(** Type each recursive-call argument in the generated method application. *)
Local Lemma constructor_recursive_proof_callback {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    kn u mib s uniform nonuniform
    ctors types i component k ctor before after method_decl prefix d rest
    current positions args sub sourcehyp proof :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let ctx := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  let functions := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  let Γ := ctx ++ outer ++ functions in
  let nindices := #|P.get_indices u component| in
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  let raw := subst_instance u ctor.(cstr_args) in
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra
    #|nonuniform| raw) in
  let source_extra := #|mib.(ind_bodies)| + #|before| in
  let source_nonuniform := PCUICEnvironment.lift_context source_extra 0 nonuniform in
  let source_outer := before ++ preds ++ uniform in
  let insertion := S (#|fields| + #|ctx| + #|after|) in
  let target := map_decl (P.relocate_fields positions #|current|) d in
  wf Σ -> declared_minductive Σ kn mib ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib ->
  parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
  assumption_context uniform -> assumption_context outer -> wf_local Σ outer ->
  indices_without_lets mib = true ->
  recursive_instances_are_abstract kn mib ->
    consistent_instance_ext Σ mib.(ind_universes) u -> wf_sort Σ s ->
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform preds (P.constructors mib) 0 [] = Some ctors ->
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  nth_error mib.(ind_bodies) i = Some component -> nth_error component.(ind_ctors) k = Some ctor ->
  ctors = after ++ method_decl :: before ->
  List.rev (PCUICEnvironment.lift_context source_extra #|nonuniform| raw) = prefix ++ d :: rest ->
  d.(decl_body) = None ->
  #|positions| = #|prefix| -> Forall (fun p => p < #|current|) positions ->
  wf_local Σ (fields ++ Γ) ->
  typed_telescope_substitution Σ (fields ++ Γ) insertion
    ((target :: current) ++ source_nonuniform) args sub ->
  method_source_projection fields nindices #|nonuniform| insertion
    (0 :: map S positions) (S #|current|) sub (S #|prefix|) ->
  P.make_rec_call_hyp kn mib s (context_assumptions uniform)
    (target :: current ++ source_nonuniform ++ source_outer)
    (#|nonuniform| + #|before| + S #|current|) 0
    (lift0 1 target.(decl_type)) target.(decl_sort) = Some (Some sourcehyp) ->
  wf_local Σ (vass (mkBindAnn nAnon (relevance_of_sort s)) sourcehyp.2 sourcehyp.1 ::
    target :: current ++ source_nonuniform ++ source_outer) ->
  (∑ actual,
    nth_error fields (#|fields| - S #|prefix|) = Some actual ×
    P.make_rec_call_proof kn mib (context_assumptions uniform) (fields ++ Γ)
      (context_arguments outer (#|fields| + #|ctx|)) (#|fields| + #|ctx| + #|outer|) (#|fields| - S #|prefix|)
      (lift0 (S (#|fields| - S #|prefix|)) actual.(decl_type)) actual.(decl_sort) = Some (Some proof)) ->
  typing Σ (fields ++ Γ) proof (inst (sub ⋅n shiftk insertion) sourcehyp.1).
Proof.
  intros preds outer ctx functions Γ nindices extra raw fields source_extra source_nonuniform
    source_outer insertion target
    wfΣ declared formed source_parameter_lets uniform_assumptions outer_assumptions outer_local
      source_index_lets source_recursive_instances instance sorted split methods returns selected
      constructed methods_partition field_partition
    assumption count bounded local substituted projected source_generated source_local [actual
      [actual_found proof_generated]].
  pose proof (get_params_sep_partition _ _ _ _ _ split) as partition.
  destruct (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
    (count_uniform_parameters_bound _ _) split) as [uniform_count parameter_count].
  assert (ctx_count : #|ctx| = #|nonuniform| + S nindices).
  { unfold ctx. rw make_return_context_length. fold nindices. lia. }
  assert (functions_count : #|functions| = #|mib.(ind_bodies)|).
  { unfold functions. rw generated_fix_context_length length_map.
    exact (return_types_length _ _ _ _ _ _ _ _ returns). }
  assert (fields_count : #|fields| = #|raw|).
  { unfold fields. now rw !(lift_context_length _ _ _). }
  assert (nonuniform_count : #|source_nonuniform| = #|nonuniform|).
  { unfold source_nonuniform. exact (lift_context_length _ _ _). }
  assert (insertion_eq : insertion + source_extra = #|fields| + #|nonuniform| + S nindices + extra).
  { pose proof (f_equal (@length context_decl) methods_partition) as method_count.
    rw length_app in method_count. cbn [length] in method_count.
    unfold insertion, source_extra, extra. lia. }
  destruct (paired_constructor_field_lookup raw #|nonuniform| source_extra extra nindices
    prefix d rest field_partition) as [raw_bound [raw_decl [actual_decl [raw_found [source_eq
      [actual_decl_found actual_eq]]]]]].
  assert (processed_bound : #|prefix| < #|fields|) by lia.
  assert (actual_same : actual = actual_decl).
  { rw -fields_count in actual_decl_found. rw actual_found in actual_decl_found. now injection
    actual_decl_found. }
  rw -actual_same in actual_eq. clear actual_decl_found actual_same actual_decl.
  assert (sorts : target.(decl_sort) = actual.(decl_sort)).
  { unfold target. rw source_eq actual_eq. reflexivity. }
  assert (actual_assumption : actual.(decl_body) = None).
  { rw source_eq in assumption. cbn [map_decl decl_body] in assumption.
    rw actual_eq. cbn [map_decl decl_body].
    destruct raw_decl.(decl_body); [discriminate|reflexivity]. }
  set (σ := sub ⋅n shiftk insertion).
  set (τ := unfold_local_definitions fields).
  assert (field_types : inst σ (lift0 1 target.(decl_type)) =
      inst τ (lift0 (S (#|fields| - S #|prefix|)) actual.(decl_type))).
  { unfold target. cbn [map_decl decl_type]. rw source_eq. cbn [map_decl decl_type].
    unfold σ, τ. rw (branch_source_lifted_field_instantiation fields nindices #|nonuniform|
      insertion #|prefix| extra source_extra positions #|current| (sub ⋅n shiftk insertion)
      raw_decl.(decl_type) processed_bound insertion_eq projected).
    rw actual_eq. cbn [map_decl decl_type].
    replace (S (#|fields| - S #|prefix|)) with (#|fields| - #|prefix|) by lia. reflexivity. }
  assert (field_values : σ 0 = τ (#|fields| - S #|prefix|)).
  { pose proof (projected 0) as at_field.
    change (σ 0 = branch_source_projection fields nindices #|nonuniform| insertion (S #|prefix|) 0) in
      at_field.
    unfold branch_source_projection in at_field. cbn [Nat.ltb] in at_field.
    rw Nat.add_0_r in at_field. exact at_field. }
  destruct (make_rec_call_hyp_recognized _ _ _ _ _ _ _ _ _ _ source_generated)
    as [source_locals [source_ind [source_instance [source_args [source_sort [source_component
      [source_decomposed [source_own source_selected]]]]]]]].
  destruct (make_rec_call_proof_recognized _ _ _ _ _ _ _ _ _ _ proof_generated)
    as [actual_locals [actual_ind [actual_instance [actual_args [actual_sort [actual_component
      [actual_decomposed [actual_own actual_selected]]]]]]]].
  assert (actual_decomposed' : decompose_prod_decls
      (lift0 (S (#|fields| - S #|prefix|)) actual.(decl_type)) target.(decl_sort) =
      (actual_locals, tInd actual_ind actual_instance actual_args, actual_sort)).
  { now rw sorts. }
  destruct (decomposed_inductive_inst_agreement σ τ _ _ _ _ _ _ _ _ _ _ _ _ _
    source_decomposed actual_decomposed' field_types) as [same_ind same_instance].
  subst source_ind source_instance.
  destruct actual_ind as [actual_mind ri]. cbn [inductive_mind inductive_ind] in actual_own, actual_selected.
  apply eqb_eq in actual_own. subst actual_mind.
  destruct (constructor_actual_field_metadata Σ kn mib u i component k ctor extra #|nonuniform|
    nindices (#|fields| - S #|prefix|) actual wfΣ declared formed source_recursive_instances instance
      selected constructed actual_found actual_assumption)
    as [fixed_instance valid_arity].
  pose proof (recursive_field_checks_decompose Σ kn mib u
    (lift0 (S (#|fields| - S #|prefix|)) actual.(decl_type)) actual.(decl_sort)) as instance_shape.
  rw actual_decomposed in instance_shape.
  have checked_head := proj1 instance_shape fixed_instance.
  have same_instance := (proj1 checked_head) (eqb_refl kn).
  subst actual_instance.
  assert (trivial_arguments : All (fun a => trivial_parameter_lifts Σ a = true)
      (firstn (context_assumptions uniform) actual_args)).
  { rewrite uniform_count. eapply recursive_field_checks_ind;
      [eapply nth_error_Some_length; exact actual_selected|exact checked_head]. }
  set (actual_prefix := fields ++ ctx ++ ctors).
  assert (actual_context : actual_prefix ++ preds ++ uniform ++ functions = fields ++ Γ).
  { unfold actual_prefix, Γ, outer, body_outer. now rw -!app_assoc. }
  assert (actual_motives : component_arities mib (context_assumptions nonuniform)
      (fields ++ Γ) #|actual_prefix|).
  { rw -actual_context. replace #|actual_prefix| with (#|actual_prefix| + 0) by lia.
    apply component_arities_prefix. intros j body atj.
    eexists. split; [apply nth_error_app_left; exact (make_pred_context_nth _ _ _ _ _ _ _ _ atj)|].
    cbn [decl_type]. rw make_type_pred_arity. unfold P.get_indices. rw
      context_assumptions_subst_instance. lia. }
  assert (actual_found_full : nth_error (fields ++ Γ) (#|fields| - S #|prefix|) = Some actual).
  { apply nth_error_app_left. exact actual_found. }
  destruct (make_rec_call_hyp_of_proof kn mib s (context_assumptions uniform)
    (context_assumptions nonuniform) (fields ++ Γ) (context_arguments outer (#|fields| + #|ctx|))
      #|actual_prefix| (#|fields| + #|ctx| + #|outer|)
    (#|fields| - S #|prefix|) (lift0 (S (#|fields| - S #|prefix|)) actual.(decl_type))
    actual.(decl_sort) actual proof (local_block_arities _ _ _ wfΣ declared formed source_index_lets)
    ltac:(lia) actual_motives valid_arity actual_found_full
    ltac:(unfold lift0; now rw product_arity_lift) proof_generated) as [actualhyp actual_generated].
  assert (uniform_arguments : map annotation_skeleton (firstn (context_assumptions uniform) actual_args) =
      map annotation_skeleton (context_arguments uniform (#|actual_locals| + #|fields ++ ctx| + #|ctors|
        + #|preds|))).
  { pose proof (constructor_branch_recursive_uniform_arguments kn mib component ctor u uniform nonuniform
      extra nindices (#|fields| - S #|prefix|) actual actual_locals (mkInd kn ri) u actual_args actual_sort
      (nth_error_In _ _ selected) (nth_error_In _ _ constructed) partition uniform_count actual_found
      actual_assumption actual_decomposed) as agreement.
    specialize (agreement ltac:(apply/andP; split; [apply eqb_refl|apply Nat.ltb_lt; eapply
      nth_error_Some_length; exact actual_selected])).
    rw agreement. unfold preds. rw make_pred_context_length length_app ctx_count.
    fold raw. fold fields. unfold extra. do 2 f_equal. lia. }
  assert (proof_typed : typing Σ (fields ++ Γ) proof actualhyp.1).
  { pose proof (make_rec_call_proof_typing Σ kn u mib s uniform nonuniform ctors types
      (fields ++ ctx) (#|fields| - S #|prefix|) actual actual_locals ri actual_component actual_args
      actual_sort actualhyp proof) as recursive_typing.
    cbn beta zeta in recursive_typing. fold preds outer functions in recursive_typing.
    rw length_app -!app_assoc in recursive_typing.
    unfold actual_prefix in actual_generated. rw !length_app in actual_generated.
    rw length_app in uniform_arguments.
    rw Nat.add_assoc in actual_generated.
    unfold Γ, outer, body_outer in local, actual_found_full, actual_generated, proof_generated |- *.
    rw -!app_assoc in local, actual_found_full, actual_generated, proof_generated |- *.
    exact (recursive_typing wfΣ declared formed uniform_assumptions outer_assumptions outer_local
      instance sorted split returns actual_selected
      local actual_found_full actual_decomposed trivial_arguments uniform_arguments actual_generated proof_generated). }
  assert (sub_count : #|sub| = S #|current| + #|nonuniform|).
  { pose proof (context_subst_length substituted.2) as size.
    rw lift_context_length length_app in size. cbn [length] in size. lia. }
  set (source_prefix := target :: current ++ source_nonuniform ++ before).
  assert (source_context : source_prefix ++ preds ++ uniform = target :: current ++ source_nonuniform ++
    source_outer).
  { unfold source_prefix, source_outer. cbn [app]. now rw -!app_assoc. }
  assert (source_prefix_count : #|source_prefix| = #|nonuniform| + #|before| + S #|current|).
  { unfold source_prefix. cbn [length]. rw !length_app nonuniform_count. lia. }
  assert (source_prefix_sub_count : #|source_prefix| = #|sub| + #|before|) by lia.
  assert (actual_prefix_count : #|actual_prefix| = insertion + #|before|).
  { pose proof (f_equal (@length context_decl) methods_partition) as method_count.
    rw length_app in method_count. cbn [length] in method_count.
    unfold actual_prefix, insertion. rw !length_app. lia. }
  assert (hypotheses : inst σ sourcehyp.1 = inst τ actualhyp.1).
  { eapply (recursive_hypothesis_insertion_agreement kn u mib s uniform nonuniform
      source_prefix actual_prefix (uniform ++ functions) sub fields insertion #|before| 0 (#|fields| - S
        #|prefix|)
      target actual source_locals actual_locals ri actual_component source_args actual_args
      source_sort actual_sort sourcehyp actualhyp).
    - exact actual_selected.
    - rw source_context. reflexivity.
    - rw actual_context. exact actual_found_full.
    - exact sorts.
    - exact source_decomposed.
    - exact actual_decomposed.
    - exact field_types.
    - exact field_values.
    - exact source_prefix_sub_count.
    - exact actual_prefix_count.
    - unfold actual_prefix. rw !length_app. lia.
    - rw source_context source_prefix_count. exact source_generated.
    - rw actual_context. exact actual_generated. }
  rw hypotheses. exact (typing_at_unfolded_local_type Σ Γ fields proof actualhyp.1 wfΣ proof_typed).
Qed.

(** The complete substitution also records where each original source field
    appears after inserting induction hypotheses into the method telescope. *)
Lemma compute_args_fix_substitution {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    kn u mib s uniform nonuniform
    ctors types i component k ctor values before after method_decl method_fields final_positions :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let ctx := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  let functions := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  let Γ := ctx ++ outer ++ functions in
  let nindices := #|P.get_indices u component| in
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  let fields := PCUICEnvironment.lift_context (S nindices) 0
    (PCUICEnvironment.lift_context extra #|nonuniform| (subst_instance u ctor.(cstr_args))) in
  let source_extra := #|mib.(ind_bodies)| + #|before| in
  let source_nonuniform := PCUICEnvironment.lift_context source_extra 0 nonuniform in
  let source_base := source_nonuniform ++ before ++ preds ++ uniform in
  let insertion := S (#|fields| + #|ctx| + #|after|) in
  wf Σ -> declared_minductive Σ kn mib ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib ->
  parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
  assumption_context uniform -> assumption_context outer -> wf_local Σ outer ->
  indices_without_lets mib = true ->
  recursive_instances_are_abstract kn mib ->
    consistent_instance_ext Σ mib.(ind_universes) u -> wf_sort Σ s ->
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform preds (P.constructors mib) 0 [] = Some ctors ->
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  nth_error mib.(ind_bodies) i = Some component -> nth_error component.(ind_ctors) k = Some ctor ->
  ctors = after ++ method_decl :: before ->
  P.make_args_and_rec_calls kn mib s (context_assumptions uniform)
    (#|nonuniform| + #|before|) source_base
    (List.rev (PCUICEnvironment.lift_context source_extra #|nonuniform| (subst_instance u ctor.(cstr_args))))
    [] [] = Some (method_fields, final_positions) ->
  wf_local Σ (method_fields ++ source_base) ->
  wf_local Σ (fields ++ Γ) ->
  P.compute_args_fix kn mib (context_assumptions uniform) (fields ++ Γ)
    (context_arguments outer (#|fields| + #|ctx|)) (#|fields| + #|ctx| + #|outer|) (List.rev (mapi (fun j
      d => (j, d)) fields)) = Some values ->
  ∑ sub,
    typed_telescope_substitution Σ (fields ++ Γ) insertion
      (method_fields ++ source_nonuniform)
      (context_arguments nonuniform (#|fields| + S nindices) ++ values) sub ×
    ((ren (field_renaming final_positions #|method_fields|) ∘s (sub ⋅n shiftk insertion)) ≐1
      branch_source_projection fields nindices #|nonuniform| insertion #|fields|).
Proof.
  intros preds outer ctx functions Γ nindices extra fields source_extra source_nonuniform source_base
    insertion
    wfΣ declared formed source_parameter_lets uniform_assumptions outer_assumptions outer_local
      source_index_lets source_recursive_instances instance sorted split methods returns selected
      ctorselected Cpartition
    source_generated source_wf local generated.
  set (raw := subst_instance u ctor.(cstr_args)) in *.
  set (original := List.rev (PCUICEnvironment.lift_context source_extra #|nonuniform| raw)).
  set (entries := List.rev (mapi (fun j d => (j,d)) fields)).
  destruct (compute_args_fix_trace kn mib (context_assumptions uniform) (fields ++ Γ)
    (context_arguments outer (#|fields| + #|ctx|)) (#|fields| + #|ctx| + #|outer|) entries values
      generated) as [calls [trace values_eq]].
  pose proof (constructor_source_trace_matching kn mib (context_assumptions uniform) (fields ++ Γ)
    (context_arguments outer (#|fields| + #|ctx|)) (#|fields| + #|ctx| + #|outer|) raw #|nonuniform|
      source_extra extra nindices calls trace) as matched.
  pose proof (instantiated_field_arguments_trace kn
    (fun q => inst (unfold_local_definitions fields) (tRel (#|fields| - S q)))
    (trace_hypothesis calls) 0 original entries calls matched) as arguments_eq.
  assert (original_count : #|original| = #|fields|).
  { unfold original, fields. now rw List.length_rev !(lift_context_length _ _ _). }
  assert (nonuniform_count : #|source_nonuniform| = #|nonuniform|).
  { unfold source_nonuniform. apply (lift_context_length _ _ _). }
  assert (functions_count : #|functions| = #|mib.(ind_bodies)|).
  { unfold functions. rw generated_fix_context_length length_map. exact (return_types_length _ _ _ _ _ _
    _ _ returns). }
  assert (insertion_eq : insertion + source_extra =
      #|fields| + #|nonuniform| + S nindices + extra).
  { unfold insertion, source_extra, extra. unfold ctx.
    rw make_return_context_length Cpartition length_app. cbn [length].
    unfold nindices. lia. }
  assert (nonuniform_assumptions : assumption_context nonuniform).
  { apply assumption_context_of_boolean.
    exact (proj1 (get_params_sep_shape _ _ _ _ _ (local_parameter_count formed)
      (FixpointWellformed.parameters_without_lets_weaken _ _ source_parameter_lets) split)). }
  set (initial_args := context_arguments nonuniform (#|fields| + S nindices)).
  set (initial_sub := List.rev initial_args).
  assert (initial_typed : typed_telescope_substitution Σ (fields ++ Γ) insertion source_nonuniform
      initial_args initial_sub).
  { unfold Γ, ctx.
    exact (initial_return_parameter_substitution Σ (outer ++ functions) fields kn u i component
      uniform nonuniform extra insertion source_extra wfΣ nonuniform_assumptions local ltac:(lia)). }
  assert (initial_projected : method_source_projection fields nindices #|source_nonuniform| insertion
      [] 0 initial_sub 0).
  { rw nonuniform_count. exact (method_source_projection_initial fields nindices insertion
      nonuniform nonuniform_assumptions). }
  set (source_outer := before ++ preds ++ uniform).
  assert (source_base_eq : source_base = source_nonuniform ++ source_outer) by reflexivity.
  assert (field_typed : forall prefix d rest current positions args sub,
    original = prefix ++ d :: rest ->
    #|positions| = #|prefix| -> Forall (fun p => p < #|current|) positions ->
    typed_telescope_substitution Σ (fields ++ Γ) insertion (current ++ source_nonuniform) args sub ->
    method_source_projection fields nindices #|source_nonuniform| insertion positions #|current| sub
      #|prefix| ->
    wf_local Σ (current ++ source_nonuniform ++ source_outer) ->
    d.(decl_body) = None ->
    typing Σ (fields ++ Γ)
      (inst (unfold_local_definitions fields) (tRel (#|fields| - S #|prefix|)))
      (inst (sub ⋅n shiftk insertion) (P.relocate_fields positions #|current| d.(decl_type)))).
  { intros prefix d rest current positions args sub partition count bounded typed projected current_wf body.
    rw nonuniform_count in projected.
    exact (branch_field_callback Σ Γ raw #|nonuniform| source_extra extra nindices insertion
      prefix d rest positions #|current| (sub ⋅n shiftk insertion) wfΣ partition local insertion_eq
        projected). }
  assert (field_definition : forall prefix d rest current positions args sub b,
    original = prefix ++ d :: rest ->
    #|positions| = #|prefix| -> Forall (fun p => p < #|current|) positions ->
    typed_telescope_substitution Σ (fields ++ Γ) insertion (current ++ source_nonuniform) args sub ->
    method_source_projection fields nindices #|source_nonuniform| insertion positions #|current| sub
      #|prefix| ->
    d.(decl_body) = Some b ->
    inst (sub ⋅n shiftk insertion) (P.relocate_fields positions #|current| b) =
      inst (unfold_local_definitions fields) (tRel (#|fields| - S #|prefix|))).
  { intros prefix d rest current positions args sub b partition count bounded typed projected body.
    rw nonuniform_count in projected.
    exact (branch_definition_callback raw #|nonuniform| source_extra extra nindices insertion
      prefix d rest positions #|current| (sub ⋅n shiftk insertion) b partition insertion_eq projected body). }
  assert (hypothesis_typed : forall prefix d rest current positions args sub hyp,
    let target := map_decl (P.relocate_fields positions #|current|) d in
    original = prefix ++ d :: rest -> d.(decl_body) = None ->
    #|positions| = #|prefix| -> Forall (fun p => p < #|current|) positions ->
    typed_telescope_substitution Σ (fields ++ Γ) insertion ((target :: current) ++ source_nonuniform)
      args sub ->
    method_source_projection fields nindices #|source_nonuniform| insertion
      (0 :: map S positions) (S #|current|) sub (S #|prefix|) ->
    P.make_rec_call_hyp kn mib s (context_assumptions uniform)
      (target :: current ++ source_nonuniform ++ source_outer)
      (#|nonuniform| + #|before| + S #|current|) 0 (lift0 1 target.(decl_type)) target.(decl_sort) = Some
        (Some hyp) ->
    wf_local Σ (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 ::
      target :: current ++ source_nonuniform ++ source_outer) ->
    typing Σ (fields ++ Γ) (trace_hypothesis calls #|prefix|) (inst (sub ⋅n shiftk insertion) hyp.1)).
  { intros prefix d rest current positions args sub hyp target partition body count bounded typed
    projected made source_hyp_wf.
    pose proof (relocated_rec_call_hyp_presence kn mib s (context_assumptions uniform)
      (target :: current ++ source_nonuniform ++ source_outer)
      (#|nonuniform| + #|before| + S #|current|) 0 d positions #|current| (Some hyp) body made) as recursive.
    cbn in recursive. symmetry in recursive.
    pose proof (constructor_source_trace_recursive_call kn mib (context_assumptions uniform) (fields ++ Γ)
      (context_arguments outer (#|fields| + #|ctx|)) (#|fields| + #|ctx| + #|outer|) raw #|nonuniform|
        source_extra extra nindices calls prefix d rest trace
      partition body recursive) as actual_call.
    rw nonuniform_count in projected.
    exact (constructor_recursive_proof_callback Σ kn u mib s uniform nonuniform
      ctors types i component
      k ctor before after method_decl prefix d rest current positions args sub hyp
      (trace_hypothesis calls #|prefix|) wfΣ declared formed source_parameter_lets uniform_assumptions
        outer_assumptions outer_local source_index_lets source_recursive_instances instance sorted split
        methods returns selected
      ctorselected Cpartition partition body count bounded local typed projected made source_hyp_wf
        actual_call). }
  assert (presence : forall d current positions result,
    d.(decl_body) = None ->
    let target := map_decl (P.relocate_fields positions #|current|) d in
    P.make_rec_call_hyp kn mib s (context_assumptions uniform)
      (target :: current ++ source_nonuniform ++ source_outer)
      (#|nonuniform| + #|before| + S #|current|) 0 (lift0 1 target.(decl_type)) target.(decl_sort) = Some
        result ->
    match result with Some _ => recursive_field kn d = 1 | None => recursive_field kn d = 0 end).
  { intros d current positions result body target made.
    pose proof (relocated_rec_call_hyp_presence kn mib s (context_assumptions uniform)
      (target :: current ++ source_nonuniform ++ source_outer)
      (#|nonuniform| + #|before| + S #|current|) 0 d positions #|current| result body made) as flag.
    destruct result; symmetry; exact flag. }
  rw source_base_eq in source_generated, source_wf.
  destruct (make_args_and_rec_calls_typed_substitution Σ kn mib s (context_assumptions uniform)
    (#|nonuniform| + #|before|) source_nonuniform source_outer (fields ++ Γ) insertion original fields
      nindices
    (fun q => inst (unfold_local_definitions fields) (tRel (#|fields| - S q))) (trace_hypothesis calls)
    original_count ltac:(intros q bound; reflexivity) field_typed field_definition hypothesis_typed presence
    original [] [] [] initial_args initial_sub method_fields final_positions eq_refl eq_refl
    ltac:(constructor) initial_typed initial_projected source_generated source_wf)
    as [sub [typed projected]].
  exists sub. split; [|now rw nonuniform_count in projected].
  change (typed_telescope_substitution Σ (fields ++ Γ) insertion (method_fields ++ source_nonuniform)
    (initial_args ++ values) sub).
  rw values_eq -arguments_eq. exact typed.
Qed.

End MethodApplications.

(** * Relating declaration contexts and generated branch contexts *)

(** ** 6.9. Relating branch contexts *)
Module Export BranchContexts.
(** Relating working constructor contexts to case branch contexts. *)

(** Collect the method and motive binders between local arguments and uniform parameters. *)
Definition body_case_extra kn u mib s uniform nonuniform ctors :=
  ctors ++ P.make_pred_context kn u mib s uniform nonuniform.

(** Build the scrutinee and lifted index portion of the case context. *)
Definition body_case_prefix kn u mib (s : sort) uniform nonuniform (ctors : context) i component :=
  let indices := P.get_indices u component in
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  vass (mkBindAnn (nNamed "x") component.(ind_relevance))
    (subst_instance_sort u component.(ind_sort))
    (P.make_ind kn u i uniform nonuniform indices extra) ::
      PCUICEnvironment.lift_context extra #|nonuniform| indices.

(** Identify the shared context surrounding the generated case. *)
Lemma body_case_context_frame {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn u mib s uniform nonuniform ctors i component :
  let E := body_case_extra kn u mib s uniform nonuniform ctors in
  let prefix := body_case_prefix kn u mib s uniform nonuniform ctors i component in
  let Γ := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) ++
    body_outer kn u mib s uniform nonuniform ctors in
  wf_local Σ Γ ->
  (#|E| = #|mib.(ind_bodies)| + #|ctors|) ×
  (#|prefix| = S #|P.get_indices u component|) ×
  (Γ = prefix ++ lift_context #|E| 0 nonuniform ++ E ++ uniform) ×
  wf_local Σ (E ++ uniform).
Proof.
  intros E prefix Γ local.
  assert (extra_count : #|E| = #|mib.(ind_bodies)| + #|ctors|).
  { unfold E, body_case_extra. rw length_app make_pred_context_length. lia. }
  split; [exact extra_count|]. split.
  - unfold prefix, body_case_prefix. cbn [length].
    now rw (lift_context_length _ _ _).
  - split.
    + rw extra_count. unfold Γ, body_outer, E, body_case_extra,
        prefix, body_case_prefix, P.make_return_context.
      cbn [app]. now rw -!app_assoc.
    + unfold E, body_case_extra. rw -!app_assoc.
      exact (All_local_env_app_inv local).1.
Qed.

(** A closed ambient context may be weakened by the mutual fixpoint context at its outer end. *)
Lemma branch_context_append {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ B fields F :
  wf Σ -> wf_local Σ Γ -> wf_local Σ F ->
  wf_local Σ (B ++ Γ) -> wf_local Σ (fields ++ Γ) ->
  conv_ctx_rel (Σ := Σ) Γ B fields ->
  wf_local Σ (B ++ Γ ++ F) × wf_local Σ (fields ++ Γ ++ F) ×
  conv_ctx_rel (Σ := Σ) (Γ ++ F) B fields.
Proof.
  intros wfΣ local functions left right related.
  assert (weaken_local : forall Δ, wf_local Σ Δ -> wf_local Σ (Δ ++ F)).
  { intros Δ w. pose proof (weakening_wf_local (wfΣ := wfΣ) (Γ := [])
      (Γ' := Δ) (Γ'' := F)) as weakened.
    unfold app_context in weakened. rw !app_nil_r in weakened.
    specialize (weakened w functions).
    now rw (closed_ctx_lift _ _ _ (closed_wf_local wfΣ w)) in weakened. }
  split; [rw app_assoc; now apply weaken_local|].
  split; [rw app_assoc; now apply weaken_local|].
  pose proof (conv_ctx_rel_insert Σ [] Γ B fields F wfΣ) as inserted.
  rw !app_nil_r in inserted. specialize (inserted local left right functions related).
  pose proof (closed_wf_local wfΣ left) as closed_left.
  pose proof (closed_wf_local wfΣ right) as closed_right.
  change (closedn_ctx 0 (Γ ,,, B) = true) in closed_left.
  change (closedn_ctx 0 (Γ ,,, fields) = true) in closed_right.
  rewrite (closedn_ctx_app 0 Γ B) in closed_left. rewrite (closedn_ctx_app 0 Γ fields) in closed_right.
  apply andb_true_iff in closed_left, closed_right. destruct closed_left as [_ closed_left], closed_right
    as [_ closed_right].
  rw (closed_ctx_lift _ _ _ (closed_wf_local wfΣ local))
     (closed_ctx_lift _ _ _ closed_left) (closed_ctx_lift _ _ _ closed_right) in inserted.
  exact inserted.
Qed.

(** Type a motive applied to the canonical inductive value at a context suffix. *)
Lemma make_pred_inductive_value_at_suffix {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn u mib s uniform nonuniform
    prefix suffix i component params indices value out :
  let preds := P.make_pred_context kn u mib s uniform nonuniform in
  let Γ := prefix ++ preds ++ suffix in
  let extra := #|prefix| + #|mib.(ind_bodies)| in
  wf Σ -> declared_minductive Σ kn mib -> nth_error mib.(ind_bodies) i = Some component ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  assumption_context uniform ->
  typing Σ Γ value
    (tInd (mkInd kn i) u (context_arguments uniform extra ++ params ++ indices)) ->
  P.make_pred Γ (#|prefix| + (#|mib.(ind_bodies)| - S i)) params indices value = Some out ->
  typing Σ Γ out.(annotated_value) (tSort s).
Proof.
  intros preds Γ extra wfΣ declared selected partition assumptions typed generated.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [r sorted].
  destruct (inversion_tInd sorted) as [mib' [component' [local [declared' [instance spine]]]]].
  assert (same : mib' = mib /\ component' = component).
  { assert (chosen : declared_inductive Σ (mkInd kn i) mib component)
      by (split; [exact declared|exact selected]).
    pose proof declared' as other.
    unshelve eapply declared_inductive_to_gen in chosen; tea.
    unshelve eapply declared_inductive_to_gen in other; tea.
    exact (declared_inductive_inj chosen other). }
  destruct same as [-> ->].
  pose proof (conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) (u := u)
    localenv_nil declared' instance).1 as telescope.
  rw app_context_nil_l
    (ind_telescope_parameter_partition mib component u uniform nonuniform partition) in telescope.
  rw (ind_telescope_parameter_partition mib component u uniform nonuniform partition) in spine.
  have scoped := closed_wf_local wfΣ telescope.
  rw closedn_ctx_app in scoped. move/andP: scoped => [uniform_closed indices_closed].
  set (args := context_arguments uniform extra ++ params ++ indices) in *.
  have uniform_args : firstn (context_assumptions uniform) args = context_arguments uniform extra.
  { unfold args. rw -(context_arguments_length uniform extra) firstn_app firstn_all Nat.sub_diag.
    cbn [firstn]. now rw app_nil_r. }
  pose proof (inductive_spine_complete_assumptions Σ Γ kn u i component uniform nonuniform
    extra args value nAnon uniform_closed indices_closed assumptions uniform_args spine typed) as full.
  unfold args in full. rw -(context_arguments_length uniform extra) skipn_app skipn_all Nat.sub_diag in full.
  cbn [skipn app] in full. rw -app_assoc in full.
  exact (apply_motive_typing_in_context Σ kn u mib s uniform nonuniform prefix suffix i component
    _ out wfΣ selected local full generated).
Qed.

(** Append declarations outside a closed typing derivation. *)
Lemma typing_append_closed {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ F t T :
  wf Σ -> wf_local Σ F -> typing Σ Γ t T -> typing Σ (Γ ++ F) t T.
Proof.
  intros wfΣ wfF typed.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := []) (Γ' := Γ) (Γ'' := F) (t := t) (T := T)) as weaken.
  unfold app_context in weaken. rw !app_nil_r in weaken.
  specialize (weaken wfF typed).
  rw (closed_ctx_lift _ _ _ (closed_wf_local wfΣ (typing_wf_local typed)))
    (lift_closed _ _ _ (subject_closed (wfΣ := wfΣ) typed))
    (lift_closed _ _ _ (type_closed (wfΣ := wfΣ) typed)) in weaken.
  exact weaken.
Qed.

(** Generated recursive function declarations contain no local definitions. *)
Lemma generated_functions_are_assumptions s types : assumption_context (generated_fix_context s types).
Proof.
  apply assumption_context_of_boolean. unfold generated_fix_context. rw assumption_context_rev.
  unfold mapi. generalize 0 at 2. induction types as [|ty types ih]; intro start; cbn; auto.
Qed.

(** Unfold definitions across an appended block of assumptions. *)
Lemma unfold_append_assumptions near F :
  assumption_context F -> unfold_local_definitions (near ++ F) ≐1 unfold_local_definitions near.
Proof.
  intro assumptions. induction near as [|[na [b|] A s] near ih].
  - exact (unfold_assumptions_identity _ assumptions).
  - intros [|j]; cbn [app unfold_local_definitions decl_body].
    + now rw (inst_ext _ _ ih b).
    + now rw ih.
  - intros [|j]; cbn [app unfold_local_definitions decl_body]; [reflexivity|].
    now rw ih.
Qed.

(** Instantiated constructor indices are closed at the declared context depth. *)
Lemma constructor_indices_closed_instantiated {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn i k mib component ctor u uniform nonuniform :
  wf Σ -> declared_constructor Σ (mkInd kn i,k) mib component ctor ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  All (fun t => closedn (#|subst_instance u ctor.(cstr_args)| + #|nonuniform ++ uniform|) t)
    (subst_instance u ctor.(cstr_indices)).
Proof.
  intros wfΣ declared partition.
  pose proof (f_equal (@length context_decl) partition) as parameter_count.
  rw subst_instance_length in parameter_count.
  rw subst_instance_length.
  replace (#|ctor.(cstr_args)| + #|nonuniform ++ uniform|) with
    (#|mib.(ind_params)| + #|ctor.(cstr_args)|) by lia.
  change (All (fun t => closedn (#|mib.(ind_params)| + #|ctor.(cstr_args)|) t)
    (map (subst_instance u) ctor.(cstr_indices))).
  apply All_map.
  pose proof (forallb_All _ _ (declared_constructor_closed_indices (wfΣ := wfΣ) declared)) as closed.
  eapply All_impl; [exact closed|]. intros t closedt.
  now rw closedn_subst_instance.
Qed.

(** The parameter prefix of an inductive application instantiates its parameter context. *)
Lemma inductive_arguments_parameters {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ ind mib component u params indices :
  wf Σ -> declared_inductive Σ ind mib component ->
  #|params| = mib.(ind_npars) ->
  ctx_inst (typing Σ) Γ (params ++ indices)
    (List.rev (ind_telescope mib component u)) ->
  ctx_inst (typing Σ) Γ params (List.rev (subst_instance u mib.(ind_params))).
Proof.
  intros wfΣ declared count arguments.
  unfold ind_telescope in arguments. rw subst_instance_app_ctx /app_context rev_app_distr in arguments.
  destruct (ctx_inst_app_inv arguments) as [parameters _].
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive declared).1) in parameters.
  rw (firstn_app_left _ params indices (eq_sym count)) in parameters.
  exact parameters.
Qed.

(** Identify the canonical predicate arguments for a constructor. *)
Lemma canonical_constructor_predicate_spine {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ ind mib component k ctor p br :
  let Δ := case_predicate_context ind mib component p in
  let B := case_branch_context ind mib p (forget_types br.(bcontext)) ctor in
  let nargs := #|ctor.(cstr_args)| in
  let indices := map (subst (List.rev p.(pparams)) nargs)
      (map (expand_lets_k (subst_instance p.(puinst) mib.(ind_params)) nargs)
        (map (subst_instance p.(puinst)) ctor.(cstr_indices))) in
  let node := tConstruct ind k p.(puinst)
    (map (lift0 nargs) p.(pparams) ++ to_extended_list ctor.(cstr_args)) in
  wf Σ -> wf_local Σ Γ -> declared_constructor Σ (ind,k) mib component ctor ->
  consistent_instance_ext Σ mib.(ind_universes) p.(puinst) ->
  wf_predicate mib component p ->
  p.(pcontext) = ind_predicate_context ind mib component ->
  br.(bcontext) = cstr_branch_context ind mib ctor ->
  ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) mib.(ind_params))) ->
  wf_local Σ (Δ ++ Γ) ->
  typing Σ (B ++ Γ) node (tInd ind p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices)) ×
  ctx_inst (typing Σ) (B ++ Γ) (indices ++ [node])
    (List.rev (lift_context nargs 0 Δ)).
Proof.
  intros Δ B nargs indices node wfΣ local declared instance pred cache branch parameters predicate_local.
  assert (branch_shape : B = inst_case_context p.(pparams) p.(puinst)
      (cstr_branch_context ind mib ctor)).
  { unfold B. assert (names : eq_context_upto_names br.(bcontext)
      (cstr_branch_context ind mib ctor)) by (rw branch; reflexivity).
    rw (case_branch_context_eq names). unfold PCUICCases.inst_case_branch_context. now rw branch. }
  pose proof (declared_observer_constructor_with_lets (wfΣ := wfΣ)
    local declared instance parameters) as typed.
  rw -branch_shape in typed. fold nargs indices node in typed.
  split; [exact typed|].
  set (q := mk_predicate (map (lift0 nargs) p.(pparams)) indices p.(psort)
    p.(puinst) p.(pcontext) p.(preturn)).
  assert (qcache : eq_context_upto_names q.(pcontext) (ind_predicate_context ind mib component)).
  { unfold q. cbn [pcontext]. rw cache. reflexivity. }
  assert (pcache : eq_context_upto_names p.(pcontext) (ind_predicate_context ind mib component)).
  { rw cache. reflexivity. }
  assert (closed_cache : closedn_ctx #|p.(pparams)| (ind_predicate_context ind mib component)).
  { rw (proj1 pred) -(onNpars (on_declared_inductive (proj1 declared)).1).
    apply (PCUICClosed.closed_ind_predicate_context (Σ := Σ.1) (proj1 declared)).
    exact (declared_minductive_closed (wfΣ := wfΣ) (proj1 (proj1 declared))). }
  assert (predicate_shape : case_predicate_context ind mib component q = lift_context nargs 0 Δ).
  { rw (case_predicate_context_eq qcache). unfold Δ.
    rw (case_predicate_context_eq pcache).
    unfold PCUICCases.inst_case_predicate_context.
    cbn [q pparams puinst pcontext]. rw cache.
    symmetry. exact (observer_lift_inst_case_context nargs _ _ _ closed_cache). }
  assert (branch_local : wf_local Σ (B ++ Γ)) by exact (typing_wf_local typed).
  assert (qpred : wf_predicate mib component q).
  { destruct pred as [count names]. split; [now rw length_map|exact names]. }
  assert (q_local : wf_local Σ (case_predicate_context ind mib component q ++ B ++ Γ)).
  { rw predicate_shape.
    assert (count : #|B| = nargs).
    { rw branch_shape inst_case_context_length cstr_branch_context_length. reflexivity. }
    exact (weakening_wf_local_eq (wfΣ := wfΣ) (n := nargs)
      predicate_local branch_local (eq_sym count)). }
  pose proof (declared_observer_inductive_walk (wfΣ := wfΣ) (proj1 declared) typed) as arguments.
  pose proof (predicate_ctx_inst (wfΣ := wfΣ)
    (ci := {| ci_ind := ind; ci_npar := mib.(ind_npars); ci_relevance := Relevant |})
    (p := q) branch_local (proj1 declared) qpred instance q_local qcache arguments typed) as spine.
  now rw predicate_shape in spine.
Qed.

(** Relate the generated branch context to the declared constructor context. *)
Lemma generated_branch_context_conversion {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn mib i component k ctor u
    uniform nonuniform extra prefix p br :
  wf Σ -> declared_constructor Σ (mkInd kn i,k) mib component ctor ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform ->
  wf_local Σ (extra ++ uniform) ->
  wf_local Σ (prefix ++ lift_context #|extra| 0 nonuniform ++ extra ++ uniform) ->
  br.(bcontext) = cstr_branch_context (mkInd kn i) mib ctor ->
  p.(puinst) = u ->
  p.(pparams) = context_arguments uniform (#|extra| + #|prefix| + #|nonuniform|) ++
    context_arguments nonuniform #|prefix| ->
  let Γ := prefix ++ lift_context #|extra| 0 nonuniform ++ extra ++ uniform in
  let working := lift_context #|prefix| 0
    (lift_context #|extra| #|nonuniform| (subst_instance u ctor.(cstr_args))) in
  let canonical := case_branch_context (mkInd kn i) mib p (forget_types br.(bcontext)) ctor in
  wf_local Σ (canonical ++ Γ) × wf_local Σ (working ++ Γ) ×
    conv_ctx_rel (Σ := Σ) Γ canonical working.
Proof.
  intros wfΣ declared instance partition extra_local ambient cache universe parameters Γ working canonical.
  assert (source : wf_local Σ (subst_instance u ctor.(cstr_args) ++ nonuniform ++ uniform)).
  { pose proof (conv_boundary_cstr_telescope (wfΣ := wfΣ) localenv_nil declared instance) as local.
    rw app_context_nil_l in local.
    unfold cstr_telescope, app_context in local.
    now rw partition in local. }
  destruct (instantiated_declaration_split_conversion Σ mib u ctor.(cstr_args)
    uniform nonuniform extra prefix wfΣ partition source extra_local ambient)
    as [canonical_local related].
  assert (canonical_shape : canonical = inst_case_context
    (context_arguments uniform (#|extra| + #|prefix| + #|nonuniform|) ++
      context_arguments nonuniform #|prefix|) u
    (expand_lets_ctx mib.(ind_params) ctor.(cstr_args))).
  { unfold canonical.
    assert (cached : eq_context_upto_names br.(bcontext)
      (cstr_branch_context (mkInd kn i) mib ctor)) by (rw cache; reflexivity).
    rw (case_branch_context_eq cached). unfold PCUICCases.inst_case_branch_context.
    now rw cache universe parameters. }
  rw canonical_shape. split; [exact canonical_local|]. split; [|exact related].
  pose proof (constructor_fields_source_wf Σ kn i k mib component ctor u uniform nonuniform extra
    wfΣ declared instance partition extra_local) as fields_local.

  unfold working, Γ. eapply weakening_wf_local; [exact fields_local|exact ambient].
Qed.

(** Reduce an annotated lambda telescope applied to its assumption arguments. *)
Local Lemma annotated_beta_assumption_telescope {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ args t s :
  wf Σ -> assumption_context Δ ->
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  typing Σ (Δ ++ Γ) t (tSort s) ->
  convSpec0 typing Σ Γ
    (mkApps (it_mkLambda_or_LetIn Δ (tSort s) (Sort.super s) t)
      (app_spine Δ (Sort.super s) (tSort s) args))
    (subst0 (List.rev args) t) (tSort s).
Proof.
  intros wfΣ assumptions arguments typed.
  assert (sort_typed : typing Σ (Δ ++ Γ) (tSort s) (tSort (Sort.super s))).
  { apply type_Sort; [exact (typing_wf_local typed)|exact (typing_wf_sort wfΣ typed)]. }
  destruct (annotated_beta_telescope (wfΣ := wfΣ) arguments typed sort_typed)
    as [sub [made beta]].
  apply make_context_subst_spec in made. rw List.rev_involutive in made.
  assert (canonical : context_subst Δ args (List.rev args)).
  { apply context_subst_assumption_context; [exact assumptions|].
    pose proof (ctx_inst_length arguments) as count. rw context_assumptions_rev in count.
    rw (context_assumptions_context assumptions) in count. symmetry. exact count. }
  pose proof (context_subst_fun made canonical) as ->. exact beta.
Qed.

(** Reduce the instantiated case branch type to its expected result. *)
Lemma case_branch_type_beta {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ ind mib component p br k ctor :
  let Δ := case_predicate_context ind mib component p in
  let B := case_branch_context ind mib p (forget_types br.(bcontext)) ctor in
  let nargs := #|ctor.(cstr_args)| in
  let indices := map (subst (List.rev p.(pparams)) nargs)
      (map (expand_lets_k (subst_instance p.(puinst) mib.(ind_params)) nargs)
        (map (subst_instance p.(puinst)) ctor.(cstr_indices))) in
  let node := tConstruct ind k p.(puinst)
    (map (lift0 nargs) p.(pparams) ++ to_extended_list ctor.(cstr_args)) in
  wf Σ -> assumption_context Δ ->
  ctx_inst (typing Σ) (B ++ Γ) (indices ++ [node])
    (List.rev (lift_context nargs 0 Δ)) ->
  typing Σ (lift_context nargs 0 Δ ++ B ++ Γ)
    (lift nargs #|Δ| p.(preturn)) (tSort p.(psort)) ->
  convSpec0 typing Σ (B ++ Γ)
    (case_branch_type ind mib component p br (case_motive Δ p) k ctor).2
    (subst0 (List.rev (indices ++ [node])) (lift nargs #|Δ| p.(preturn)))
    (tSort p.(psort)).
Proof.
  intros Δ B nargs indices node wfΣ assumptions arguments typed.
  pose proof (annotated_beta_assumption_telescope Σ (B ++ Γ)
    (lift_context nargs 0 Δ) (indices ++ [node]) _ _ wfΣ
    (assumption_context_lift_context _ _ _ assumptions) arguments typed) as beta.
  unfold case_branch_type, case_branch_type_gen, case_motive. cbn [snd].
  rw lift_it_mkLambda_or_LetIn. cbn [lift]. rw Nat.add_0_r.
  exact beta.
Qed.

End BranchContexts.

(** ** 6.10. Relating method and branch results *)
Module Export BranchResults.


(** Project recorded field arguments back to the unfolded source variables. *)
Local Lemma recorded_field_arguments_projection original actual positions depth σ :
  #|positions| = #|original| ->
  context_arguments original 0 = context_arguments actual 0 ->
  (forall j, j < #|original| ->
    (ren (field_renaming positions depth) ∘s σ) j = unfold_local_definitions actual j) ->
  map (inst σ) (List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine original positions))) = context_arguments actual 0.
Proof.
  intros count same projection.
  rw -(relocate_context_arguments_fields original positions depth count) map_map.
  transitivity (map (inst (unfold_local_definitions actual)) (context_arguments original 0)).
  - apply map_ext_in. intros t member.
    rw context_arguments_extended in member.
    pose proof (to_extended_list_k_spec original 0) as bounds.
    apply Forall_forall with (x := t) in bounds; [|exact member].
    destruct bounds as [j [-> [_ bound]]].
    rw relocate_fields_rename rename_inst inst_assoc. cbn [inst].
    apply projection. lia.
  - rw same. apply context_arguments_unfold_local_definitions.
Qed.

(** Instantiate canonical arguments using their recorded positions. *)
Local Lemma context_arguments_inst_positions ctx source target σ :
  (forall i d, nth_error ctx i = Some d -> d.(decl_body) = None ->
    σ (source + i) = tRel (target + i)) ->
  map (inst σ) (context_arguments ctx source) = context_arguments ctx target.
Proof.
  induction ctx as [|d ctx ih] in source, target |- *; intro mapped; [reflexivity|].
  rw !context_arguments_cons_offset map_app.
  assert (tail_mapped : forall i declaration, nth_error ctx i = Some declaration ->
    declaration.(decl_body) = None -> σ (S source + i) = tRel (S target + i)).
  { intros i declaration found assumption.
    replace (S source + i) with (source + S i) by lia.
    replace (S target + i) with (target + S i) by lia.
    exact (mapped (S i) declaration found assumption). }
  rw (ih (S source) (S target) tail_mapped).
  destruct d.(decl_body) eqn:body; [reflexivity|].
  cbn [map inst].
  replace source with (source + 0) at 1 by lia.
  rw (mapped 0 d eq_refl body). now rw Nat.add_0_r.
Qed.

(** The field projection preserves the non-uniform parameter variables. *)
Local Lemma field_projection_nonuniform (original actual : context) (positions : list nat) depth σ
  nindices nparams insertion j :
  #|positions| = #|original| -> j < nparams ->
  (ren (field_renaming positions depth) ∘s σ) ≐1
    branch_source_projection actual nindices nparams insertion #|original| ->
  σ (depth + j) = tRel (#|actual| + S nindices + j).
Proof.
  intros count bound projection.
  specialize (projection (#|original| + j)).
  unfold subst_compose, ren, field_renaming in projection.
  rw (subst_consn_ge (l := positions) (i := #|original| + j)
    (σ := Nat.add depth) ltac:(lia)) in projection.
  unfold branch_source_projection in projection.
  replace (#|original| + j - #|positions|) with j in projection by lia.
  replace (#|original| + j - #|original|) with j in projection by lia.
  assert (outside : (#|original| + j <? #|original|) = false) by (apply Nat.ltb_ge; lia).
  assert (inside : (j <? nparams) = true) by (apply Nat.ltb_lt; exact bound).
  now rw outside inside in projection.
Qed.

(** The field projection preserves the uniform parameter variables. *)
Local Lemma field_projection_uniform (original actual : context) (positions : list nat) depth σ nindices
  nparams insertion source_extra j :
  #|positions| = #|original| ->
  (ren (field_renaming positions depth) ∘s σ) ≐1
    branch_source_projection actual nindices nparams insertion #|original| ->
  σ (depth + nparams + source_extra + j) = tRel (insertion + source_extra + j).
Proof.
  intros count projection.
  specialize (projection (#|original| + nparams + source_extra + j)).
  unfold subst_compose, ren, field_renaming in projection.
  rw (subst_consn_ge (l := positions) (i := #|original| + nparams + source_extra + j)
    (σ := Nat.add depth) ltac:(lia)) in projection.
  unfold branch_source_projection in projection.
  replace (#|original| + nparams + source_extra + j - #|positions|)
    with (nparams + source_extra + j) in projection by lia.
  replace (#|original| + nparams + source_extra + j - #|original|)
    with (nparams + source_extra + j) in projection by lia.
  assert (outside : (#|original| + nparams + source_extra + j <? #|original|) = false)
    by (apply Nat.ltb_ge; lia).
  assert (outside_params : (nparams + source_extra + j <? nparams) = false)
    by (apply Nat.ltb_ge; lia).
  rw outside outside_params in projection.
  replace (insertion + (nparams + source_extra + j - nparams)) with
    (insertion + source_extra + j) in projection by lia.
  replace (depth + nparams + source_extra + j) with
    (depth + (nparams + source_extra + j)) by lia.
  exact projection.
Qed.

(** Project the generated constructor node to the source constructor application. *)
Local Lemma constructor_node_field_projection ind k u original actual positions depth σ
    nindices uniform nonuniform insertion source_extra :
  #|positions| = #|original| -> #|actual| = #|original| ->
  context_arguments original 0 = context_arguments actual 0 ->
  (ren (field_renaming positions depth) ∘s σ) ≐1
    branch_source_projection actual nindices #|nonuniform| insertion #|original| ->
  inst σ (tConstruct ind k u
    ((context_arguments uniform (depth + #|nonuniform| + source_extra) ++
       context_arguments nonuniform depth) ++
      List.rev (flat_map (fun di =>
        match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
        (combine original positions)))) =
  tConstruct ind k u
    ((context_arguments uniform (insertion + source_extra) ++
       context_arguments nonuniform (#|actual| + S nindices)) ++
      context_arguments actual 0).
Proof.
  intros count size same projection.
  assert (values_project : map (inst σ)
    (List.rev (flat_map (fun di =>
      match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
      (combine original positions))) = context_arguments actual 0).
  { apply (recorded_field_arguments_projection original actual positions depth σ); [exact count|exact same|].
    intros j bound. rw projection. unfold branch_source_projection.
    assert (inside : (j <? #|original|) = true) by (apply Nat.ltb_lt; exact bound).
    rw inside size Nat.sub_diag Nat.add_0_l. reflexivity. }
  assert (uniform_project : map (inst σ)
    (context_arguments uniform (depth + #|nonuniform| + source_extra)) =
    context_arguments uniform (insertion + source_extra)).
  { apply context_arguments_inst_positions. intros j d found assumption.
    exact (field_projection_uniform original actual positions depth σ nindices #|nonuniform|
      insertion source_extra j count projection). }
  assert (nonuniform_project : map (inst σ) (context_arguments nonuniform depth) =
    context_arguments nonuniform (#|actual| + S nindices)).
  { apply context_arguments_inst_positions. intros j d found assumption.
    exact (field_projection_nonuniform original actual positions depth σ nindices #|nonuniform|
      insertion j count (nth_error_Some_length found) projection). }
  cbn [inst]. rw !map_app uniform_project nonuniform_project values_project. reflexivity.
Qed.

(** Project the generated method conclusion to the source motive application. *)
Local Lemma make_pred_method_conclusion_projection kn u mib s uniform nonuniform method_fields
    source_nonuniform before i component original actual positions indices result sub insertion nindices
      extra k :
  let source_extra := #|before| + #|mib.(ind_bodies)| in
  let source_depth := #|method_fields| in
  let source_params := context_arguments uniform (source_depth + #|nonuniform| + source_extra) ++
    context_arguments nonuniform source_depth in
  let source_values := List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine original positions)) in
  let source_node := tConstruct (mkInd kn i) k u (source_params ++ source_values) in
  let source_indices := map (fun t => P.relocate_fields positions source_depth
    (lift source_extra (#|original| + #|nonuniform|) t)) indices in
  let σ := sub ⋅n shiftk insertion in
  #|source_nonuniform| = #|nonuniform| ->
  #|sub| = #|method_fields ++ source_nonuniform| ->
  #|positions| = #|original| -> #|actual| = #|original| ->
  context_arguments original 0 = context_arguments actual 0 ->
  insertion + source_extra = #|actual| + #|nonuniform| + S nindices + extra ->
  nth_error mib.(ind_bodies) i = Some component ->
  (ren (field_renaming positions source_depth) ∘s σ) ≐1
    branch_source_projection actual nindices #|nonuniform| insertion #|actual| ->
  P.make_pred ((method_fields ++ source_nonuniform) ++ before ++
      P.make_pred_context kn u mib s uniform nonuniform ++ uniform)
    (#|method_fields ++ source_nonuniform| + #|before| + (#|mib.(ind_bodies)| - S i))
    (context_arguments nonuniform source_depth) source_indices source_node = Some result ->
  subst0 sub (lift insertion #|sub| result.(annotated_value)) =
  mkApps (tRel (insertion + (#|before| + (#|mib.(ind_bodies)| - S i))))
    (app_spine (lift_context insertion 0
      (eliminator_argument_context kn u i component uniform nonuniform source_extra nAnon))
      (Sort.super s) (tSort s)
      (context_arguments nonuniform (#|actual| + S nindices) ++
        map (fun t => inst (unfold_local_definitions actual)
          (lift (S nindices) #|original| (lift extra (#|original| + #|nonuniform|) t))) indices ++
        [tConstruct (mkInd kn i) k u
          ((context_arguments uniform (insertion + source_extra) ++
            context_arguments nonuniform (#|actual| + S nindices)) ++
            context_arguments actual 0)])).
Proof.
  intros source_extra source_depth source_params source_values source_node source_indices σ
    source_size sub_size positions_size actual_size same_args insertion_size selected projection generated.
  rw (make_pred_result_instantiated kn u mib s uniform nonuniform
    (method_fields ++ source_nonuniform) before i component
    (context_arguments nonuniform source_depth) source_indices source_node result sub insertion
    sub_size selected generated).
  fold σ source_extra. rw !map_app. cbn [map].
  assert (projection_local : (ren (field_renaming positions source_depth) ∘s σ) ≐1
    branch_source_projection actual nindices #|nonuniform| insertion #|original|).
  { rw -actual_size. exact projection. }
  assert (parameters_mapped : map (inst σ) (context_arguments nonuniform source_depth) =
    context_arguments nonuniform (#|actual| + S nindices)).
  { apply context_arguments_inst_positions. intros j d found assumption.
    exact (field_projection_nonuniform original actual positions source_depth σ nindices
      #|nonuniform| insertion j positions_size (nth_error_Some_length found) projection_local). }
  rw parameters_mapped.
  assert (indices_mapped : map (inst σ) source_indices =
    map (fun t => inst (unfold_local_definitions actual)
      (lift (S nindices) #|original| (lift extra (#|original| + #|nonuniform|) t))) indices).
  { unfold source_indices. rw map_map. apply map_ext. intro t.
    pose proof (branch_source_field_instantiation actual nindices #|nonuniform| insertion
      #|actual| extra source_extra positions source_depth σ t ltac:(lia) insertion_size projection) as image.
    rw Nat.sub_diag lift0_id actual_size in image.
    replace (#|nonuniform| + #|original|) with (#|original| + #|nonuniform|) in image by lia.
    exact image. }
  rw indices_mapped.
  unfold source_node, source_params, source_values.
  rw (constructor_node_field_projection (mkInd kn i) k u original actual positions source_depth σ
    nindices uniform nonuniform insertion source_extra positions_size actual_size same_args projection_local).
  reflexivity.
Qed.

(** Relate a context substitution to parallel term instantiation. *)
Local Lemma context_subst_inst σ Δ args sub :
  context_subst Δ args sub ->
  context_subst (inst_context σ Δ) (map (inst σ) args) (map (inst σ) sub).
Proof.
  intro cs. induction cs.
  - constructor.
  - rw inst_context_snoc map_app. cbn [map_decl]. constructor. exact IHcs.
  - rw inst_context_snoc. cbn [map_decl].
    change (context_subst (vdef na sT (inst (⇑^#|Γ| σ) b) (inst (⇑^#|Γ| σ) t) :: inst_context σ Γ) (map
      (inst σ) args) (inst σ (subst0 s b) :: map (inst σ) s)).
    rw inst_subst0 -(context_subst_length cs). constructor. exact IHcs.
Qed.

(** Instantiate mapped entries that are closed at the required binder depth. *)
Local Lemma inst_mapped_entries_closed Δ σ m t :
  closedn (m + #|Δ|) t ->
  subst (map (inst σ) (unfolded_context_entries Δ)) m t =
  inst (⇑^m σ) (inst (⇑^m (unfold_local_definitions Δ)) t).
Proof.
  intro closed. rw subst_inst' inst_assoc Upn_compose.
  eapply inst_up_ext_closed; [|exact closed].
  intros j bound. unfold subst_compose.
  rw (unfold_local_definitions_entries Δ j).
  change ((map (inst σ) (unfolded_context_entries Δ) ⋅n ids) j =
    ((unfolded_context_entries Δ ⋅n shiftk #|Δ|) ∘s σ) j).
  rw subst_consn_compose.
  rw !subst_consn_lt; try (rw length_map unfolded_context_entries_length; lia).
  reflexivity.
Qed.

(** Split a substitution around an inserted context block. *)
Local Lemma inst_split_insertion extra nonuniform offset m t :
  inst (⇑^m (ren (lift_renaming extra nonuniform) ∘s shiftk offset)) t =
  lift offset m (lift extra (m + nonuniform) t).
Proof.
  rw -Upn_compose -inst_assoc inst_upshift_term.
  f_equal. rw ren_lift_renaming -Upn_Upn. apply inst_upshift_term.
Qed.

(** Compare a term instantiated using the two parts of a split substitution. *)
Local Lemma instantiated_term_split_substitution uniform nonuniform extra offset m t :
  closed_ctx (nonuniform ++ uniform) ->
  closedn (m + #|nonuniform ++ uniform|) t ->
  subst (List.rev (context_arguments uniform (extra + offset + #|nonuniform|) ++
    context_arguments nonuniform offset)) m (expand_lets_k (nonuniform ++ uniform) m t) =
  lift offset m (lift extra (m + #|nonuniform|)
    (inst (⇑^m (unfold_local_definitions (nonuniform ++ uniform))) t)).
Proof.
  intros parameters_closed term_closed.
  set (ρ := ren (lift_renaming extra #|nonuniform|) ∘s shiftk offset).
  pose proof (closed_context_arguments_substitution (nonuniform ++ uniform) 0 parameters_closed)
    as self.
  rw map_lift0 in self.
  pose proof (context_subst_inst ρ _ _ _ self) as moved.
  assert (context_fixed : inst_context ρ (nonuniform ++ uniform) = nonuniform ++ uniform).
  { pose proof (inst_closedn_ctx ρ 0 _ parameters_closed) as fixed. now rw Upn_0 in fixed. }
  rw context_fixed in moved.
  assert (args : map (inst ρ) (context_arguments (nonuniform ++ uniform) 0) =
    context_arguments uniform (extra + offset + #|nonuniform|) ++
    context_arguments nonuniform offset).
  { transitivity (map (lift0 offset)
      (map (lift extra #|nonuniform|) (context_arguments (nonuniform ++ uniform) 0))).
    - rw map_map. apply map_ext. intro a. unfold ρ.
      pose proof (inst_split_insertion extra #|nonuniform| offset 0 a) as moved_term.
      now rw Upn_0 in moved_term.
    - replace #|nonuniform| with (0 + #|nonuniform|) at 1 by lia.
      rw context_arguments_split_lift map_app.
      rw (lift_context_arguments_above uniform (extra + 0 + #|nonuniform|) offset 0 ltac:(lia)).
      rw (lift_context_arguments_above nonuniform 0 offset 0 ltac:(lia)).
      f_equal; f_equal; lia. }
  rw args in moved.
  rw -(context_subst_subst_expand_lets _ _ _ _ _ moved).
  rw (inst_mapped_entries_closed _ ρ m t term_closed).
  unfold ρ. apply inst_split_insertion.
Qed.

(** Unfolding local definitions gives a common image for the canonical
    case result and the result computed from the working branch fields. *)

Local Lemma split_insertion_under_substitution σ extra offset m n t :
  lift offset m (lift extra (m + n) (inst (⇑^(m + n) σ) t)) =
  inst (⇑^(offset + extra + m + n) σ)
    (lift offset m (lift extra (m + n) t)).
Proof.
  rw -(inst_lift σ extra (m + n) t).
  replace (extra + (m + n)) with (m + (extra + n)) by lia.
  rw (Upn_Upn m (extra + n) σ).
  rw -(inst_lift (⇑^(extra + n) σ) offset m (lift extra (m + n) t)).
  rw -Upn_Upn.
  f_equal. f_equal. lia.
Qed.

(** Insertion and unfolding give a common substitution image. *)
Local Lemma split_insertion_unfold_common_image near uniform nonuniform extra offset m t :
  assumption_context nonuniform ->
  #|near| = offset + extra + m + #|nonuniform| ->
  inst (unfold_local_definitions (near ++ uniform))
    (lift offset m (lift extra (m + #|nonuniform|)
      (inst (⇑^m (unfold_local_definitions (nonuniform ++ uniform))) t))) =
  inst (unfold_local_definitions (near ++ uniform))
    (lift offset m (lift extra (m + #|nonuniform|) t)).
Proof.
  intros assumptions size.
  rw (unfold_local_definitions_assumptions_prefix nonuniform uniform assumptions) -Upn_Upn.
  rw split_insertion_under_substitution -size inst_assoc.
  now rw unfold_local_definitions_absorb_suffix.
Qed.

(** Terms with a common unfolded image are convertible. *)
Local Lemma common_unfolded_image_conversion {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ t u s :
  wf Σ -> typing Σ Γ t (tSort s) -> typing Σ Γ u (tSort s) ->
  inst (unfold_local_definitions Γ) t = inst (unfold_local_definitions Γ) u ->
  convSpec0 typing Σ Γ t u (tSort s).
Proof.
  intros wfΣ left right same.
  pose proof (unfold_local_definitions_conversion (wfΣ := wfΣ)
    (Γ := []) (Δ := Γ)) as substitution.
  rw !app_context_nil_l in substitution. specialize (substitution (typing_wf_local left)).
  pose proof (typing_subst_congr (wfΣ := wfΣ) left _ _ _ _ _ substitution) as left_conv.
  pose proof (typing_subst_congr (wfΣ := wfΣ) right _ _ _ _ _ substitution) as right_conv.
  cbn [inst] in left_conv, right_conv. rw !subst_ids in left_conv, right_conv.
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local left))| |exact right_conv].
  rw -same. now apply conv_Sym.
Qed.

(** Align the unfolded images of parameter and field substitutions. *)
Local Lemma parameter_and_field_unfold_common_image fields near uniform nonuniform extra offset m t :
  assumption_context nonuniform -> closed_ctx (nonuniform ++ uniform) ->
  closedn (m + #|nonuniform ++ uniform|) t ->
  #|fields| = m -> #|near| = offset + extra + #|nonuniform| ->
  let Γ := fields ++ near ++ uniform in
  inst (unfold_local_definitions Γ)
    (subst (List.rev (context_arguments uniform (extra + offset + #|nonuniform|) ++
      context_arguments nonuniform offset)) m
      (expand_lets_k (nonuniform ++ uniform) m t)) =
  inst (unfold_local_definitions Γ)
    (inst (unfold_local_definitions fields)
      (lift offset m (lift extra (m + #|nonuniform|) t))).
Proof.
  intros assumptions params_closed term_closed fields_size near_size Γ.
  rw (instantiated_term_split_substitution uniform nonuniform extra offset m t params_closed term_closed).
  unfold Γ. rw app_assoc.
  rw (split_insertion_unfold_common_image (fields ++ near) uniform nonuniform
    extra offset m t assumptions ltac:(rw length_app fields_size near_size; lia)).
  rw -app_assoc inst_assoc unfold_local_definitions_absorb_prefix. reflexivity.
Qed.

(** Constructor indices have the same unfolded image under the two substitutions. *)
Local Lemma constructor_indices_common_unfolded_image fields near uniform nonuniform extra offset
  original indices :
  assumption_context nonuniform -> closed_ctx (nonuniform ++ uniform) ->
  All (fun t => closedn (original + #|nonuniform ++ uniform|) t) indices ->
  #|fields| = original -> #|near| = offset + extra + #|nonuniform| ->
  let Γ := fields ++ near ++ uniform in
  map (inst (unfold_local_definitions Γ))
    (map (subst (List.rev (context_arguments uniform (extra + offset + #|nonuniform|) ++
      context_arguments nonuniform offset)) original)
      (map (expand_lets_k (nonuniform ++ uniform) original) indices)) =
  map (inst (unfold_local_definitions Γ))
    (map (fun t => inst (unfold_local_definitions fields)
      (lift offset original (lift extra (original + #|nonuniform|) t))) indices).
Proof.
  intros assumptions params_closed indices_closed fields_size near_size Γ.
  rw !map_map. induction indices_closed as [|t indices closed tail ih]; cbn; [reflexivity|].
  f_equal; [|exact ih].
  exact (parameter_and_field_unfold_common_image fields near uniform nonuniform extra offset
    original t assumptions params_closed closed fields_size near_size).
Qed.

(** Transport branch typing using the common unfolded type image. *)
Local Lemma branch_typing_from_common_unfolded_image {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) canonical working body branch_type beta_type
      method_type s :
  wf Σ -> wf_local Σ canonical -> wf_local Σ working ->
  conv_ctx Σ canonical working ->
  convSpec0 typing Σ canonical branch_type beta_type (tSort s) ->
  typing Σ working body method_type -> typing Σ working method_type (tSort s) ->
  inst (unfold_local_definitions working) beta_type =
    inst (unfold_local_definitions working) method_type ->
  typing Σ canonical body branch_type × typing Σ canonical branch_type (tSort s).
Proof.
  intros wfΣ canonical_local working_local related beta method_typed method_sorted image.
  pose proof (conv_typing wfΣ _ _ _ _ beta).1 as branch_sorted.
  assert (backwards : conv_ctx Σ working canonical).
  { exact (conv_ctx_sym (wfΣ := wfΣ) canonical_local working_local related). }
  pose proof (context_conversion_convSpec0 (wfΣ := wfΣ) backwards working_local beta) as beta_working.
  pose proof (conv_typing wfΣ _ _ _ _ beta_working).2 as beta_sorted.
  pose proof (common_unfolded_image_conversion Σ working beta_type method_type s
    wfΣ beta_sorted method_sorted image) as common.
  assert (result_conversion : convSpec0 typing Σ working branch_type method_type (tSort s)).
  { eapply conv_Trans; [exact (wf_local_closed_context working_local)|exact beta_working|exact common]. }
  split; [|exact branch_sorted].
  eapply context_conversion_typing; [exact related|exact canonical_local|].
  eapply type_Conv; [exact method_typed|exact (conv_typing wfΣ _ _ _ _ beta_working).1|].
  now apply conv_Sym.
Qed.

(** Substitute into the motive spine after inserting binders. *)
Local Lemma substitute_inserted_motive_spine values insertion Ξ position s args :
  subst0 values (lift insertion #|values|
    (mkApps (tRel (#|values| + position))
      (app_spine (lift_context #|values| 0 Ξ) (Sort.super s) (tSort s) args))) =
  mkApps (tRel (insertion + position))
    (app_spine (lift_context insertion 0 Ξ) (Sort.super s) (tSort s)
      (map (inst (subst_consn values (shiftk insertion))) args)).
Proof.
  rw subst_after_context_insertion inst_mkApps inst_app_spine inst_context_insert_cancel.
  cbn [inst]. rw (subst_consn_ge (l := values) (i := #|values| + position)
    (σ := shiftk insertion) ltac:(lia)).
  replace (#|values| + position - #|values|) with position by lia. reflexivity.
Qed.

(** Instantiate outer canonical arguments through a prefixed substitution. *)
Local Lemma inst_consn_context_arguments_outer values insertion Δ offset :
  map (inst (subst_consn values (shiftk insertion))) (context_arguments Δ (#|values| + offset)) =
  context_arguments Δ (insertion + offset).
Proof.
  transitivity (map (subst0 values)
    (map (lift insertion #|values|) (context_arguments Δ (#|values| + offset)))).
  - rw map_map. apply map_ext. intro t. symmetry. apply subst_after_context_insertion.
  - rw (lift_context_arguments_above Δ (#|values| + offset) insertion #|values| ltac:(lia)).
    replace (insertion + (#|values| + offset)) with (#|values| + (insertion + offset)) by lia.
    apply subst_context_arguments_outer.
Qed.

(** Identify the substitution of canonical case variables. *)
Local Lemma canonical_case_variables_substitution indices values :
  assumption_context indices -> #|values| = S #|indices| ->
  map (subst0 (List.rev values)) (context_arguments indices 1 ++ [tRel 0]) = values.
Proof.
  intros assumptions size.
  set (Δ := vass (mkBindAnn nAnon Relevant) Sort.type0 (tSort Sort.type0) :: indices).
  assert (shape : to_extended_list Δ = context_arguments indices 1 ++ [tRel 0]).
  { unfold Δ, to_extended_list. rw -context_arguments_extended context_arguments_cons.
    cbn [vass decl_body]. rw (lift_context_arguments_above indices 0 1 0 ltac:(lia)). reflexivity. }
  assert (assumptions' : assumption_context Δ) by (constructor; exact assumptions).
  pose proof (context_subst_assumption_context Δ values assumptions'
    ltac:(unfold Δ; cbn [length]; lia)) as substituted.
  pose proof (context_subst_subst_to_extended_list_k substituted) as instantiated.
  change (map (subst0 (List.rev values)) (to_extended_list Δ) = values) in instantiated.
  now rw shape in instantiated.
Qed.

(** Expose the application spine in the generated predicate return. *)
Local Lemma generated_case_predicate_spine kn u mib s i component uniform nonuniform nctors shared prefix
  suffix out ci p branches :
  let Γ := prefix ++ P.make_pred_context kn u mib s uniform nonuniform ++ suffix in
  let indices := P.get_indices u component in
  nth_error mib.(ind_bodies) i = Some component ->
  #|prefix| = #|nonuniform| + #|indices| + 1 + nctors ->
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  p.(preturn) = mkApps (tRel (S #|indices| + (#|prefix| + (#|mib.(ind_bodies)| - S i))))
    (app_spine (lift_context (S #|indices|) 0
      (eliminator_argument_context kn u i component uniform nonuniform
        (#|prefix| + #|mib.(ind_bodies)|) nAnon))
      (Sort.super s) (tSort s)
      (context_arguments nonuniform (S #|indices| + S #|indices|) ++
        context_arguments indices 1 ++ [tRel 0])).
Proof.
  intros Γ indices selected prefix_size generated shape.
  destruct (generated_case_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ generated shape)
    as [pred_return [result [ci_eq [predicate_made [return_eq [params_eq [indices_eq
      [instance_eq [sort_eq [cache_eq [result_made [type_eq out_sort]]]]]]]]]]]].
  rw return_eq.
  match type of predicate_made with
  | P.make_pred (?fresh ++ Γ) _ _ _ _ = _ => set (fresh_ctx := fresh) in *
  end.
  assert (fresh_size : #|fresh_ctx| = S #|indices|).
  { unfold fresh_ctx, indices. cbn [length]. rw !(lift_context_length _ _ _). reflexivity. }
  pose proof (make_pred_spine_in_context kn u mib s uniform nonuniform
    (fresh_ctx ++ prefix) suffix i component
    (context_arguments nonuniform (S #|indices| + S #|indices|))
    (context_arguments indices 1) (tRel 0) pred_return selected) as applied.
  cbn beta zeta in applied. rw !length_app fresh_size in applied.
  assert (made : P.make_pred
    ((fresh_ctx ++ prefix) ++ P.make_pred_context kn u mib s uniform nonuniform ++ suffix)
    (S #|indices| + #|prefix| + (#|mib.(ind_bodies)| - S i))
    (context_arguments nonuniform (S #|indices| + S #|indices|))
    (context_arguments indices 1) (tRel 0) = Some pred_return).
  { rw -app_assoc. unfold Γ in predicate_made. rw prefix_size.
    replace (S #|indices| + (#|nonuniform| + #|indices| + 1 + nctors) +
      (#|mib.(ind_bodies)| - S i)) with
      (#|nonuniform| + #|indices| + 1 + nctors +
        (#|mib.(ind_bodies)| - S i) + S #|indices|) by lia.
    exact predicate_made. }
  specialize (applied made). rw eliminator_argument_context_lift.
  replace (S #|indices| + (#|prefix| + (#|mib.(ind_bodies)| - S i))) with
    (S #|indices| + #|prefix| + (#|mib.(ind_bodies)| - S i)) by lia.
  replace (S #|indices| + (#|prefix| + #|mib.(ind_bodies)|)) with
    (S #|indices| + #|prefix| + #|mib.(ind_bodies)|) by lia.
  exact applied.
Qed.

(** Instantiate the predicate return for the selected constructor branch. *)
Local Lemma generated_case_branch_return_substitution kn u mib s i component uniform nonuniform nctors
  shared prefix suffix out ci p branches
    constructor_args node depth :
  let Γ := prefix ++ P.make_pred_context kn u mib s uniform nonuniform ++ suffix in
  let indices := P.get_indices u component in
  nth_error mib.(ind_bodies) i = Some component ->
  #|prefix| = #|nonuniform| + #|indices| + 1 + nctors ->
  assumption_context indices -> #|constructor_args| = #|indices| ->
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  subst0 (List.rev (constructor_args ++ [node])) (lift depth (S #|indices|) p.(preturn)) =
  mkApps (tRel (depth + (#|prefix| + (#|mib.(ind_bodies)| - S i))))
    (app_spine (lift_context depth 0
      (eliminator_argument_context kn u i component uniform nonuniform
        (#|prefix| + #|mib.(ind_bodies)|) nAnon))
      (Sort.super s) (tSort s)
      (context_arguments nonuniform (depth + S #|indices|) ++ constructor_args ++ [node])).
Proof.
  intros Γ indices selected prefix_size assumptions constructor_count generated shape.
  pose proof (generated_case_predicate_spine kn u mib s i component uniform nonuniform nctors
    shared prefix suffix out ci p branches selected prefix_size generated shape) as predicate.
  fold indices in predicate. rw predicate.
  set (values := List.rev (constructor_args ++ [node])).
  assert (value_count : #|values| = S #|indices|).
  { unfold values. rw List.length_rev length_app. cbn [length]. lia. }
  rw -value_count substitute_inserted_motive_spine map_app.
  assert (variables : map (inst (subst_consn values (shiftk depth)))
      (context_arguments indices 1 ++ [tRel 0]) = constructor_args ++ [node]).
  { transitivity (map (subst0 values) (context_arguments indices 1 ++ [tRel 0])).
    - apply map_ext_in. intros t member. apply inst_consn_closed. rw value_count.
      apply in_app_or in member. destruct member as [member|[<-|[]]]; [|reflexivity].
      pose proof (closedn_to_extended_list_k indices 1) as closed.
      rw -context_arguments_extended in closed.
      change (forallb (closedn (S #|indices|)) (context_arguments indices 1) = true) in closed.
      rw forallb_forall in closed. now apply closed.
    - unfold values. apply canonical_case_variables_substitution; [exact assumptions|].
      rw length_app. cbn [length]. lia. }
  rw variables inst_consn_context_arguments_outer. reflexivity.
Qed.

(** Compare the lifted argument contexts used by branch and method typing. *)
Local Lemma lift_eliminator_argument_context_same kn u i component uniform nonuniform name n extra m extra' :
  n + extra = m + extra' ->
  lift_context n 0 (eliminator_argument_context kn u i component uniform nonuniform extra name) =
  lift_context m 0 (eliminator_argument_context kn u i component uniform nonuniform extra' name).
Proof.
  intro same. rw !eliminator_argument_context_lift. now rw same.
Qed.

(** The method result uses the original fields, with lets unfolded in indices. *)
Definition generated_branch_method_type kn u mib s uniform nonuniform (ctors : context) i component k ctor :=
  let nindices := #|P.get_indices u component| in
  let original := #|ctor.(cstr_args)| in
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  let fields := PCUICEnvironment.lift_context (S nindices) 0
    (PCUICEnvironment.lift_context extra #|nonuniform| (subst_instance u ctor.(cstr_args))) in
  let prefix := #|P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| +
    #|ctors|)| + #|ctors| in
  let params := context_arguments uniform (extra + S nindices + original + #|nonuniform|) ++
    context_arguments nonuniform (original + S nindices) in
  let indices := map (fun t => inst (unfold_local_definitions fields)
    (lift (S nindices) original (lift extra (original + #|nonuniform|) t)))
    (subst_instance u ctor.(cstr_indices)) in
  let node := tConstruct (mkInd kn i) k u (params ++ context_arguments fields 0) in
  mkApps (tRel (original + (prefix + (#|mib.(ind_bodies)| - S i))))
    (app_spine (lift_context original 0
      (eliminator_argument_context kn u i component uniform nonuniform
        (prefix + #|mib.(ind_bodies)|) nAnon))
      (Sort.super s) (tSort s)
      (context_arguments nonuniform (original + S nindices) ++ indices ++ [node])).

(** Separate the uniform and non-uniform parameters of a constructor node. *)
Local Lemma constructor_node_split_parameters ind k u original uniform nonuniform extra offset params values :
  params = context_arguments uniform (extra + offset + #|nonuniform|) ++
    context_arguments nonuniform offset ->
  tConstruct ind k u (map (lift0 original) params ++ values) =
  tConstruct ind k u
    ((context_arguments uniform (extra + offset + original + #|nonuniform|) ++
      context_arguments nonuniform (original + offset)) ++ values).
Proof.
  intro parameters. rw parameters map_app.
  rw (lift_context_arguments_above uniform (extra + offset + #|nonuniform|) original 0 ltac:(lia)).
  rw (lift_context_arguments_above nonuniform offset original 0 ltac:(lia)).
  f_equal. f_equal. f_equal. f_equal. lia.
Qed.

(** Branch and method argument substitutions have a common unfolded image. *)
Local Lemma constructor_branch_arguments_common_image ind k u fields near uniform nonuniform
    extra offset original indices params values :
  assumption_context nonuniform -> closed_ctx (nonuniform ++ uniform) ->
  All (fun t => closedn (original + #|nonuniform ++ uniform|) t) indices ->
  #|fields| = original -> #|near| = offset + extra + #|nonuniform| ->
  params = context_arguments uniform (extra + offset + #|nonuniform|) ++
    context_arguments nonuniform offset ->
  let Γ := fields ++ near ++ uniform in
  let canonical_indices := map (subst (List.rev params) original)
    (map (expand_lets_k (nonuniform ++ uniform) original) indices) in
  let method_indices := map (fun t => inst (unfold_local_definitions fields)
    (lift offset original (lift extra (original + #|nonuniform|) t))) indices in
  let canonical_node := tConstruct ind k u (map (lift0 original) params ++ values) in
  let method_node := tConstruct ind k u
    ((context_arguments uniform (extra + offset + original + #|nonuniform|) ++
      context_arguments nonuniform (original + offset)) ++ values) in
  map (inst (unfold_local_definitions Γ))
    (context_arguments nonuniform (original + offset) ++ canonical_indices ++ [canonical_node]) =
  map (inst (unfold_local_definitions Γ))
    (context_arguments nonuniform (original + offset) ++ method_indices ++ [method_node]).
Proof.
  intros assumptions closed indices_closed fields_size near_size parameters Γ
    canonical_indices method_indices canonical_node method_node.
  assert (node : canonical_node = method_node).
  { unfold canonical_node, method_node. exact (constructor_node_split_parameters
      ind k u original uniform nonuniform extra offset params values parameters). }
  rw node !map_app. f_equal. f_equal.
  unfold canonical_indices, method_indices. rw parameters.
  exact (constructor_indices_common_unfolded_image fields near uniform nonuniform extra offset
    original indices assumptions closed indices_closed fields_size near_size).
Qed.

(** Combine the typed method application with canonical predicate beta
    reduction and conversion between the two branch contexts. *)
Lemma generated_constructor_branch_from_method {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn u mib s
    uniform nonuniform ctors types i component out p branches k ctor br :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let ctx := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  let functions := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  let Γ := ctx ++ outer ++ functions in
  let ci := {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |} in
  let predctx := case_predicate_context ci.(ci_ind) mib component p in
  let motive := case_motive predctx p in
  let nindices := #|P.get_indices u component| in
  let fields := PCUICEnvironment.lift_context (S nindices) 0
    (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + #|ctors|)
      #|nonuniform| (subst_instance u ctor.(cstr_args))) in
  let method_type := generated_branch_method_type kn u mib s uniform nonuniform ctors i component k ctor in
  wf Σ -> declared_minductive Σ kn mib ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib ->
  parameters_without_lets (count_uniform_parameters kn mib) (List.rev mib.(ind_params)) = true ->
  indices_without_lets mib = true ->
    consistent_instance_ext Σ mib.(ind_universes) u ->
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  nth_error mib.(ind_bodies) i = Some component -> wf_local Σ (ctx ++ outer) -> wf_local Σ Γ ->
  P.make_case kn u mib s i component uniform nonuniform #|ctors| outer Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  typing Σ (predctx ++ Γ) p.(preturn) (tSort s) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s
    mib component p.(pindices) predctx ->
  nth_error component.(ind_ctors) k = Some ctor -> nth_error branches k = Some br ->
  (wf_local Σ (fields ++ Γ) ->
    typing Σ (fields ++ Γ) br.(bbody) method_type ×
    typing Σ (fields ++ Γ) method_type (tSort s)) ->
  let branch_type := case_branch_type ci.(ci_ind) mib component p br motive k ctor in
  wf_local Σ (branch_type.1 ++ Γ) ×
  typing Σ (branch_type.1 ++ Γ) br.(bbody) branch_type.2 ×
  typing Σ (branch_type.1 ++ Γ) branch_type.2 (tSort s).
Proof.
  intros outer ctx functions Γ ci predctx motive nindices fields method_type wfΣ declared formed
    source_parameter_lets source_index_lets instance
    split returns selected raw_local local generated shape predicate_typed side ctor_at branch_at
    method_certificate branch_type.
  pose proof (get_params_sep_partition _ _ _ _ _ split) as partition.
  assert (ctor_declared : declared_constructor Σ (mkInd kn i,k) mib component ctor).
  { exact (conj (conj declared selected) ctor_at). }
  pose proof (body_case_context_frame Σ kn u mib s uniform nonuniform ctors i component
    raw_local) as [extra_count [prefix_count [ambient_shape extra_local]]].
  set (E := body_case_extra kn u mib s uniform nonuniform ctors) in *.
  set (old_prefix := body_case_prefix kn u mib s uniform nonuniform ctors i component) in *.
  pose proof (generated_case_data kn u mib s i component uniform nonuniform #|ctors| outer Γ out ci p branches
    generated shape) as data.
  destruct data as [pred_return [result [ci_eq [predicate_made [return_eq [params_eq [indices_eq
    [universe [sort_eq [cache [result_made [type_eq out_sort]]]]]]]]]]]].
  destruct (generated_case_branch_data kn u mib s i component uniform nonuniform #|ctors|
    outer Γ out ci p branches k ctor br generated shape ctor_at branch_at)
    as [values [branch_result [computed [applied [branch_cache branch_body]]]]].
  assert (parameters : p.(pparams) =
    context_arguments uniform (#|E| + #|old_prefix| + #|nonuniform|) ++
      context_arguments nonuniform #|old_prefix|).
  { rw params_eq extra_count prefix_count. f_equal. f_equal. lia. }
  assert (ambient : wf_local Σ
    (old_prefix ++ lift_context #|E| 0 nonuniform ++ E ++ uniform)).
  { now rw -ambient_shape. }
  pose proof (generated_branch_context_conversion Σ kn mib i component k ctor u
    uniform nonuniform E old_prefix p br wfΣ ctor_declared instance partition extra_local
    ambient branch_cache universe parameters) as [canonical_local [working_local related]].
  set (B := case_branch_context (mkInd kn i) mib p (forget_types br.(bcontext)) ctor) in *.
  assert (working_shape : lift_context #|old_prefix| 0
    (lift_context #|E| #|nonuniform| (subst_instance u ctor.(cstr_args))) = fields).
  { now rw extra_count prefix_count. }
  rw working_shape -ambient_shape in canonical_local, working_local, related.
  assert (functions_local : wf_local Σ functions).
  { exact (All_local_env_app_inv (All_local_env_app_inv local).1).1. }
  destruct (branch_context_append Σ (ctx ++ outer) B fields functions wfΣ raw_local functions_local
    canonical_local working_local related) as [canonical_full [working_full related_full]].
  rewrite <-(app_assoc ctx outer functions) in canonical_full, working_full, related_full.
  fold Γ in canonical_full, working_full, related_full.
  clear canonical_local working_local related.
  rename canonical_full into canonical_local, working_full into working_local, related_full into related.
  destruct (method_certificate working_local) as [method_typed method_sorted].
  assert (contexts : conv_ctx Σ (B ++ Γ) (fields ++ Γ)).
  { exact (conv_ctx_rel_to_conv_ctx Σ Γ B fields local related). }
  assert (raw_indices_assumptions : assumption_context component.(ind_indices)).
  { apply assumption_context_of_boolean.
    exact (indices_without_lets_component _ _ (source_index_lets)
      selected). }
  assert (indices_assumptions : assumption_context (P.get_indices u component)).
  { unfold P.get_indices. now apply assumption_context_subst_instance. }
  assert (nonuniform_assumptions : assumption_context nonuniform).
  { apply assumption_context_of_boolean.
    exact (proj1 (get_params_sep_shape _ _ _ _ _ (local_parameter_count formed)
      (source_parameter_lets) split)). }
  destruct side as [npars pred instance' predicate_local cache' allowed relevance full_arguments
    finite eta index_metadata sort_metadata].
  assert (parameters_typed : ctx_inst (typing Σ) Γ p.(pparams)
    (List.rev (subst_instance p.(puinst) mib.(ind_params)))).
  { exact (inductive_arguments_parameters Σ Γ (mkInd kn i) mib component p.(puinst)
      p.(pparams) p.(pindices) wfΣ (conj declared selected) (proj1 pred) full_arguments). }
  destruct (canonical_constructor_predicate_spine Σ Γ (mkInd kn i) mib component k ctor p br
    wfΣ local ctor_declared instance' pred cache branch_cache parameters_typed predicate_local)
    as [node_typed constructor_spine].
  set (nargs := #|ctor.(cstr_args)|) in *.
  set (canonical_indices := map (subst (List.rev p.(pparams)) nargs)
      (map (expand_lets_k (subst_instance p.(puinst) mib.(ind_params)) nargs)
        (map (subst_instance p.(puinst)) ctor.(cstr_indices)))) in *.
  set (node := tConstruct (mkInd kn i) k p.(puinst)
    (map (lift0 nargs) p.(pparams) ++ to_extended_list ctor.(cstr_args))) in *.
  assert (predicate_assumptions : assumption_context predctx).
  { unfold predctx. assert (cached : eq_context_upto_names p.(pcontext)
      (ind_predicate_context (mkInd kn i) mib component)) by (rw cache; reflexivity).
    rw (case_predicate_context_eq cached).
    unfold PCUICCases.inst_case_predicate_context, inst_case_context.
    apply assumption_context_subst_ctx. apply assumption_context_subst_instance.
    rw cache. unfold ind_predicate_context. constructor.
    unfold expand_lets_ctx, expand_lets_k_ctx.
    apply assumption_context_subst_ctx. now apply assumption_context_lift_context. }
  assert (predicate_count : #|predctx| = S nindices).
  { unfold predctx. rw (case_predicate_context_length_indices (ci := ci) pred).
    unfold nindices, P.get_indices. now rw subst_instance_length. }
  assert (branch_wf : wf_branch ctor br).
  { unfold wf_branch. rw branch_cache. exact (declaration_branch_wf (mkInd kn i) mib ctor). }
  assert (branch_count : #|B| = nargs).
  { exact (case_branch_context_length_args branch_wf). }
  assert (lifted_predicate : typing Σ (lift_context nargs 0 predctx ++ B ++ Γ)
    (lift nargs #|predctx| p.(preturn)) (tSort p.(psort))).
  { rw sort_eq.
    pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := predctx)
      (Γ'' := B) canonical_local predicate_typed) as lifted.
    now rw branch_count in lifted. }
  pose proof (case_branch_type_beta Σ Γ (mkInd kn i) mib component p br k ctor
    wfΣ predicate_assumptions constructor_spine lifted_predicate) as beta.
  fold B nargs canonical_indices node in beta.
  assert (indices_count : #|canonical_indices| = #|P.get_indices u component|).
  { pose proof (ctx_inst_length constructor_spine) as count.
    rw context_assumptions_rev context_assumptions_lift_context in count.
    rw (context_assumptions_context predicate_assumptions) predicate_count in count.
    rw length_app in count. cbn [length] in count. unfold nindices in count. lia. }
  set (generator_prefix := ctx ++ ctors).
  assert (generator_shape : Γ = generator_prefix ++ P.make_pred_context kn u mib s uniform nonuniform ++
    (uniform ++ functions)).
  { unfold Γ, outer, body_outer, generator_prefix. now rw -!app_assoc. }
  assert (generator_count : #|generator_prefix| =
    #|nonuniform| + #|P.get_indices u component| + 1 + #|ctors|).
  { unfold generator_prefix, ctx. rw length_app make_return_context_length. lia. }
  pose proof (generated_case_branch_return_substitution kn u mib s i component uniform nonuniform
    #|ctors| outer generator_prefix (uniform ++ functions) out ci p branches canonical_indices node nargs
      selected generator_count
    indices_assumptions indices_count) as reduced_return.
  rw -generator_shape in reduced_return. specialize (reduced_return generated shape).
  rw predicate_count in beta. unfold nindices in beta. rw reduced_return sort_eq in beta.
  fold branch_type in beta.
  assert (fields_count : #|fields| = nargs).
  { unfold fields, nargs. rw !(lift_context_length _ _ _) subst_instance_length. reflexivity. }
  assert (field_variables : context_arguments fields 0 = to_extended_list ctor.(cstr_args)).
  { unfold fields. rw !context_arguments_lift context_arguments_extended.
    unfold P.get_args. exact (PCUICUnivSubstitutionConv.to_extended_list_subst_instance u ctor.(cstr_args)). }
  set (near := old_prefix ++ lift_context #|E| 0 nonuniform ++ E).
  assert (near_shape : Γ = (near ++ uniform) ++ functions).
  { unfold Γ. rw app_assoc. f_equal. change (ctx ++ outer = near ++ uniform). rewrite ambient_shape.
    unfold near. now rewrite !app_assoc. }
  assert (near_count : #|near| = S nindices + #|E| + #|nonuniform|).
  { unfold near. rw !length_app lift_context_length prefix_count. unfold nindices. lia. }
  assert (params_closed : closed_ctx (nonuniform ++ uniform)).
  { rw -partition. rw closedn_subst_instance_context.
    exact (declared_inductive_closed_params (wfΣ := wfΣ) (ind := mkInd kn i) (proj1 ctor_declared)). }
  pose proof (constructor_indices_closed_instantiated Σ kn i k mib component ctor u uniform nonuniform
    wfΣ ctor_declared partition) as index_closed.
  pose proof (constructor_branch_arguments_common_image (mkInd kn i) k u fields near uniform nonuniform
    #|E| (S nindices) nargs (subst_instance u ctor.(cstr_indices)) p.(pparams)
    (to_extended_list ctor.(cstr_args)) nonuniform_assumptions params_closed) as images.
  rw subst_instance_length in index_closed.
  specialize (images index_closed fields_count near_count).
  assert (params_eq' : p.(pparams) = context_arguments uniform
    (#|E| + S nindices + #|nonuniform|) ++ context_arguments nonuniform (S nindices)).
  { now rw -prefix_count. }
  specialize (images params_eq').
  assert (prefix_length : #|generator_prefix| =
    #|ctx| + #|ctors|).
  { unfold generator_prefix. rw !length_app. lia. }
  assert (image : inst (unfold_local_definitions (fields ++ Γ))
    (mkApps (tRel (nargs + (#|generator_prefix| + (#|mib.(ind_bodies)| - S i))))
      (app_spine (lift_context nargs 0
        (eliminator_argument_context kn u i component uniform nonuniform
          (#|generator_prefix| + #|mib.(ind_bodies)|) nAnon))
        (Sort.super s) (tSort s)
        (context_arguments nonuniform (nargs + S nindices) ++ canonical_indices ++ [node]))) =
    inst (unfold_local_definitions (fields ++ Γ)) method_type).
  { unfold method_type, generated_branch_method_type.
    fold nindices nargs fields ctx. rw -prefix_length.
    rw !inst_mkApps !inst_app_spine. f_equal. f_equal.
    unfold canonical_indices, node. rw universe partition.
    rw near_shape (app_assoc fields (near ++ uniform) functions).
    have function_assumptions : assumption_context functions by apply generated_functions_are_assumptions.
    set (env := fields ++ near ++ uniform).
    have remove_functions : forall ts,
      map (inst (unfold_local_definitions (env ++ functions))) ts =
        map (inst (unfold_local_definitions env)) ts.
    { intro ts. apply map_ext. apply inst_ext. now apply unfold_append_assumptions. }
    rw !remove_functions. unfold env.
    rw extra_count in images. rw field_variables. exact images. }

  split; [exact canonical_local|].
  exact (branch_typing_from_common_unfolded_image Σ (B ++ Γ) (fields ++ Γ) br.(bbody)
    branch_type.2 _ method_type s wfΣ canonical_local working_local contexts beta
    method_typed method_sorted image).
Qed.

(** Unfold the projected method type to the expected branch result type. *)
Local Lemma generated_branch_method_type_projection_normalization kn u mib s uniform nonuniform
    (ctors : context) i component k ctor before after method_decl :
  let nindices := #|P.get_indices u component| in
  let original := subst_instance u ctor.(cstr_args) in
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra
    #|nonuniform| original) in
  let ctx := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  let insertion := S (#|fields| + #|ctx| + #|after|) in
  let source_extra := #|before| + #|mib.(ind_bodies)| in
  ctors = after ++ method_decl :: before ->
  mkApps (tRel (insertion + (#|before| + (#|mib.(ind_bodies)| - S i))))
    (app_spine (lift_context insertion 0
      (eliminator_argument_context kn u i component uniform nonuniform source_extra nAnon))
      (Sort.super s) (tSort s)
      (context_arguments nonuniform (#|fields| + S nindices) ++
        map (fun t => inst (unfold_local_definitions fields)
          (lift (S nindices) #|original| (lift extra (#|original| + #|nonuniform|) t)))
          (subst_instance u ctor.(cstr_indices)) ++
        [tConstruct (mkInd kn i) k u
          ((context_arguments uniform (insertion + source_extra) ++
            context_arguments nonuniform (#|fields| + S nindices)) ++
            context_arguments fields 0)])) =
  generated_branch_method_type kn u mib s uniform nonuniform ctors i component k ctor.
Proof.
  intros nindices original extra fields ctx insertion source_extra methods_partition.
  set (nargs := #|ctor.(cstr_args)|).
  assert (original_count : #|original| = nargs).
  { unfold original, nargs. now rw subst_instance_length. }
  assert (fields_count : #|fields| = nargs).
  { unfold fields. now rw !(lift_context_length _ _ _) original_count. }
  assert (context_count : #|ctx| = #|nonuniform| + S nindices).
  { unfold ctx. rw make_return_context_length. fold nindices. lia. }
  assert (before_offset : insertion + #|before| = nargs + (#|ctx| + #|ctors|)).
  { pose proof (f_equal (@length context_decl) methods_partition) as count.
    rw length_app in count. cbn [length] in count. unfold insertion. lia. }
  assert (parameter_offset : insertion + source_extra = extra + S nindices + nargs + #|nonuniform|).
  { unfold source_extra, extra. lia. }
  assert (shifted_context : lift_context insertion 0
      (eliminator_argument_context kn u i component uniform nonuniform source_extra nAnon) =
      lift_context nargs 0 (eliminator_argument_context kn u i component uniform nonuniform
        (#|ctx| + #|ctors| + #|mib.(ind_bodies)|) nAnon)).
  { apply lift_eliminator_argument_context_same. unfold source_extra. lia. }
  unfold generated_branch_method_type.
  fold nindices nargs extra fields ctx.
  rw original_count fields_count parameter_offset shifted_context.
  replace (insertion + (#|before| + (#|mib.(ind_bodies)| - S i))) with
    (nargs + (#|ctx| + #|ctors| + (#|mib.(ind_bodies)| - S i))) by lia.
  reflexivity.
Qed.

(** Type the generated method application at the expected case branch type. *)
Lemma generated_branch_method_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    kn u mib s
    uniform nonuniform ctors types i component out p branches k ctor br :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let ctx := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  let functions := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  let Γ := ctx ++ outer ++ functions in
  let ci := {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |} in
  let nindices := #|P.get_indices u component| in
  let fields := PCUICEnvironment.lift_context (S nindices) 0
    (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + #|ctors|)
      #|nonuniform| (subst_instance u ctor.(cstr_args))) in
  let T := generated_branch_method_type kn u mib s uniform nonuniform ctors i component k ctor in
  wf Σ -> declared_minductive Σ kn mib ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib ->
  parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
  assumption_context uniform -> assumption_context outer -> wf_local Σ outer ->
  indices_without_lets mib = true ->
  recursive_instances_are_abstract kn mib ->
    consistent_instance_ext Σ mib.(ind_universes) u -> wf_sort Σ s ->
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 [] = Some ctors ->
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  nth_error mib.(ind_bodies) i = Some component -> wf_local Σ Γ ->
  P.make_case kn u mib s i component uniform nonuniform #|ctors| outer Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  nth_error component.(ind_ctors) k = Some ctor -> nth_error branches k = Some br ->
  wf_local Σ (fields ++ Γ) ->
  typing Σ (fields ++ Γ) br.(bbody) T × typing Σ (fields ++ Γ) T (tSort s).
Proof.
  intros outer ctx functions Γ ci nindices fields T wfΣ declared formed source_parameter_lets
    uniform_assumptions outer_assumptions outer_wf source_index_lets source_recursive_instances instance
    sorted split methods returns
    selected local generated shape ctor_at branch_at working_local.
  set (preds := P.make_pred_context kn u mib s uniform nonuniform) in *.
  set (extra := #|mib.(ind_bodies)| + #|ctors|).
  set (raw := subst_instance u ctor.(cstr_args)).
  set (indices := subst_instance u ctor.(cstr_indices)).
  assert (ctx_count : #|ctx| = #|nonuniform| + nindices + 1).
  { unfold ctx. rw make_return_context_length. fold nindices. lia. }
  destruct (generated_case_branch_data kn u mib s i component uniform nonuniform #|ctors| outer Γ
    out ci p branches k ctor br generated shape ctor_at branch_at)
    as [values [call [computed [applied [branch_cache branch_body]]]]].
  fold nindices in computed, applied. rw context_arguments_length in computed.
  rw -ctx_count in computed, applied.
  fold fields in computed, applied.
  set (position := #|fields| + #|ctx| +
    (#|ctors| - S (constructor_offset mib i + k))).
  change (apply_rel (fields ++ Γ) position
    (context_arguments nonuniform (#|fields| + S nindices) ++ values) = Some call) in applied.
  pose proof (constructors_nth mib i component k ctor selected ctor_at) as enumerated.
  destruct (make_ctor_context_lookup kn u mib s uniform nonuniform preds (P.constructors mib)
    0 [] ctors (constructor_offset mib i + k) i k ctor eq_refl methods enumerated)
    as [before [after [ty [partition [before_count [after_count made]]]]]].
  cbn [Nat.add] in before_count, made. rw -before_count in made.
  destruct (make_type_ctor_data kn u mib s i k ctor uniform nonuniform #|before|
    (before ++ preds ++ uniform) ty made)
    as [method_fields [positions [walk [motive [predicate_made method_type]]]]].
  rw context_arguments_length in walk.
  set (source_extra := #|mib.(ind_bodies)| + #|before|) in *.
  set (source_nonuniform := PCUICEnvironment.lift_context source_extra 0 nonuniform) in *.
  set (method_context := method_fields ++ source_nonuniform).
  set (method_decl := vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1).
  set (base := before ++ preds ++ uniform).
  assert (method_local : wf_local Σ (method_decl :: base)).
  { unfold method_decl, base. pose proof outer_wf as outer_local.
    unfold outer, body_outer in outer_local. fold preds in outer_local.
    rw partition -app_assoc in outer_local. exact (All_local_env_app_inv outer_local).1. }
  destruct (All_local_env_tip method_local).2 as [_ [r [method_sorted [[sort_eq relevance]]]]].
  cbn in sort_eq. subst r.
  cbn in method_sorted. rw method_type in method_sorted.
  fold method_context in method_sorted.
  pose proof (closed_products_body_sorting Σ base method_context s motive.(annotated_value)
    wfΣ method_sorted) as motive_sorted.
  pose proof (typing_wf_local motive_sorted) as source_local.
  unfold method_context, base in source_local. rw -app_assoc in source_local.
  destruct (compute_args_fix_substitution Σ kn u mib s uniform nonuniform ctors types
    i component k ctor values before after method_decl method_fields positions wfΣ declared formed
      source_parameter_lets uniform_assumptions outer_assumptions outer_wf source_index_lets
      source_recursive_instances instance
    sorted split methods returns selected ctor_at partition walk source_local working_local computed)
    as [sub [spine projected]].
  set (insertion := S (#|fields| + #|ctx| + #|after|)) in *.
  assert (pointer : position = #|fields| + #|ctx| + #|after|).
  { unfold position. unfold constructor_offset in after_count.
    pose proof (f_equal (@length context_decl) partition) as count.
    rw length_app in count. cbn [length] in count. lia. }
  assert (insertion_pointer : insertion = S position) by (unfold insertion; lia).
  assert (found : nth_error (fields ++ Γ) position = Some method_decl).
  { rw pointer. unfold Γ, outer, body_outer. fold preds functions.
    rw partition -!app_assoc.
    replace (#|fields| + #|ctx| + #|after|) with
      #|fields ++ ctx ++ after| by (rw !length_app; lia).
    transitivity (nth_error ((fields ++ ctx ++ after) ++ method_decl :: (base ++ functions))
      #|fields ++ ctx ++ after|).
    - unfold method_decl, base. f_equal. now rw -!app_assoc.
    - rw nth_error_app_ge; [lia|]. rw Nat.sub_diag. reflexivity. }
  assert (application : isApp motive.(annotated_value) = true).
  { exact (make_pred_isApp _ _ _ _ _ _ predicate_made). }
  assert (found_closed : nth_error (fields ++ Γ) position =
    Some (vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s))
      (it_sort_of_prod method_context s)
      (it_mkProd_or_LetIn method_context s motive.(annotated_value)))).
  { unfold method_decl in found. rw method_type in found. exact found. }
  unfold typed_telescope_substitution in spine.
  fold insertion method_context in spine.
  assert (call_typed : typing Σ (fields ++ Γ) call.(annotated_value) call.(annotated_type)).
  { eapply (apply_rel_closed_method_typing Σ (fields ++ Γ) position _ method_context s
      motive.(annotated_value) _ call wfΣ working_local application found_closed).
    - now rw -insertion_pointer.
    - exact applied. }
  pose proof (closed_method_lift_decompose method_context s motive.(annotated_value)
    (S position) application) as decomposed.
  destruct (apply_rel_result_substitution _ _ _ _ _ _ _ _ found_closed decomposed applied)
    as [call_sub [call_substituted call_type]].
  rw -insertion_pointer in call_substituted, call_type.
  pose proof (context_subst_fun call_substituted spine.2) as same_sub.
  rw same_sub in call_type.
  assert (sub_count : #|sub| = #|method_context|).
  { pose proof (context_subst_length spine.2) as count. now rw lift_context_length in count. }
  set (target_prefix := fields ++ ctx ++ after ++ [method_decl]).
  assert (target_partition : fields ++ Γ = target_prefix ++ (base ++ functions)).
  { unfold Γ, outer, body_outer, target_prefix, base. fold functions preds.
    rw partition -!app_assoc. cbn [app]. reflexivity. }
  assert (target_prefix_count : #|target_prefix| = insertion).
  { unfold target_prefix, insertion. rw !length_app. cbn [length]. lia. }
  assert (method_sorted_full : typing Σ (base ++ functions)
    (it_mkProd_or_LetIn method_context s motive.(annotated_value))
    (tSort (it_sort_of_prod method_context s))).
  { pose proof (All_local_env_app_inv (All_local_env_app_inv local).1).1 as functions_wf.
    exact (typing_append_closed Σ _ functions _ _ wfΣ functions_wf method_sorted). }
  assert (call_sorted : typing Σ (fields ++ Γ) call.(annotated_type) (tSort s)).
  { rw call_type.
    pose proof (instantiate_closed_product_body_sorting Σ (base ++ functions) target_prefix method_context s
      motive.(annotated_value) _ sub wfΣ ltac:(now rw -target_partition) method_sorted_full
      ltac:(rw target_prefix_count -target_partition; exact spine.1)
      ltac:(rw target_prefix_count; exact spine.2)) as result_sorted.
    now rw -target_partition target_prefix_count in result_sorted. }
  assert (source_count : #|source_nonuniform| = #|nonuniform|).
  { exact (lift_context_length _ _ _). }
  assert (positions_count : #|positions| = #|raw|).
  { destruct (make_args_and_rec_calls_positions kn mib s (context_assumptions uniform)
      (#|nonuniform| + #|before|) (source_nonuniform ++ base)
      (List.rev (PCUICEnvironment.lift_context source_extra #|nonuniform| raw)) [] [] method_fields positions
      ltac:(constructor) walk) as [count _].
    cbn [length] in count. rw Nat.add_0_r List.length_rev (lift_context_length _ _ _) in count.
    exact count. }
  assert (fields_count : #|fields| = #|raw|).
  { unfold fields. now rw !(lift_context_length _ _ _). }
  assert (field_arguments : context_arguments raw 0 = context_arguments fields 0).
  { unfold fields. now rw !context_arguments_lift. }
  assert (insertion_size : insertion + (#|before| + #|mib.(ind_bodies)|) =
    #|fields| + #|nonuniform| + S nindices + extra).
  { pose proof (f_equal (@length context_decl) partition) as count.
    rw length_app in count. cbn [length] in count. unfold insertion, extra. lia. }
  pose proof (make_pred_method_conclusion_projection kn u mib s uniform nonuniform method_fields
    source_nonuniform before i component raw fields positions indices motive sub insertion nindices extra k
    source_count ltac:(now unfold method_context in sub_count) positions_count fields_count
    field_arguments insertion_size selected projected) as projection.
  cbn beta zeta in projection.
  replace (#|before| + #|mib.(ind_bodies)|) with source_extra in projection by (unfold source_extra; lia).
  assert (method_predicate : P.make_pred
      ((method_fields ++ source_nonuniform) ++ before ++ preds ++ uniform)
      (#|method_fields ++ source_nonuniform| + #|before| + (#|mib.(ind_bodies)| - S i))
      (context_arguments nonuniform #|method_fields|)
      (map (fun t => P.relocate_fields positions #|method_fields|
        (lift source_extra (#|raw| + #|nonuniform|) t)) indices)
      (tConstruct (mkInd kn i) k u
        ((context_arguments uniform (#|method_fields| + #|nonuniform| + source_extra) ++
          context_arguments nonuniform #|method_fields|) ++
          List.rev (flat_map (fun di => match di.1.(decl_body) with
            None => [tRel di.2] | Some _ => [] end) (combine raw positions)))) = Some motive).
  { rw -app_assoc length_app source_count.
    exact predicate_made. }
  specialize (projection method_predicate).
  rw -sub_count in call_type. rw projection in call_type.
  assert (target_type : call.(annotated_type) = T).
  { rw call_type.
    replace source_extra with (#|before| + #|mib.(ind_bodies)|) by (unfold source_extra; lia).
    exact (generated_branch_method_type_projection_normalization kn u mib s uniform nonuniform
      ctors i component k ctor before after method_decl partition). }
  rw target_type in call_typed, call_sorted. rw branch_body. exact (call_typed, call_sorted).
Qed.

End BranchResults.

(** ** 6.11. Assemble case and fixpoint typing *)
Module Export Cases.
(** Predicate and branch certificates assembled into typed fixpoint bodies. *)

Section CaseCertificates.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (Σ : global_env_ext)
    kn u mib s
  (wfΣ : wf Σ) (declared : declared_minductive Σ kn mib)
  (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    (source_parameter_lets : parameters_without_lets 0 (List.rev mib.(ind_params)) = true)
    (source_index_lets : indices_without_lets mib = true)
    (source_finite : mib.(ind_finite) = Finite)
    (source_recursive_instances : recursive_instances_are_abstract kn mib)
  (instance : consistent_instance_ext Σ mib.(ind_universes) u)
  (sorted : wf_sort Σ s)
  (permitted : forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s)
    mib.(ind_bodies) = true)
  (no_eta : All (fun component => eta_record component = false) mib.(ind_bodies)).

(** Type the generated case predicate and its cached context. *)
Local Lemma generated_case_predicate_typing uniform nonuniform ctors types i component out p branches :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let ctx := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  let functions := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  let Γ := ctx ++ outer ++ functions in
  let ci := {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |} in
  let predctx := case_predicate_context ci.(ci_ind) mib component p in
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 [] = Some ctors ->
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  nth_error mib.(ind_bodies) i = Some component -> assumption_context uniform -> assumption_context outer
    -> wf_local Σ outer ->
  wf_local Σ (ctx ++ outer) -> wf_local Σ Γ ->
  P.make_case kn u mib s i component uniform nonuniform #|ctors| outer Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  typing Σ (predctx ++ Γ) p.(preturn) (tSort s) ×
  typing Σ Γ (tRel 0) (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s
    mib component p.(pindices) predctx.
Proof using wfΣ declared formed instance sorted permitted no_eta gcc source_parameter_lets
  source_index_lets source_finite.
  intros outer ctx functions Γ ci predctx split methods returns selected uniform_assumptions
    outer_assumptions outer_wf raw_local local generated shape.
  set (indices := P.get_indices u component).
  set (nindices := #|indices|).
  set (ninds := #|mib.(ind_bodies)|).
  set (extra := ninds + #|ctors|).
  set (depth := #|nonuniform| + nindices + 1).
  set (params := context_arguments uniform (extra + depth) ++
    context_arguments nonuniform (S nindices)).
  set (pred_indices := PCUICEnvironment.lift_context (S nindices) 0
    (PCUICEnvironment.lift_context extra #|nonuniform| indices)).
  set (pred_ctx := vass (mkBindAnn nAnon component.(ind_relevance))
    (subst_instance_sort u component.(ind_sort))
    (tInd (mkInd kn i) u (map (lift0 nindices) params ++
      context_arguments pred_indices 0)) :: pred_indices).
  pose proof (generated_case_data kn u mib s i component uniform nonuniform
    #|ctors| outer Γ out ci p branches generated shape) as data.
  fold indices nindices ninds extra depth params pred_indices pred_ctx in data.
  destruct data as [pred_return [result data]].
  destruct data as [ci_eq data].
  destruct data as [predicate_made data].
  destruct data as [return_eq data].
  destruct data as [params_eq data].
  destruct data as [indices_eq data].
  destruct data as [universe data].
  destruct data as [sort_eq data].
  destruct data as [cache data].
  destruct data as [result_made data].
  destruct data as [type_eq data].
  rename data into result_sort.
  set (E := ctors ++ P.make_pred_context kn u mib s uniform nonuniform).
  assert (extra_count : #|E| = extra).
  { unfold E, extra. rw !length_app make_pred_context_length. unfold ninds. lia. }
  set (old_prefix := vass (mkBindAnn (nNamed "x") component.(ind_relevance))
    (subst_instance_sort u component.(ind_sort))
    (P.make_ind kn u i uniform nonuniform indices extra) ::
      PCUICEnvironment.lift_context extra #|nonuniform| indices).
  assert (prefix_count : #|old_prefix| = S nindices).
  { unfold old_prefix. cbn [length]. now rw (lift_context_length _ _ _). }
  assert (ambient_shape : ctx ++ outer = old_prefix ++ lift_context #|E| 0 nonuniform ++ E ++ uniform).
  { rw extra_count. unfold ctx, outer, body_outer,
      P.make_return_context, old_prefix, E.
    fold indices ninds extra.
    cbn [app]. now rw -!app_assoc. }
  assert (E_local : wf_local Σ (E ++ uniform)).
  { unfold E. rw -!app_assoc. exact outer_wf. }
  assert (ambient : wf_local Σ (old_prefix ++ lift_context #|E| 0 nonuniform ++ E ++ uniform)).
  { now rw -ambient_shape. }
  assert (parameters : p.(pparams) =
    context_arguments uniform (#|E| + #|old_prefix| + #|nonuniform|) ++
      context_arguments nonuniform #|old_prefix|).
  { rw params_eq extra_count prefix_count. unfold params, depth. f_equal. f_equal. lia. }
  pose proof (generated_predicate_context_conversion_both Σ kn mib i component u uniform nonuniform
    E old_prefix p wfΣ (conj declared selected) instance
    (get_params_sep_partition _ _ _ _ _ split) E_local ambient cache universe parameters)
    as [predicate_local [working_local related]].
  rw -ambient_shape in predicate_local, working_local, related.
  change (wf_local Σ (predctx ++ (ctx ++ outer))) in predicate_local.
  assert (raw_indices_count : #|component.(ind_indices)| = nindices).
  { unfold nindices, indices, P.get_indices. symmetry. apply subst_instance_length. }
  rw raw_indices_count params_eq extra_count prefix_count in working_local, related.

  change (wf_local Σ (pred_ctx ++ (ctx ++ outer))) in working_local.
  change (conv_ctx_rel (Σ := Σ) (ctx ++ outer) predctx pred_ctx) in related.
  have functions_local := (All_local_env_app_inv (All_local_env_app_inv local).1).1.
  destruct (branch_context_append Σ (ctx ++ outer) predctx pred_ctx functions wfΣ raw_local
    functions_local predicate_local working_local related) as [predicate_full [working_full related_full]].
  rewrite <-(app_assoc ctx outer functions) in predicate_full, working_full, related_full.
  fold Γ in predicate_full, working_full, related_full.
  clear predicate_local working_local related.
  rename predicate_full into predicate_local, working_full into working_local, related_full into related.
  assert (pred_value : typing Σ (pred_ctx ++ Γ) (tRel 0)
    (tInd (mkInd kn i) u
      (context_arguments uniform (S nindices + extra + depth) ++
        context_arguments nonuniform (S nindices + S nindices) ++
        context_arguments indices 1))).
  { pose proof (type_Rel Σ (pred_ctx ++ Γ) 0
      (vass (mkBindAnn nAnon component.(ind_relevance))
        (subst_instance_sort u component.(ind_sort))
        (tInd (mkInd kn i) u (map (lift0 nindices) params ++
          context_arguments pred_indices 0))) working_local eq_refl) as value.
    cbn [decl_type vass lift] in value. unfold params in value.
    rw !map_app in value. unfold pred_indices in value.
    rw !context_arguments_lift in value.
    rw !lift_context_arguments_above in value; try lia.
    replace (1 + (nindices + (extra + depth))) with (S nindices + extra + depth)
      in value by lia.
    replace (1 + (nindices + S nindices)) with (S nindices + S nindices)
      in value by lia.
    rw -app_assoc in value. exact value. }
  assert (ctx_count : #|ctx| = depth).
  { unfold ctx. rw make_return_context_length. unfold depth, nindices, indices. lia. }
  assert (pred_count : #|pred_ctx| = S nindices).
  { unfold pred_ctx. cbn [length]. unfold pred_indices.
    now rw !(lift_context_length _ _ _). }
  set (pred_prefix := pred_ctx ++ ctx ++ ctors).
  assert (pred_prefix_count : #|pred_prefix| = S nindices + depth + #|ctors|).
  { unfold pred_prefix. rw !length_app pred_count ctx_count. lia. }
  assert (pred_prefix_context :
    pred_prefix ++ P.make_pred_context kn u mib s uniform nonuniform ++ (uniform ++ functions) = pred_ctx
      ++ Γ).
  { unfold pred_prefix, Γ, outer, body_outer. now rw -!app_assoc. }
  pose proof (make_pred_inductive_value_at_suffix Σ kn u mib s uniform nonuniform pred_prefix (uniform ++
    functions)
    i component (context_arguments nonuniform (S nindices + S nindices))
    (context_arguments indices 1) (tRel 0) pred_return wfΣ declared selected
    (get_params_sep_partition _ _ _ _ _ split)
    uniform_assumptions) as apply_pred.
  cbn beta zeta in apply_pred.
  rw pred_prefix_context pred_prefix_count in apply_pred.
  fold ninds in apply_pred.
  replace (S nindices + depth + #|ctors| + ninds)
    with (S nindices + extra + depth) in apply_pred by (unfold extra; lia).
  replace (S nindices + depth + #|ctors| + (ninds - S i))
    with (depth + #|ctors| + (ninds - S i) + S nindices)
    in apply_pred by lia.
  pose proof (apply_pred pred_value predicate_made) as return_working.
  assert (return_typed : typing Σ (predctx ++ Γ) p.(preturn) (tSort s)).
  { rw return_eq. eapply context_conversion_typing;
      [|exact predicate_local|exact return_working].
    exact (conv_ctx_rel_to_conv_ctx Σ Γ _ _ local related). }
  assert (scrutinee : typing Σ Γ (tRel 0)
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))).
  { pose proof (return_context_scrutinee_typing Σ kn u i component uniform nonuniform
      extra (outer ++ functions) local) as value.
    fold indices in value.
    replace (extra + #|nonuniform| + #|indices| + 1) with (extra + depth)
      in value by (unfold depth, nindices; lia).
    cbn [ci_ind]. rw universe params_eq indices_eq. unfold params.
    rw -app_assoc. exact value. }
  split; [exact return_typed|]. split; [exact scrutinee|].
  constructor.
  - reflexivity.
  - eapply declaration_cache_wf_predicate; [exact cache|].
    rw params_eq. unfold params. rw length_app !context_arguments_length.
    exact (proj2 (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
      (count_uniform_parameters_bound _ _) split)).
  - now rw universe.
  - exact predicate_local.
  - cbn [ci_ind]. rw cache. reflexivity.
  - exact (nth_error_forallb selected permitted).
  - reflexivity.
  - exact (typed_inductive_arguments Σ Γ (mkInd kn i) p.(puinst)
      (p.(pparams) ++ p.(pindices)) (tRel 0) mib component wfΣ
      (conj declared selected) scrutinee).2.
  - rw (source_finite). reflexivity.
  - exact (nth_error_all selected no_eta).
  - reflexivity.
  - exact sort_eq.
Qed.

(** Type the generated branch for a selected constructor. *)
Local Lemma constructor_branch_typing uniform nonuniform ctors types i component out p branches k ctor br :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let ctx := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  let functions := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  let Γ := ctx ++ outer ++ functions in
  let ci := {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |} in
  let predctx := case_predicate_context ci.(ci_ind) mib component p in
  let motive := case_motive predctx p in
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 [] = Some ctors ->
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  nth_error mib.(ind_bodies) i = Some component -> assumption_context uniform -> assumption_context outer
    -> wf_local Σ outer ->
  wf_local Σ (ctx ++ outer) -> wf_local Σ Γ ->
  P.make_case kn u mib s i component uniform nonuniform #|ctors| outer Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  typing Σ (predctx ++ Γ) p.(preturn) (tSort s) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s
    mib component p.(pindices) predctx ->
  nth_error component.(ind_ctors) k = Some ctor -> nth_error branches k = Some br ->
  let branch_type := case_branch_type ci.(ci_ind) mib component p br motive k ctor in
  wf_local Σ (branch_type.1 ++ Γ) ×
  typing Σ (branch_type.1 ++ Γ) br.(bbody) branch_type.2 ×
  typing Σ (branch_type.1 ++ Γ) branch_type.2 (tSort s).
Proof using wfΣ declared formed instance sorted permitted no_eta gcc source_parameter_lets
  source_index_lets source_recursive_instances.
  intros outer ctx functions Γ ci predctx motive split methods returns selected uniform_assumptions
    outer_assumptions outer_wf raw_local local generated shape
    predicate_typed side ctor_at branch_at branch_type.
  eapply (generated_constructor_branch_from_method Σ kn u mib s uniform nonuniform ctors types
    i component out p branches k ctor br wfΣ declared formed
      (FixpointWellformed.parameters_without_lets_weaken _ _ source_parameter_lets) source_index_lets
      instance split returns selected
    raw_local local generated shape predicate_typed side ctor_at branch_at).
  intro working_local.
  exact (generated_branch_method_typing Σ kn u mib s uniform nonuniform ctors types
    i component out p branches k ctor br wfΣ declared formed source_parameter_lets uniform_assumptions
      outer_assumptions outer_wf source_index_lets source_recursive_instances instance sorted split methods
    returns selected local generated shape ctor_at branch_at working_local).
Qed.

End CaseCertificates.

Section BranchCertificates.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (Σ : global_env_ext)
    kn u mib s
  (wfΣ : wf Σ) (declared : declared_minductive Σ kn mib)
  (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    (source_parameter_lets : parameters_without_lets 0 (List.rev mib.(ind_params)) = true)
    (source_index_lets : indices_without_lets mib = true)
    (source_recursive_instances : recursive_instances_are_abstract kn mib)
  (instance : consistent_instance_ext Σ mib.(ind_universes) u)
  (sorted : wf_sort Σ s)
  (permitted : forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s)
    mib.(ind_bodies) = true)
  (no_eta : All (fun component => eta_record component = false) mib.(ind_bodies)).

(** Assemble typing certificates for every generated constructor branch. *)
Local Lemma generated_case_branches_typing uniform nonuniform ctors types i component out p branches :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let ctx := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  let functions := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  let Γ := ctx ++ outer ++ functions in
  let ci := {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |} in
  let predctx := case_predicate_context ci.(ci_ind) mib component p in
  let motive := case_motive predctx p in
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 [] = Some ctors ->
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  nth_error mib.(ind_bodies) i = Some component -> assumption_context uniform -> assumption_context outer
    -> wf_local Σ outer ->
  wf_local Σ (ctx ++ outer) -> wf_local Σ Γ ->
  P.make_case kn u mib s i component uniform nonuniform #|ctors| outer Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches ->
  typing Σ (predctx ++ Γ) p.(preturn) (tSort s) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s
    mib component p.(pindices) predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s mib component motive branches.
Proof.
  intros outer ctx functions Γ ci predctx motive split methods returns selected uniform_assumptions
    outer_assumptions outer_wf raw_local local generated shape predicate_typed side.
  constructor.
  - eapply generated_case_wf_branches; eassumption.
  - apply All2i_from_nth_error.
    + symmetry. eapply generated_case_branches_length; eassumption.
    + intros k ctor br ctor_at branch_at. cbn [Nat.add]. split.
      * assert (cache : br.(bcontext) = cstr_branch_context (mkInd kn i) mib ctor).
        { destruct (generated_case_cache_shape _ _ _ _ _ _ _ _ _ _ _ _ generated)
            as [p' [branches' [same [_ [_ [_ caches]]]]]].
          rw shape in same. injection same as <- <-.
          destruct (caches k br branch_at) as [ctor' [found cache]].
          rw ctor_at in found. injection found as <-. exact cache. }
        rw cache. reflexivity.
      * exact (constructor_branch_typing Σ kn u mib s wfΣ declared formed
        source_parameter_lets source_index_lets source_recursive_instances instance sorted
          permitted no_eta uniform nonuniform ctors types i component out p branches k ctor br
          split methods returns selected uniform_assumptions outer_assumptions outer_wf raw_local local
            generated shape predicate_typed side ctor_at branch_at).
Qed.
End BranchCertificates.

(** Assemble the case certificates into the complete mutual block from
    source formation and the generator's computation equations. *)
Section GeneratedBodies.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (Σ : global_env_ext)
    kn u mib s
  (wfΣ : wf Σ) (declared : declared_minductive Σ kn mib)
  (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    (source_parameter_lets : parameters_without_lets 0 (List.rev mib.(ind_params)) = true)
    (source_index_lets : indices_without_lets mib = true)
    (source_finite : mib.(ind_finite) = Finite)
    (source_recursive_instances : recursive_instances_are_abstract kn mib)
  (instance : consistent_instance_ext Σ mib.(ind_universes) u)
  (sorted : wf_sort Σ s)
  (permitted : forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s)
    mib.(ind_bodies) = true)
  (no_eta : All (fun component => eta_record component = false) mib.(ind_bodies)).

(** Combine the predicate and branch certificates into typing of the generated case. *)
Local Lemma make_case_typing uniform nonuniform ctors types i component out :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let ctx := P.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
  let functions := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  let Γ := ctx ++ outer ++ functions in
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 [] = Some ctors ->
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  nth_error mib.(ind_bodies) i = Some component -> assumption_context uniform -> assumption_context outer
    -> wf_local Σ outer ->
  wf_local Σ (ctx ++ outer) -> wf_local Σ Γ ->
  P.make_case kn u mib s i component uniform nonuniform #|ctors| outer Γ = Some out ->
  typing Σ Γ out.(annotated_value) out.(annotated_type) ×
  typing Σ Γ out.(annotated_type) (tSort out.(annotated_sort)).
Proof.
  intros outer ctx functions Γ split methods returns selected uniform_assumptions outer_assumptions
    outer_wf raw_local local generated.
  destruct (generated_case_view _ _ _ _ _ _ _ _ _ _ _ _ generated)
    as [p [branches shape]].
  destruct (generated_case_predicate_typing Σ kn u mib s wfΣ declared formed source_parameter_lets
    source_index_lets source_finite instance sorted
    permitted no_eta uniform nonuniform ctors types i component out p branches
    split methods returns selected uniform_assumptions outer_assumptions outer_wf raw_local local
      generated shape) as [predicate_typed [scrutinee_typed side]].
  pose proof (generated_case_branches_typing Σ kn u mib s wfΣ declared formed
    source_parameter_lets source_index_lets source_recursive_instances instance sorted
    permitted no_eta uniform nonuniform ctors types i component out p branches
    split methods returns selected uniform_assumptions outer_assumptions outer_wf raw_local local
      generated shape predicate_typed side) as branches_typed.
  set (prefix := ctx ++ ctors).
  assert (prefix_length : #|prefix| = #|nonuniform| + #|P.get_indices u component| + 1 + #|ctors|).
  { pose proof (return_types_length _ _ _ _ _ _ _ _ returns) as count.
    unfold prefix, ctx. rw !length_app make_return_context_length. lia. }
  assert (raw_indices : assumption_context component.(ind_indices)).
  { apply assumption_context_of_boolean. eapply indices_without_lets_component;
      [exact (source_index_lets)|exact selected]. }
  assert (suffix : assumption_context (P.get_indices u component ++ nonuniform)).
  { apply assumption_context_of_boolean. unfold P.get_indices.
    rw assumption_context_app assumption_context_instance.
    pose proof (indices_without_lets_component _ _ (source_index_lets)
      selected) as indices.
    destruct (get_params_sep_shape _ _ _ _ _ (local_parameter_count formed)
      (FixpointWellformed.parameters_without_lets_weaken _ _ source_parameter_lets) split) as [parameters _].
    now rw indices parameters. }
  pose proof (generated_case_result_conversion Σ kn u mib s i component uniform nonuniform
    #|ctors| outer prefix (uniform ++ functions) out
    {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |}
    p branches) as conversion.
  cbn beta zeta in conversion.
  have Γshape : prefix ++ P.make_pred_context kn u mib s uniform nonuniform ++ (uniform ++ functions) = Γ.
  { unfold prefix, Γ, outer, body_outer. now rw -!app_assoc. }
  rw Γshape in conversion.
  destruct (conversion wfΣ declared selected (get_params_sep_partition _ _ _ _ _ split)
    raw_indices suffix prefix_length generated shape predicate_typed side scrutinee_typed)
    as [result_sorted converted].
  pose proof (case_type_sorting (wfΣ := wfΣ)
    (ci := {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |})
    (md := mib) (id := component) (ps := s) (p := p) (conj declared selected)
    predicate_typed side scrutinee_typed) as case_sorted.
  pose proof (type_Case Σ Γ
    {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |} p (tRel
      0) branches p.(pindices) s mib component
    (conj declared selected) predicate_typed scrutinee_typed
    (case_side_conditions_c_of side) (case_branch_typing_c_of branches_typed) case_sorted) as typed.
  destruct (make_case_result _ _ _ _ _ _ _ _ _ _ _ _ generated) as [result [_ [_ sort_eq]]].
  split.
  - rw shape. eapply type_Conv; [exact typed|exact result_sorted|exact converted].
  - rw sort_eq. exact result_sorted.
Qed.

(** Close the generated case under its lambda telescope to type one definition. *)
Local Lemma generated_definition_typing uniform nonuniform ctors types i component ty out :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let shared := lift_context #|mib.(ind_bodies)| 0 outer in
  let ctx := body_component_context kn u mib s uniform nonuniform ctors i component in
  let F := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 [] = Some ctors ->
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  nth_error mib.(ind_bodies) i = Some component -> nth_error types i = Some ty ->
  assumption_context uniform -> assumption_context outer -> wf_local Σ outer -> wf_local Σ F ->
  P.make_case kn u mib s i component uniform nonuniform #|ctors| shared (ctx ++ shared ++ F) = Some out ->
  typing Σ F (close_lambdas shared (close_lambdas ctx out)).(annotated_value)
    (close_prods outer ty.2 ty.1).1.
Proof.
  intros outer shared ctx F split methods returns selected type_at
    uniform_assumptions outer_assumptions local functions_local made.
  set (preds := P.make_pred_context kn u mib s uniform nonuniform).
  set (inner := P.make_return_context kn u i component uniform nonuniform
    (#|mib.(ind_bodies)| + #|ctors|)).
  have raw_local : wf_local Σ (inner ++ outer).
  { have extra : wf_local Σ ((ctors ++ preds) ++ uniform) by now rw -app_assoc.
    have built := make_return_context_wf (gcc := gcc) Σ kn mib i component u uniform nonuniform
      (ctors ++ preds) wfΣ (conj declared selected) instance
      (get_params_sep_partition _ _ _ _ _ split) extra.
    unfold preds in built. rw length_app make_pred_context_length in built.
    rw Nat.add_comm -app_assoc in built. exact built. }
  have shared_eq : shared = outer by exact (closed_ctx_lift _ _ _ (closed_wf_local wfΣ local)).
  have ctx_eq : ctx = inner.
  { apply closed_ctx_lift. have closed := closed_wf_local wfΣ raw_local.
    change (closedn_ctx 0 (outer ,,, inner) = true) in closed. rw closedn_ctx_app in closed. move/andP:
      closed => [_ h]. exact h. }
  rw shared_eq ctx_eq in made |- *.
  have ambient := weaken_wf_local (gcc := gcc) (wfΣ := wfΣ) F functions_local raw_local.
  change (wf_local Σ ((inner ++ outer) ++ F)) in ambient. rw -app_assoc in ambient.
  destruct (make_case_typing uniform nonuniform ctors types i component out split methods returns
    selected uniform_assumptions outer_assumptions local raw_local ambient made) as [typed sorted_result].
  destruct (sequence_options_spec _ _ returns) as [_ entries].
  specialize (entries i). rw nth_error_mapi selected type_at in entries. injection entries as returned.
  have product := make_case_return_product kn u mib s uniform nonuniform ctors F i component ty out
    returned made.
  rewrite -product.
  fold inner. cbn [close_lambdas annotated_value annotated_type annotated_sort close_prods fst snd].
  rewrite -it_mkLambda_or_LetIn_app -it_mkProd_or_LetIn_app.
  apply (type_annotated_lambda_prod (gcc := gcc) (wfΣ := wfΣ)); unfold app_context; now rw -app_assoc.
Qed.

(** Assemble typing of every definition in the generated mutual block. *)
Lemma generated_definitions_typing uniform nonuniform ctors types defs :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (uniform, nonuniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 [] = Some ctors ->
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  assumption_context uniform -> assumption_context outer -> wf_local Σ outer ->
  All (on_def_type (lift_typing1 (typing Σ)) []) defs ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) []) defs.
Proof.
  intros outer split methods returns definitions uniform_assumptions outer_assumptions local.
  have return_sorts := generated_return_types_typing (gcc := gcc) Σ kn u mib s uniform nonuniform ctors types
    wfΣ declared instance split local returns.
  set (full := map (fun ty => close_prods outer ty.2 ty.1) types).
  have full_sorts : All (fun ty => typing Σ [] ty.1 (tSort ty.2) ×
    (relevance_of_sort ty.2 = relevance_of_sort s)) full.
  { unfold full. apply All_map. eapply All_impl; [exact return_sorts|].
    intros ty [typed relevance]. split.
    - apply (close_prods_typing (gcc := gcc) Σ [] outer); [exact wfΣ|now rw app_nil_r].
    - cbn [close_prods snd]. now rw it_sort_of_prod_relevance. }
  have functions_local := generated_fix_context_wf (gcc := gcc) Σ [] s full wfΣ ltac:(constructor) full_sorts.
  rw app_nil_r in functions_local.
  have functions_eq := body_definitions_fix_context kn u mib s uniform nonuniform ctors types defs
    returns definitions.
  fold outer full in functions_eq.
  split; apply forall_nth_error_All; intros i d found;
    destruct (body_definition_data kn u mib s uniform nonuniform ctors types defs i d definitions found)
      as [component [ty [out [selected [type_at [made ->]]]]]];
    assert (full_at : nth_error full i = Some (close_prods outer ty.2 ty.1))
      by (now rw /full nth_error_map type_at);
    destruct (nth_error_all full_at full_sorts) as [sorted_type relevance].
  - split; [exact tt|]. eexists. split; [exact sorted_type|].
    constructor. split; [reflexivity|exact relevance].
  - rw functions_eq. split.
    + cbn [dbody dtype]. rewrite (lift_closed _ _ _ (subject_closed (wfΣ := wfΣ) sorted_type)).
      rewrite app_context_nil_l.
      exact (generated_definition_typing uniform nonuniform ctors types i component ty out split methods
        returns selected type_at uniform_assumptions outer_assumptions local functions_local made).
    + eexists. split.
      * exact (weakening Σ [] (generated_fix_context s full) _ _ wfΣ
          ltac:(now rw app_context_nil_l) sorted_type).
      * constructor. split; [exact I|exact relevance].
Qed.
End GeneratedBodies.

End Cases.


(** Type the generated mutual fixpoint using the supplied guard evidence. *)
Theorem eliminator_body_checks_with_guard {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext)
    mib ind u s ty body :
  wf Σ ->
  declared_minductive Σ ind.(inductive_mind) mib ->
  on_inductive (lift_typing typing)
    (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
  indices_without_lets mib = true ->
  mib.(ind_finite) = Finite ->
  forallb (fun component => negb (eta_record component)) mib.(ind_bodies) = true ->
  recursive_instances_are_abstract ind.(inductive_mind) mib ->
    consistent_instance_ext Σ mib.(ind_universes) u ->
  wf_sort Σ s ->
  forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s)
    mib.(ind_bodies) = true ->
  (forall defs, body = tFix defs ind.(inductive_ind) ->
    closedn 0 (tFix defs 0) -> fix_guard Σ [] defs) ->
  (forall defs, body = tFix defs ind.(inductive_ind) ->
    All (on_obligation (typing Σ) []) (guard_obligations Σ defs)) ->
  P.gen_elim_type mib ind u s = Some ty ->
  P.gen_elim_term mib ind u s = Some body ->
  typing Σ [] body ty.
Proof.
  intros wfΣ declared formed source_parameter_lets source_index_lets source_finite source_no_eta
    source_recursive_instances instance sorted permitted accepted obligations typed generated.
  pose proof (non_eta_components _ source_no_eta) as no_eta.
  destruct (gen_elim_body_layout _ _ _ _ _ _ typed generated)
    as [component selected uniform nonuniform split ctors methods types returns
        defs definitions result result_at returned type_eq body_eq].
  set (kn := ind.(inductive_mind)) in *.
  set (outer := body_outer kn u mib s uniform nonuniform ctors) in *.
  have parameters := FixpointWellformed.parameters_without_lets_weaken
    _ (count_uniform_parameters kn mib) source_parameter_lets.
  have local : wf_local Σ outer.
  { eapply TypeChecking.make_ctor_context_wf; try eassumption.
    eapply TypeChecking.make_pred_context_wf; eassumption. }
  have hu : is_assumption_context uniform = true.
  {
    have params : is_assumption_context (subst_instance u mib.(ind_params)) = true.
    { now rw assumption_context_instance -assumption_context_rev
        -FixpointWellformed.parameters_without_lets_assumptions. }
    rw (get_params_sep_partition _ _ _ _ _ split) assumption_context_app in params.
    now move/andP: params => [_ hu]. }
  have outer_assumptions : assumption_context outer.
  { apply assumption_context_of_boolean.
    unfold outer, body_outer.
    rw !assumption_context_app (make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _ methods eq_refl)
      make_pred_context_assumptions hu. reflexivity. }
  destruct (generated_definitions_typing Σ kn u mib s wfΣ declared formed
    source_parameter_lets
    source_index_lets source_finite source_recursive_instances instance sorted permitted no_eta
    uniform nonuniform ctors types defs split methods returns definitions
    (assumption_context_of_boolean _ hu) outer_assumptions local) as [def_types def_bodies].
  destruct (body_definition_entry kn u mib s uniform nonuniform ctors types defs
    ind.(inductive_ind) component result definitions selected result_at) as [out [_ chosen]].
  have lookup : lookup_env Σ.1 kn = Some (InductiveDecl mib).
  { exact (declared_minductive_to_gen (wfΣ := wfΣ) declared). }
  have generated_sorts : wf_fixpoint Σ defs = true /\
      Forall (fun d => fix_result_sort d.(rarg) d.(dtype) = Some s) defs.
  { eapply FixpointWellformed.gen_elim_term_fixpoint_sorts; try eassumption.
    - exact (onNpars formed).
    - exact (elimination_permissions_completed mib s permitted).
    - now rw -body_eq. }
  have structural : wf_fixpoint_typing Σ defs.
  { destruct generated_sorts as [shape sorts].
    split; [exact shape|]. intros _. exists s.
    apply Forall_forall. intros d member. exists s.
    split; [exact (proj1 (Forall_forall _ _) sorts d member)|apply eq_sort_refl]. }
  have closed : closedn 0 (tFix defs 0).
  { cbn [closedn]. apply All_forallb, forall_nth_error_All.
    intros i d found.
    destruct (nth_error_all found def_types) as [_ [r [type_typed _]]].
    destruct (nth_error_all found def_bodies) as [body_typed _].
    have type_closed := subject_closed (wfΣ := wfΣ) type_typed.
    have body_closed := subject_closed (wfΣ := wfΣ) body_typed.
    rw app_context_nil_l fix_context_length in body_closed.
    unfold test_def. now rw Nat.add_0_r type_closed body_closed. }
  have typed_fix := type_Fix Σ [] defs ind.(inductive_ind) _
    ltac:(constructor) (accepted _ body_eq closed) chosen (All_def_type_c_of def_types)
      (All_def_body_c_of def_bodies)
    structural (obligations _ body_eq).
  rw body_eq type_eq. exact typed_fix.
Qed.

Section GuardSupport.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context {guard_eliminators : GuardAcceptsEliminators
  syntactic_positivity_criterion P.gen_elim_term}.

(** The generated body has the generated type. Eta records are excluded
    explicitly, as in the specification. *)
Theorem eliminator_body_checks (Σ : global_env_ext)
    mib ind u s ty body :
  wf Σ ->
  declared_minductive Σ ind.(inductive_mind) mib ->
  on_inductive (lift_typing typing)
    (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
  indices_without_lets mib = true ->
  mib.(ind_finite) = Finite ->
  forallb (fun component => negb (eta_record component)) mib.(ind_bodies) = true ->
  recursive_instances_are_abstract ind.(inductive_mind) mib ->
    consistent_instance_ext Σ mib.(ind_universes) u ->
  wf_sort Σ s ->
  forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s)
    mib.(ind_bodies) = true ->
  P.gen_elim_type mib ind u s = Some ty ->
  P.gen_elim_term mib ind u s = Some body ->
  typing Σ [] body ty.
Proof.
  intros wfΣ declared formed source_parameter_lets source_index_lets source_finite source_no_eta
    source_recursive_instances instance sorted permitted typed generated.
  pose proof (non_eta_components _ source_no_eta) as no_eta.
  eapply eliminator_body_checks_with_guard; try eassumption.
  - intros defs exposed closed.
    pose proof (elimination_permissions_completed mib s permitted) as completed.
    eapply (eliminator_guard_accepts syntactic_positivity_criterion P.gen_elim_term); try eassumption.
    + exact (declared_minductive_to_gen (wfΣ := wfΣ) declared).
    + now rw -exposed.
  - intros defs exposed. rw (eliminator_guard_no_obligations syntactic_positivity_criterion
    P.gen_elim_term). constructor.
Qed.

End GuardSupport.
End BodyTyping.

(** The constructor computation proof follows fixpoint unfolding, beta steps
    through the shared and component arguments, and the final iota step. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require Import PCUICBranchInstantiation PCUICNamelessDef.

From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.

From MetaRocq.PCUIC Require Import PCUICAnnotationSkeletonLemmas.

(** * 7. Constructor computation *)
Module Computation.

(** ** 7.1. Shared argument counts *)
Module Layout.

(** Count the assumptions introduced by the constructor method context. *)
Lemma make_ctor_context_assumption_count kn u mib s uniform nonuniform preds constructors previous ctx
  result :
  P.make_ctor_context kn u mib s uniform nonuniform preds constructors previous ctx = Some result ->
  context_assumptions result = #|constructors| + context_assumptions ctx.
Proof.
  induction constructors as [|[[i k] ctor] constructors ih] in previous, ctx |- *;
    cbn [P.make_ctor_context]; intro generated.
  - injection generated as <-. reflexivity.
  - destruct (P.make_type_ctor kn u mib s i k ctor uniform nonuniform previous
      (ctx ++ preds ++ uniform)) as [ty|]; [|discriminate].
    specialize (ih _ _ generated). cbn [context_assumptions decl_body vass] in ih. cbn [length]. lia.
Qed.

(** The constructor enumeration agrees with the specified method count. *)
Lemma constructor_method_count_enumeration mib :
  EliminatorComputation.constructor_method_count mib = #|P.constructors mib|.
Proof.
  assert (walk : forall bodies start acc,
    fold_left (fun n component => n + #|component.(ind_ctors)|) bodies acc =
    acc + #|concat (mapi_rec (fun i component =>
      mapi (fun j ctor => (i,j,ctor)) component.(ind_ctors)) bodies start)|).
  { intros bodies. induction bodies as [|component bodies ih]; intros start acc; cbn.
    - lia.
    - rw (ih (S start) (acc + #|component.(ind_ctors)|)) length_app mapi_length. lia. }
  unfold EliminatorComputation.constructor_method_count, P.constructors, mapi.
  exact (walk mib.(ind_bodies) 0 0).
Qed.

(** Count the assumption binders introduced for mutual motives. *)
Local Lemma make_pred_context_assumption_count kn u mib s uniform nonuniform :
  context_assumptions (P.make_pred_context kn u mib s uniform nonuniform) = #|mib.(ind_bodies)|.
Proof.
  unfold P.make_pred_context. rw context_assumptions_rev.
  unfold mapi. generalize 0 as start.
  induction mib.(ind_bodies) as [|component components ih]; intro start;
    cbn [mapi_rec context_assumptions decl_body vass length]; [reflexivity|].
  f_equal. apply ih.
Qed.

(** Count the arguments consumed by the shared outer telescope. *)
Lemma generated_outer_argument_count {cf : config.checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib u s uniform nonuniform ctors :
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib ->
    get_params_sep (count_uniform_parameters kn mib) mib u = (uniform,nonuniform) ->
  P.make_ctor_context kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 [] = Some ctors ->
  context_assumptions (ctors ++ P.make_pred_context kn u mib s uniform nonuniform ++ uniform) =
    count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
      EliminatorComputation.constructor_method_count mib.
Proof.
  intros formed split methods.
  pose proof (make_ctor_context_assumption_count _ _ _ _ _ _ _ _ _ _ _ methods) as count.
  cbn [context_assumptions] in count.
  destruct (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
    (count_uniform_parameters_bound kn mib) split) as [uniform_count _].
  rw !context_assumptions_app make_pred_context_assumption_count uniform_count count
    constructor_method_count_enumeration. lia.
Qed.

(** Identify the head of the shared assumption telescope. *)
Lemma generated_outer_assumption_head kn mib u s uniform nonuniform ctors i component :
  nth_error mib.(ind_bodies) i = Some component ->
  P.make_ctor_context kn u mib s uniform nonuniform
    (P.make_pred_context kn u mib s uniform nonuniform) (P.constructors mib) 0 [] = Some ctors ->
  ∑ na sd A tail, ctors ++ P.make_pred_context kn u mib s uniform nonuniform ++ uniform =
    vass na sd A :: tail.
Proof.
  intros selected methods.
  set (preds := P.make_pred_context kn u mib s uniform nonuniform).
  assert (assumptions : is_assumption_context (ctors ++ preds) = true).
  { rw assumption_context_app. apply andb_true_iff. split.
    - exact (make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _ methods eq_refl).
    - apply make_pred_context_assumptions. }
  assert (nonempty : ctors ++ preds <> []).
  { intro empty. pose proof (f_equal (@List.length context_decl) empty) as count.
    rw length_app in count. unfold preds in count. rw make_pred_context_length in count.
    pose proof (nth_error_Some_length selected). cbn in count. lia. }
  rw app_assoc. destruct (ctors ++ preds) as [|[na [value|] A sd] tail] eqn:prefix;
    [contradiction|discriminate assumptions|].
  exists na,sd,A,(tail ++ uniform). reflexivity.
Qed.

End Layout.

(** ** 7.2. Beta reduction of generated telescopes *)
Module Beta.
Import ComputationalSoundness.

(** Canonical telescope application beta-reduces with the substitution used
    by the public computation specification, including entries for lets. *)
Local Lemma closed_telescope_beta {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ outer args value ty s :
  wf Σ ->
  ctx_inst (typing Σ) Γ args (List.rev outer) ->
  typing Σ (Γ ,,, outer) value ty ->
  typing Σ (Γ ,,, outer) ty (tSort s) ->
  Σ ;;; Γ |- mkApps (it_mkLambda_or_LetIn outer ty s value)
    (app_spine outer s ty args) =s
    subst0 (mk_ctx_subst outer args) value : subst0 (mk_ctx_subst outer args) ty.
Proof.
  intros wfΣ arguments typed sorted.
  destruct (annotated_beta_telescope (wfΣ := wfΣ) arguments typed sorted)
    as [values [made beta]].
  unfold mk_ctx_subst. rw made. exact beta.
Qed.

(** Additional applications retain their existing annotations while the
    outer telescope is reduced. *)
Lemma closed_telescope_beta_suffix {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ outer args value ty s suffix result_type :
  wf Σ ->
  ctx_inst (typing Σ) Γ args (List.rev outer) ->
  typing Σ (Γ ,,, outer) value ty ->
  typing Σ (Γ ,,, outer) ty (tSort s) ->
  typing Σ Γ (mkApps
    (mkApps (it_mkLambda_or_LetIn outer ty s value) (app_spine outer s ty args)) suffix)
    result_type ->
  Σ ;;; Γ |- mkApps
    (mkApps (it_mkLambda_or_LetIn outer ty s value) (app_spine outer s ty args)) suffix =s
    mkApps (subst0 (mk_ctx_subst outer args) value) suffix : result_type.
Proof.
  intros wfΣ arguments typed sorted applied.
  apply (mkApps_head_comparison_sound wfΣ); [|exact applied].
  intros A head_typed. eapply conversion_retype; [exact wfΣ| |exact head_typed].
  exact (closed_telescope_beta Σ Γ outer args value ty s wfΣ arguments typed sorted).
Qed.

(** Recover typing of the body of a closed lambda telescope. *)
Local Lemma closed_lambda_body_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ outer value ty s U :
  typing Σ Γ (it_mkLambda_or_LetIn outer ty s value) U ->
  ∑ V, typing Σ (Γ ,,, outer) value V.
Proof.
  induction outer as [|d outer ih] in Γ, value, ty, s, U |- *.
  - intro typed. exists U. exact typed.
  - intro typed. destruct d as [na [body|] A sd].
    + change (typing Σ Γ (it_mkLambda_or_LetIn outer (ty{0 := body}) s
        (tLetIn na sd body A value ty)) U) in typed.
      destruct (ih _ _ _ _ _ typed) as [V enclosed].
      exists ty. exact (annotated_let_body enclosed).2.
    + change (typing Σ Γ (it_mkLambda_or_LetIn outer (tProd na sd s A ty)
        (Sort.sort_of_product sd s) (tLambda na sd s A ty value)) U) in typed.
      destruct (ih _ _ _ _ _ typed) as [V enclosed].
      exists ty. exact (annotated_lambda_body enclosed).
Qed.

(** Separate the binders and body of a closed assumption telescope. *)
Lemma closed_assumption_body_parts {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ outer na sd A value ty s U :
  typing Σ Γ (it_mkLambda_or_LetIn (vass na sd A :: outer) ty s value) U ->
  typing Σ (Γ ,,, (vass na sd A :: outer)) value ty ×
  typing Σ (Γ ,,, (vass na sd A :: outer)) ty (tSort s).
Proof.
  intro typed.
  change (typing Σ Γ (it_mkLambda_or_LetIn outer
    (tProd na sd s A ty) (Sort.sort_of_product sd s)
    (tLambda na sd s A ty value)) U) in typed.
  destruct (closed_lambda_body_typing Σ Γ outer _ _ _ _ typed) as [V enclosed].
  destruct (annotated_lambda_parts enclosed) as [_ [sorted body]].
  exact (body, sorted).
Qed.

(** The supplied shared arguments fill the outer telescope. *)
Lemma constructor_outer_arguments_length mib kn (params motives methods : list term) :
  #|params| = mib.(ind_npars) ->
  #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EliminatorComputation.constructor_method_count mib ->
  #|firstn (count_uniform_parameters kn mib) params ++ motives ++ methods| =
  count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    EliminatorComputation.constructor_method_count mib.
Proof.
  intros params_count motives_count methods_count.
  rw !length_app length_firstn params_count motives_count methods_count.
  rw (Nat.min_l _ _ (count_uniform_parameters_bound kn mib)). lia.
Qed.
End Beta.

(** Applying a generated eliminator to a constructor reduces its complete
    outer prefix, leaving its instantiated fixpoint and remaining spine. *)

(** ** 7.3. Fixpoint and case reduction *)
Module FixCase.
Import ComputationalSoundness.

(** A typed constructor case takes the certified iota step. *)
Lemma constructor_case_iota {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ ci mib component ctor k u params real_args p branches br T :
  declared_constructor Σ (ci.(ci_ind), k) mib component ctor ->
  component.(ind_relevance) = Relevant ->
  ci.(ci_npar) = mib.(ind_npars) ->
  #|params| = mib.(ind_npars) ->
  #|real_args| = context_assumptions br.(bcontext) ->
  nth_error branches k = Some br ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u (params ++ real_args)) branches) T ->
  PCUICNormalCertificate.TypingCertificates.whred1 Σ Γ
    (tCase ci p (tConstruct ci.(ci_ind) k u (params ++ real_args)) branches)
    (iota_red ci.(ci_npar) p (params ++ real_args) br).
Proof.
  intros declared relevant npars params_count field_count branch typed.
  destruct (annotated_case_parts typed) as [ps [md [id [hdi [hp [hc [hs hb]]]]]]].
  eapply PCUICNormalCertificate.TypingCertificates.dn_iota
    with (mdecl := mib) (idecl := component) (indices := p.(pindices)).
  - exact (proj1 declared).
  - exact relevant.
  - exact hc.
  - exact typed.
  - exact branch.
  - now rw length_app params_count field_count npars.
Qed.

(** A component outside SProp has relevant scrutinees. *)
Lemma formed_component_relevant_at {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib i component :
  on_inductive (lift_typing typing) Σ kn mib ->
  nth_error mib.(ind_bodies) i = Some component ->
  negb (eqb component.(ind_sort) Sort.sSProp) = true ->
  component.(ind_relevance) = Relevant.
Proof.
  intros formed selected not_sprop.
  pose proof (nth_error_alli selected (onInductives formed)) as component_formed.
  pose proof (ind_relevance_compat component_formed) as relevance.
  destruct component.(ind_sort); destruct component.(ind_relevance); cbn in *;
    try reflexivity; try discriminate; try contradiction.
Qed.

(** Locate the generated fixpoint definition for a selected component. *)
Lemma generated_definition_at kn u mib s uniform nonuniform ctors types defs i component :
  GenerationLayout.body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  nth_error mib.(ind_bodies) i = Some component ->
  ∑ d, nth_error defs i = Some d.
Proof.
  intros generated selected.
  unfold GenerationLayout.body_definitions in generated.
  destruct (sequence_options_spec _ _ generated) as [count _].
  rw mapi_length in count.
  assert (bound : i < #|defs|).
  { rw count. exact (nth_error_Some_length selected). }
  destruct (nth_error defs i) as [d|] eqn:found.
  - exists d. reflexivity.
  - apply nth_error_None in found. lia.
Qed.

(** Constructor indices fill exactly the generated structural prefix. *)
Lemma constructor_fix_argument_position {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind component k ctor u params real_args :
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
  indices_without_lets mib = true ->
    declared_constructor Σ (ind, k) mib component ctor ->
  #|params| = mib.(ind_npars) ->
  ((mib.(ind_npars) - count_uniform_parameters ind.(inductive_mind) mib) +
    #|context_arguments component.(ind_indices) 0|)%nat =
  #|skipn (count_uniform_parameters ind.(inductive_mind) mib) params ++
    cstr_node_indices ind mib ctor u (params ++ real_args)|.
Proof.
  intros formed source_index_lets [[lookup selected] constructed] count.
  rw length_app length_skipn count /cstr_node_indices !length_map.
  pose proof (@local_constructor_index_count cf gc (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib
    formed source_index_lets _ _ _ _ selected constructed) as indices_count.
  rw indices_count context_arguments_length.
  pose proof (indices_without_lets_component _ _ (source_index_lets)
    selected) as assumptions.
  rw (assumption_context_length _ assumptions). reflexivity.
Qed.

(** The innermost assumption supplies the final application's recorded sort. *)
Lemma generated_case_result_annotation kn u mib s uniform nonuniform ctors F i component ret out result :
  let n := #|mib.(ind_bodies)| in
  let outer := GenerationLayout.body_outer kn u mib s uniform nonuniform ctors in
  let shared := lift_context n 0 outer in
  let inner := P.make_return_context kn u i component uniform nonuniform (n + #|ctors|) in
  let ctx := GenerationLayout.body_component_context kn u mib s uniform nonuniform ctors i component in
  let indices := P.get_indices u component in
  let position := #|nonuniform| + #|indices| + 1 + #|ctors| + (n - S i) in
  P.make_pred (inner ++ outer) position (context_arguments nonuniform (S #|indices|))
    (context_arguments indices 1) (tRel 0) = Some ret ->
  P.make_case kn u mib s i component uniform nonuniform #|ctors| shared (ctx ++ shared ++ F) = Some out ->
  result = ret.(annotated_value) ->
  out.(annotated_type) = lift n (#|inner| + #|outer|) result.
Proof.
  intros n outer shared inner ctx indices position returned generated ->.
  destruct (BodyTyping.CaseViews.make_case_result _ _ _ _ _ _ _ _ _ _ _ _ generated)
    as [actual [found [type_eq sort_eq]]].
  rw type_eq. symmetry.
  set args := context_arguments nonuniform (S #|indices|) ++ context_arguments indices 1 ++ [tRel 0].
  have size : #|inner| = S (#|indices| + #|nonuniform|).
  { unfold inner, indices. apply make_return_context_length. }
  have args_fixed : map (lift n #|inner ++ outer|) args = args.
  { unfold args. rw length_app !map_app !lift_context_arguments_below; try lia.
    cbn [map]. f_equal. }
  have block : lift_context n 0 (inner ++ outer) = ctx ++ shared.
  { change (lift_context n 0 (outer ,,, inner) = ctx ++ shared).
    now rw lift_context_app Nat.add_0_r. }
  rw -length_app.
  apply (apply_rel_before_context (inner ++ outer) F n position args ret actual returned).
  rw block -app_assoc args_fixed. exact found.
Qed.

(** Assumption-only prefixes extend an existing telescope substitution. *)
Lemma context_subst_assumptions_prefix ctx outer outer_args values new_values :
  assumption_context ctx -> #|new_values| = #|ctx| ->
  context_subst outer outer_args values ->
  context_subst (ctx ++ outer) (outer_args ++ List.rev new_values) (new_values ++ values).
Proof.
  induction ctx as [|[na [body|] A sd] ctx ih] in new_values |- *.
  - intros assumptions. destruct new_values; cbn; [intros _ made; now rw app_nil_r|discriminate].
  - intros assumptions. pose proof (assumption_context_hd _ _ assumptions). discriminate.
  - intros assumptions. pose proof (assumption_context_tl _ _ assumptions) as tail_assumptions.
    destruct new_values as [|value new_values]; [discriminate|].
    cbn [length]. intros count made.
    cbn [List.rev app]. rw app_assoc. constructor.
    apply ih; [assumption|lia|exact made].
Qed.

(** Partition canonical arguments under a split substitution. *)
Lemma context_arguments_substitution_partition near far far_args near_args values :
  context_subst (near ++ far) (far_args ++ near_args) values ->
  #|far_args| = context_assumptions far ->
  (map (subst0 values) (context_arguments far #|near|) = far_args) ×
  (map (subst0 values) (context_arguments near 0) = near_args).
Proof.
  intros made count.
  pose proof (context_subst_subst_to_extended_list_k made) as arguments.
  rw -context_arguments_extended context_arguments_app Nat.add_0_l map_app in arguments.
  apply app_inj_length_l in arguments.
  - destruct arguments as [far_part near_part]. exact (far_part, near_part).
  - rw length_map context_arguments_length. symmetry. exact count.
Qed.

(** Instantiating an assumption telescope reverses its argument list. *)
Local Lemma assumption_telescope_substitution ctx args :
  assumption_context ctx -> #|ctx| = #|args| -> mk_ctx_subst ctx args = List.rev args.
Proof.
  intros assumptions count.
  pose proof (context_subst_assumption_context ctx args assumptions count) as canonical.
  assert (made : context_subst ctx args (mk_ctx_subst ctx args)).
  { apply mk_ctx_subst_spec. rw (context_assumptions_context assumptions). exact count. }
  exact (context_subst_fun made canonical).
Qed.

(** Combine substitutions at the endpoint of constructor case reduction. *)
Lemma constructor_case_endpoint_substitution ctx args fixed outer_values depth out :
  assumption_context ctx -> #|ctx| = #|args| -> depth = #|ctx| ->
  subst0 (mk_ctx_subst ctx args)
    (subst fixed depth (subst outer_values (#|fixed| + depth) out)) =
  subst0 (List.rev args ++ fixed ++ outer_values) out.
Proof.
  intros assumptions count ->.
  rw (assumption_telescope_substitution _ _ assumptions count).
  rw (subst_app_simpl _ _ 0) List.length_rev -count.
  rw (subst_app_simpl fixed outer_values #|ctx| out).
  replace (#|ctx| + #|fixed|) with (#|fixed| + #|ctx|) by lia. reflexivity.
Qed.

End FixCase.

(** ** 7.4. Identify the resulting method arguments *)
Module MethodArguments.
Import BodyTyping FixCase ComputationalSoundness PCUICSyntacticPositivityUniformParameters.
Module EC := EliminatorComputation.

(** Compare constructor fields and recursive hypotheses in declaration order. *)
Module FieldComparison.

(** The specified field application agrees with source-annotated application. *)
Lemma apply_constructor_field_source_agreement ty s field args out :
  apply_source_type ty s field [] args = Some out ->
  EC.apply_constructor_field ty field args = out.(annotated_value).
Proof.
  unfold EC.apply_constructor_field.
  generalize (@nil term) as values.
  induction ty using term_forall_list_ind in s,field,args,out |- *; intro values;
    cbn [apply_source_type];
    try solve [destruct args; [intros [= <-];reflexivity|discriminate]].
  - destruct args as [|arg args]; [discriminate|]. apply IHty2.
  - apply IHty3.
  - apply IHty.
Qed.

(** Relate the source telescope decomposition to the annotated decomposition. *)
Lemma source_telescope_decomposition ty sd locals head result_sort :
  decompose_prod_decls ty sd = (locals,head,result_sort) ->
  decompose_prod_assum_up [] ty = (locals,head).
Proof.
  induction ty using term_forall_list_ind in sd, locals, head, result_sort |- *;
    cbn [decompose_prod_decls decompose_prod_assum_up];
    try solve [intros [= <- <- <-]; reflexivity].
  - destruct (decompose_prod_decls ty2 sB) as [[inner terminal] r] eqn:split.
    intros [= <- <- <-].
    rw decompose_prod_assum_up_ctx (IHty2 _ _ _ _ split).
    reflexivity.
  - destruct (decompose_prod_decls ty3 sd) as [[inner terminal] r] eqn:split.
    intros [= <- <- <-].
    rw decompose_prod_assum_up_ctx (IHty3 _ _ _ _ split).
    reflexivity.
  - apply IHty.
Qed.

(** Reconstruct the generated argument list from its recursive-call trace. *)
Local Lemma compute_args_fix_of_trace kn mib nuniform Γ shared_args offset entries calls :
  All2 (field_call_equation kn mib nuniform Γ shared_args offset) entries calls ->
  P.compute_args_fix kn mib nuniform Γ shared_args offset entries = Some (field_call_arguments entries calls).
Proof.
  intro trace. induction trace as [|[i d] call entries calls entry trace ih];
    cbn [P.compute_args_fix field_call_arguments]; [reflexivity|].
  rw ih. unfold field_call_equation in entry. cbn [fst snd] in entry.
  destruct d.(decl_body) as [value|] eqn:body.
  - reflexivity.
  - rw entry. reflexivity.
Qed.

(** The trace relates each constructor argument and recursive hypothesis
    in declaration order. Local definitions consume no argument. *)
(** Processing a constructor telescope prepends one substitution entry per
    declaration, retaining the incoming parameter substitution as its tail. *)
Lemma field_substitution_preserves_parameters fields args values sub :
  make_context_subst fields args values = Some sub ->
  #|sub| = #|fields| + #|values| /\ skipn #|fields| sub = values.
Proof.
  induction fields as [|[na [value|] A sd] fields ih] in values, args, sub |- *;
    cbn [make_context_subst length].
  - destruct args; [|discriminate]. intros [= <-]. split; reflexivity.
  - intro made. destruct (ih _ _ _ made) as [count tail].
    split; [cbn in count; lia|].
    replace (S #|fields|) with (#|fields| + 1) by lia. rw -skipn_skipn.
    now rw tail.
  - destruct args as [|arg args]; [discriminate|].
    intro made. destruct (ih _ _ _ made) as [count tail].
    split; [cbn in count; lia|].
    replace (S #|fields|) with (#|fields| + 1) by lia. rw -skipn_skipn.
    now rw tail.
Qed.

(** The argument of the oldest remaining field is at the index given by
    the number of declarations following it, including local definitions. *)

(** Align constructor declarations with branch entries at their de Bruijn positions, preserving the
    distinction between assumptions and let-ins. *)
Inductive constructor_field_pairing : context -> list (nat * context_decl) -> Type :=
| pairing_nil : constructor_field_pairing [] []
| pairing_cons d fields i actual entries :
    i = #|fields| ->
    (match d.(decl_body), actual.(decl_body) with
      | Some _,Some _ | None,None => True | _,_ => False end) ->
    constructor_field_pairing fields entries ->
    constructor_field_pairing (d::fields) ((i,actual)::entries).

(** Relate a source field's eliminator hypothesis to the instantiated recursive call recorded for
    its branch entry. *)
Definition recursive_source_callback R target_defs mib kn u s motives methods sub τ
    (d : context_decl) (entry : (nat * context_decl) * option term) :=
  d.(decl_body) = None ->
  let field := nth entry.1.1 sub (tRel 0) in
  let values := skipn (S entry.1.1) sub in
  All2 R
    (match EC.recursive_field_hypothesis target_defs mib kn u s motives methods values d.(decl_type) field
      with Some ih => [ih] | None => [] end)
    (match entry.2 with Some proof => [inst τ proof] | None => [] end).

(** Prove argument agreement directly by induction over paired constructor fields. *)
Local Lemma constructor_field_conversion_certificate R target_defs mib kn u s motives methods sub τ
    nuniform Γ shared_args offset fields values args entries calls :
  All2 (field_call_equation kn mib nuniform Γ shared_args offset) entries calls ->
  constructor_field_pairing fields entries ->
  (forall i, i < #|fields| -> inst τ (tRel i) = nth i sub (tRel 0)) ->
  make_context_subst fields args values = Some sub ->
  All (fun arg => R arg arg) args ->
  All2 (recursive_source_callback R target_defs mib kn u s motives methods sub τ)
    fields (combine entries calls) ->
  All2 R
    (EC.fields_with_induction_hypotheses target_defs mib kn u s motives methods fields values args)
    (map (inst τ) (field_call_arguments entries calls)).
Proof.
  intros equations paired. induction paired as [|d fields i actual entries index kind paired ih]
    in args, values, calls, equations |- *; intros images made reflexive callbacks.
  - destruct args; [|discriminate]. destruct calls; [constructor|]. inversion equations.
  - destruct calls as [|call calls]; [inversion callbacks|].
    inversion callbacks as [|d' pair ds pairs callback rest]; subst.
    inversion equations as [|entry headcall es cs head_equation tail_equations]; subst.
    cbn [combine] in *.
    destruct d.(decl_body) as [value|] eqn:source_body;
      destruct actual.(decl_body) as [actual_value|] eqn:actual_body;
      cbn in kind; try contradiction.
    + cbn [make_context_subst] in made. rw source_body in made.
      assert (call_none : call = None).
      { unfold field_call_equation in head_equation. cbn [fst snd] in head_equation.
        now rw actual_body in head_equation. }
      subst call. cbn [EC.fields_with_induction_hypotheses field_call_arguments].
      rw source_body actual_body.
      eapply ih; try eassumption. intros j bound. apply images. cbn. lia.
    + destruct args as [|arg args]; [cbn [make_context_subst] in made; rw source_body in made; discriminate|].
      assert (made_tail : make_context_subst fields args (arg::values) = Some sub).
      { cbn [make_context_subst] in made. now rw source_body in made. }
      pose proof (field_substitution_preserves_parameters fields args (arg::values) sub made_tail)
        as [count tail].
      assert (before : skipn (S #|fields|) sub = values).
      { replace (S #|fields|) with (#|fields| + 1) by lia. rw -skipn_skipn tail. reflexivity. }
      assert (field_at : nth #|fields| sub (tRel 0) = arg).
      { pose proof (f_equal (fun xs => nth 0 xs (tRel 0)) tail) as found.
        rw nth_skipn Nat.add_0_r in found. exact found. }
      assert (image : inst τ (tRel #|fields|) = arg).
      { rw (images #|fields| ltac:(cbn; lia)). exact field_at. }
      unfold recursive_source_callback in callback. cbn [fst snd] in callback.
      specialize (callback source_body). rw field_at before in callback.
      inversion reflexive as [|a args' reflexive_arg reflexive_tail]; subst.
      match type of callback with
      | All2 _ (match ?expression with Some _ => _ | None => _ end) _ =>
        destruct expression as [hyp|] eqn:hypothesis
      end; destruct call as [proof|]; try inversion callback.
      * cbn [EC.fields_with_induction_hypotheses field_call_arguments].
        rw source_body actual_body. cbn [List.hd List.tl]. rw hypothesis.
        cbn [map]. constructor; [now rw image|].
        constructor; [assumption|].
        eapply ih; try eassumption. intros j bound. apply images. cbn. lia.
      * cbn [EC.fields_with_induction_hypotheses field_call_arguments].
        rw source_body actual_body. cbn [List.hd List.tl]. rw hypothesis.
        cbn [map]. constructor; [now rw image|].
        eapply ih; try eassumption. intros j bound. apply images. cbn. lia.
Qed.

(** Turn indexed field alignment into the constructor field pairing relation. *)
Local Lemma constructor_field_pairing_indexed total start source entries :
  #|source| + start = total ->
  All2i (fun q d entry =>
    entry.1 = total - S q /\
    match d.(decl_body), entry.2.(decl_body) with
    | Some _,Some _ | None,None => True | _,_ => False end) start source entries ->
  constructor_field_pairing source entries.
Proof.
  intros count paired. induction paired as [start|start d [i actual] source entries properties paired ih];
    [constructor|].
  destruct properties as [index kind]. cbn [fst snd] in index, kind.
  econstructor; [cbn in count; lia|exact kind|]. apply ih. cbn in count. lia.
Qed.

(** Declaration-level fields and lifted branch fields have the same ordering
    and let positions; each explicit field retains its original branch index. *)
Local Lemma constructor_branch_field_pairing raw nparams source_extra extra nindices :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  constructor_field_pairing
    (List.rev (PCUICEnvironment.lift_context source_extra nparams raw))
    (List.rev (mapi (fun j d => (j,d)) fields)).
Proof.
  intro fields.
  eapply constructor_field_pairing_indexed with (total:=#|fields|) (start:=0).
  - unfold fields. repeat first [rw lift_context_length | rw List.length_rev]. lia.
  - apply All2i_from_nth_error.
    + unfold fields.
      repeat first [rw lift_context_length | rw mapi_length | rw List.length_rev]. reflexivity.
    + intros q d entry source_at entry_at.
      pose proof (constructor_source_field_trace_data raw nparams source_extra extra nindices
        q d entry source_at entry_at) as [index [_ [kind _]]].
      cbn [Nat.add]. exact (conj index kind).
Qed.

(** The specification emits an induction hypothesis exactly for a recursive field. *)
Local Lemma recursive_field_hypothesis_count target_defs mib kn u s motives methods values A field sd :
  (match EC.recursive_field_hypothesis target_defs mib kn u s motives methods values A field
    with Some _ => 1 | None => 0 end) =
  recursive_field kn (vass (mkBindAnn nAnon Relevant) sd A).
Proof.
  pose proof (recursive_signature_decompose A sd) as signature.
  pose proof (decompose_prod_decls_head A sd) as head_free.
  unfold EC.recursive_field_hypothesis.
  destruct (decompose_prod_decls A sd) as [[locals head] r] eqn:split.
  rw (source_telescope_decomposition _ _ _ _ _ split).
  destruct head; cbn [isProd] in head_free;
    try (exfalso; destruct head_free as [a b]; congruence).
  all: unfold recursive_field; cbn [vass decl_type decl_body]; rw -signature;
    cbn [recursive_signature]; try reflexivity.
  destruct (eqb kn ind.(inductive_mind)); [|reflexivity].
  repeat match goal with |- context [let '(_, _) := ?pair in _] => destruct pair end.
  reflexivity.
Qed.

(** Assemble fieldwise recursive-call comparisons into the callback relation. *)
Local Lemma constructor_branch_recursive_callbacks R target_defs mib kn u s motives methods sub τ
    raw nparams source_extra extra nindices nuniform Γ shared_args offset calls :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  let source := List.rev (PCUICEnvironment.lift_context source_extra nparams raw) in
  let entries := List.rev (mapi (fun j d => (j,d)) fields) in
  All2 (field_call_equation kn mib nuniform Γ shared_args offset) entries calls ->
  (forall q d entry proof,
    nth_error source q = Some d -> nth_error entries q = Some entry ->
    nth_error calls q = Some (Some proof) -> d.(decl_body) = None ->
    ∑ ih, EC.recursive_field_hypothesis target_defs mib kn u s motives methods
      (skipn (S entry.1) sub) d.(decl_type) (nth entry.1 sub (tRel 0)) = Some ih ×
      R ih (inst τ proof)) ->
  All2 (recursive_source_callback R target_defs mib kn u s motives methods sub τ)
    source (combine entries calls).
Proof.
  intros fields source entries trace recursive.
  pose proof (All2_length trace) as count.
  apply All2_from_nth_error.
  - rw length_combine -count Nat.min_id.
    unfold source, entries, fields.
    repeat first [rw lift_context_length | rw mapi_length | rw List.length_rev]. reflexivity.
  - intros q d [entry call] bound source_at paired_at.
    destruct (nth_error_combine_Some _ _ _ _ _ paired_at) as [entry_at call_at].
    destruct (constructor_source_field_trace_data raw nparams source_extra extra nindices
      q d entry source_at entry_at) as [index [actual_at [kind [signature sort_eq]]]].
    pose proof (All2_nth_error q entry call trace entry_at call_at) as made.
    unfold recursive_source_callback. cbn [fst snd]. intro source_body.
    assert (actual_body : entry.2.(decl_body) = None).
    { rw source_body in kind. destruct entry.2.(decl_body); [contradiction|reflexivity]. }
    destruct call as [proof|].
    + destruct (recursive q d entry proof source_at entry_at call_at source_body)
        as [ih [hypothesis agreed]].
      rw hypothesis. constructor; [exact agreed|constructor].
    + assert (absent : EC.recursive_field_hypothesis target_defs mib kn u s motives methods
        (skipn (S entry.1) sub) d.(decl_type) (nth entry.1 sub (tRel 0)) = None).
      { pose proof (recursive_field_hypothesis_count target_defs mib kn u s motives methods
          (skipn (S entry.1) sub) d.(decl_type) (nth entry.1 sub (tRel 0)) d.(decl_sort)) as specified.
        unfold field_call_equation in made. cbn [fst snd] in made. rw actual_body in made.
        pose proof (make_rec_call_proof_count _ _ _ _ _ _ _ _ _ _ made) as generated.
        unfold recursive_field in specified, generated. cbn [vass decl_body decl_type] in specified,
          generated.
        rw recursive_signature_lift -signature in generated.
        rw -generated in specified.
        destruct (EC.recursive_field_hypothesis target_defs mib kn u s motives methods
          (skipn (S entry.1) sub) d.(decl_type) (nth entry.1 sub (tRel 0))); [discriminate|reflexivity]. }
      rw absent. constructor.
Qed.

(** The branch-field traversal implements the abstract constructor arguments.
    The callback relates each recognized recursive hypothesis. *)
Local Lemma instantiated_constructor_branch_fields_at R target_defs mib kn u s motives methods sub τ
    raw nparams source_extra extra nindices nuniform Γ shared_args offset args values generated :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  let source := List.rev (PCUICEnvironment.lift_context source_extra nparams raw) in
  let entries := List.rev (mapi (fun j d => (j,d)) fields) in
  (forall i, i < #|source| -> inst τ (tRel i) = nth i sub (tRel 0)) ->
  make_context_subst source args values = Some sub ->
  All (fun arg => R arg arg) args ->
  P.compute_args_fix kn mib nuniform Γ shared_args offset entries = Some generated ->
  (forall q d entry proof,
    nth_error source q = Some d -> nth_error entries q = Some entry ->
    P.make_rec_call_proof kn mib nuniform Γ shared_args offset entry.1
      (lift0 (S entry.1) entry.2.(decl_type)) entry.2.(decl_sort) = Some (Some proof) ->
    d.(decl_body) = None ->
    ∑ ih, EC.recursive_field_hypothesis target_defs mib kn u s motives methods
      (skipn (S entry.1) sub) d.(decl_type) (nth entry.1 sub (tRel 0)) = Some ih ×
      R ih (inst τ proof)) ->
  All2 R
    (EC.fields_with_induction_hypotheses target_defs mib kn u s motives methods source values args)
    (map (inst τ) generated).
Proof.
  intros fields source entries images substituted reflexive computed recursive.
  destruct (compute_args_fix_trace kn mib nuniform Γ shared_args offset entries generated computed)
    as [calls [trace output]].
  rw output.
  eapply constructor_field_conversion_certificate; [exact trace| |exact images|exact substituted|exact
    reflexive|].
  - exact (constructor_branch_field_pairing raw nparams source_extra extra nindices).
  - eapply constructor_branch_recursive_callbacks; [exact trace|].
    intros q d entry proof source_at entry_at call_at source_body.
    apply (recursive q d entry proof source_at entry_at).
    + pose proof (All2_nth_error q entry (Some proof) trace entry_at call_at) as made.
      unfold field_call_equation in made. cbn [fst snd] in made.
      destruct (constructor_source_field_trace_data raw nparams source_extra extra nindices
        q d entry source_at entry_at) as [_ [_ [kind _]]].
      rw source_body in kind.
      destruct entry.2.(decl_body) as [body|] eqn:actual_body; [contradiction|exact made].
    + exact source_body.
Qed.

(** Looking inside a retained list prefix gives the original entry. *)
Lemma field_prefix_lookup {A} (xs : list A) n i :
  i < n -> nth_error (firstn n xs) i = nth_error xs i.
Proof.
  induction xs as [|x xs ih] in n,i |- *; destruct n; destruct i; cbn; intro bound;
    try reflexivity; try lia. apply ih. lia.
Qed.

(** Identify the substitution image of every constructor field variable. *)
Local Lemma constructor_field_substitution_images fields args values sub τ :
  make_context_subst fields args values = Some sub ->
  forall i, i < #|fields| ->
  inst (subst_consn (firstn #|fields| sub) τ) (tRel i) = nth i sub (tRel 0).
Proof.
  intros made i bound.
  pose proof (field_substitution_preserves_parameters fields args values sub made) as [count tail].
  cbn [inst]. rw subst_consn_lt; [rw length_firstn count; lia|].
  unfold subst_fn. rw (field_prefix_lookup sub #|fields| i bound).
  destruct (nth_error sub i) as [value|] eqn:found.
  - symmetry. exact (nth_error_nth _ _ _ found).
  - apply nth_error_None in found. lia.
Qed.

(** Compare specified field arguments with the instantiated generated branch arguments. *)
Local Lemma instantiated_constructor_branch_fields R target_defs mib kn u s motives methods sub τ
    raw nparams source_extra extra nindices nuniform Γ shared_args offset args values generated :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  let source := List.rev (PCUICEnvironment.lift_context source_extra nparams raw) in
  let entries := List.rev (mapi (fun j d => (j,d)) fields) in
  let σ := subst_consn (firstn #|source| sub) τ in
  make_context_subst source args values = Some sub ->
  All (fun arg => R arg arg) args ->
  P.compute_args_fix kn mib nuniform Γ shared_args offset entries = Some generated ->
  (forall q d entry proof,
    nth_error source q = Some d -> nth_error entries q = Some entry ->
    P.make_rec_call_proof kn mib nuniform Γ shared_args offset entry.1
      (lift0 (S entry.1) entry.2.(decl_type)) entry.2.(decl_sort) = Some (Some proof) ->
    d.(decl_body) = None ->
    ∑ ih, EC.recursive_field_hypothesis target_defs mib kn u s motives methods
      (skipn (S entry.1) sub) d.(decl_type) (nth entry.1 sub (tRel 0)) = Some ih ×
      R ih (inst σ proof)) ->
  All2 R
    (EC.fields_with_induction_hypotheses target_defs mib kn u s motives methods source values args)
    (map (inst σ) generated).
Proof.
  intros fields source entries σ substituted reflexive computed recursive.
  eapply (instantiated_constructor_branch_fields_at R target_defs mib kn u s motives methods
    sub σ raw nparams source_extra extra nindices nuniform Γ shared_args offset args values generated);
    try eassumption.
  exact (constructor_field_substitution_images source args values sub τ substituted).
Qed.

(** Locate the source field corresponding to a generated branch entry. *)
Local Lemma constructor_branch_source_field_lookup raw nparams extra nindices q d entry :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  nth_error (List.rev raw) q = Some d ->
  nth_error (List.rev (mapi (fun j d => (j,d)) fields)) q = Some entry ->
  nth_error raw entry.1 = Some d × nth_error fields entry.1 = Some entry.2 ×
  recursive_signature d.(decl_type) = recursive_signature entry.2.(decl_type) ×
  d.(decl_sort) = entry.2.(decl_sort).
Proof.
  intros fields source_at entry_at.
  assert (source_zero : nth_error (List.rev (PCUICEnvironment.lift_context 0 nparams raw)) q = Some d).
  { rw lift0_context. exact source_at. }
  destruct (BodyTyping.FieldSubstitutions.constructor_source_field_trace_data raw nparams 0 extra
    nindices q d entry source_zero entry_at)
    as [index [field_at [kind [signature sort_eq]]]].
  fold fields in index,field_at.
  assert (field_count : #|fields| = #|raw|).
  { unfold fields. now rw !(lift_context_length _ _ _). }
  assert (bound : q < #|raw|).
  { pose proof (nth_error_Some_length source_at) as size. now rw List.length_rev in size. }
  split.
  - rw index field_count. rw (nth_error_rev_inv raw q bound) in source_at. exact source_at.
  - exact (field_at,(signature,sort_eq)).
Qed.

(** Every explicit constructor argument is preserved by instantiating the
    branch. The callback proves erasure agreement for its recursive IHs. *)
Lemma constructor_branch_fields_retained target_defs mib kn u s motives methods sub τ
    raw nparams extra nindices nuniform source_context shared_args offset args values generated :
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra nparams
    raw) in
  let entries := List.rev (mapi (fun j d => (j,d)) fields) in
  let σ := subst_consn (firstn #|raw| sub) τ in
  let retained := fun t => PCUICNamelessDef.nl (annotation_skeleton t) in
  make_context_subst (List.rev raw) args values = Some sub ->
  P.compute_args_fix kn mib nuniform source_context shared_args offset entries = Some generated ->
  (forall i source actual proof,
    nth_error raw i = Some source -> nth_error fields i = Some actual ->
    P.make_rec_call_proof kn mib nuniform source_context shared_args offset i
      (lift0 (S i) actual.(decl_type)) actual.(decl_sort) = Some (Some proof) ->
    source.(decl_body) = None ->
    ∑ ih, EliminatorComputation.recursive_field_hypothesis target_defs mib kn u s motives methods
      (skipn (S i) sub) source.(decl_type) (nth i sub (tRel 0)) = Some ih ×
      (retained (inst σ proof) = retained ih)) ->
  All2 (fun actual specified => retained actual = retained specified)
    (map (inst σ) generated)
    (EliminatorComputation.fields_with_induction_hypotheses target_defs mib kn u s motives methods
      (List.rev raw) values args).
Proof.
  intros fields entries σ retained made computed recursive.
  pose proof (instantiated_constructor_branch_fields
    (fun specified actual => retained actual = retained specified)
    target_defs mib kn u s motives methods sub τ raw nparams 0 extra nindices nuniform source_context
      shared_args offset
    args values generated) as walk.
  cbn zeta in walk. rw lift0_context List.length_rev in walk.
  fold fields entries σ in walk.
  have reflexive : All (fun arg => retained arg = retained arg) args.
  { apply forall_nth_error_All. intros; reflexivity. }
  apply All2_swap. apply (walk made reflexive computed).
  intros q source entry proof source_at entry_at generated_proof source_body.
  destruct (constructor_branch_source_field_lookup raw nparams extra nindices q source entry source_at
    entry_at)
    as [raw_at [actual_at [signature sort_eq]]].
  exact (recursive entry.1 source entry.2 proof raw_at actual_at generated_proof source_body).
Qed.
End FieldComparison.
Export FieldComparison.

(** Relate source fields and generated recursive references after substitution. *)
Module SourceInstantiation.

Section TelescopeApplications.

(** Cancel lifting across a prefixed substitution. *)
Lemma inst_substitution_prefix_lift fields σ t :
  inst (subst_consn fields σ) (lift0 #|fields| t) = inst σ t.
Proof.
  rw lift_rename rename_inst inst_assoc. apply inst_ext. intro i.
  cbn [subst_compose ren inst]. rw lift_renaming_0_rshift. cbn [rshiftk]. change (subst_consn fields σ
    (#|fields| + i) = σ i). rw (subst_consn_ge (l:=fields) (σ:=σ) (i:=#|fields| + i) ltac:(lia)).
  f_equal. lia.
Qed.

(** Instantiate canonical arguments beneath a substitution prefix. *)
Lemma context_arguments_substitution_prefix fields σ ctx offset :
  map (inst (subst_consn fields σ)) (context_arguments ctx (#|fields| + offset)) =
  map (inst σ) (context_arguments ctx offset).
Proof.
  pose proof (lift_context_arguments_above ctx offset #|fields| 0 ltac:(lia)) as lifted.
  rw -lifted map_map. apply map_ext. intro t.
  apply inst_substitution_prefix_lift.
Qed.

(** Locate the selected method after substituting shared arguments. *)
Lemma method_variable_substitution_prefix fields σ position :
  inst (subst_consn fields σ) (tRel (#|fields| + position)) = σ position.
Proof.
  cbn [inst]. rw (subst_consn_ge (l:=fields) (σ:=σ) (i:=#|fields| + position) ltac:(lia)).
  f_equal. lia.
Qed.

End TelescopeApplications.

Section ConstructorSubstitutions.

(** Instantiate a constructor field type using the field substitution. *)
Local Lemma constructor_field_type_substitution sub τ nfields processed nparams nnonuniform nindices extra A :
  #|sub| = nfields + nparams -> processed <= nfields ->
  closedn (processed + nparams) A ->
  (forall j, j < nparams ->
    τ (S nindices + (if j <? nnonuniform then j else extra + j)) =
      nth (nfields + j) sub (tRel 0)) ->
  inst (subst_consn (firstn nfields sub) τ)
    (lift (nfields - processed) 0
      (lift (S nindices) processed (lift extra (nnonuniform + processed) A))) =
  subst0 (skipn (nfields - processed) sub) A.
Proof.
  intros sub_count processed_bound closed parameters.
  assert (prefix_count : #|firstn nfields sub| = nfields).
  { rw length_firstn sub_count. lia. }
  assert (entry : forall (xs : list term) σ i, i < #|xs| ->
    (subst_consn xs σ) i = nth i xs (tRel 0)).
  { intros xs σ i bound. rw subst_consn_lt; [exact bound|].
    unfold subst_fn. destruct (nth_error xs i) as [value|] eqn:found.
    - symmetry. exact (nth_error_nth _ _ _ found).
    - apply nth_error_None in found. lia. }
  rw !lift_rename !rename_inst !inst_assoc subst0_inst.
  eapply inst_ext_closed; [|exact closed]. intros j bound.
  assert (image : lift_renaming (nfields - processed) 0
      (lift_renaming (S nindices) processed (lift_renaming extra (nnonuniform + processed) j)) =
    if j <? processed then nfields - processed + j else
      nfields + S nindices + (if j - processed <? nnonuniform then j - processed else extra + (j -
        processed))).
  { unfold lift_renaming. repeat nat_compare_specs; try lia; f_equal; lia. }
  change ((subst_consn (firstn nfields sub) τ)
      (lift_renaming (nfields - processed) 0
        (lift_renaming (S nindices) processed (lift_renaming extra (nnonuniform + processed) j))) =
      (subst_consn (skipn (nfields - processed) sub) ids) j).
  rw image.
  rw (entry (skipn (nfields - processed) sub) ids j ltac:(rw length_skipn sub_count; lia)).
  assert (right : nth j (skipn (nfields - processed) sub) (tRel 0) =
      nth (nfields - processed + j) sub (tRel 0)).
  { apply nth_skipn. }
  rw right.
  destruct (Nat.ltb_spec j processed) as [local|parameter].
  - rw (entry (firstn nfields sub) τ (nfields - processed + j) ltac:(rw prefix_count; lia)).
    pose proof (field_prefix_lookup sub nfields (nfields - processed + j) ltac:(lia)) as same.
    destruct (nth_error sub (nfields - processed + j)) as [value|] eqn:found.
    +
      rw (nth_error_nth _ _ _ same) (nth_error_nth _ _ _ found). reflexivity.
    + apply nth_error_None in found. lia.
  - rw subst_consn_ge; [rw prefix_count; lia|]. rw prefix_count.
    replace (nfields + S nindices + (if j - processed <? nnonuniform then j - processed else extra + (j -
      processed)) - nfields)
      with (S nindices + (if j - processed <? nnonuniform then j - processed else extra + (j -
        processed))) by lia.
    rw (parameters (j - processed) ltac:(lia)). f_equal. lia.
Qed.

(** Identify the instantiated type of a selected constructor field. *)
Local Lemma constructor_field_type_substitution_at sub τ raw nparams nnonuniform nindices extra i source
  actual :
  #|sub| = #|raw| + nparams ->
  nth_error raw i = Some source ->
  nth_error (PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra
    nnonuniform raw)) i = Some actual ->
  closedn (#|raw| - S i + nparams) source.(decl_type) ->
  (forall j, j < nparams ->
    τ (S nindices + (if j <? nnonuniform then j else extra + j)) =
      nth (#|raw| + j) sub (tRel 0)) ->
  inst (subst_consn (firstn #|raw| sub) τ) (lift0 (S i) actual.(decl_type)) =
    subst0 (skipn (S i) sub) source.(decl_type).
Proof.
  intros sub_count source_at actual_at closed parameters.
  assert (bound : i < #|raw|) by (eapply nth_error_Some_length; exact source_at).
  rw !lift_context_indexed in actual_at. rw !nth_error_mapi source_at mapi_length in actual_at.
  cbn [option_map] in actual_at. injection actual_at as <-.
  cbn [map_decl decl_type].
  replace (#|raw| - (#|raw| - S i)) with (S i) in * by lia.
  pose proof (constructor_field_type_substitution sub τ #|raw| (#|raw| - S i)
    nparams nnonuniform nindices extra source.(decl_type) sub_count ltac:(lia) closed parameters) as
      projected.
  replace (#|raw| - (#|raw| - S i)) with (S i) in projected by lia.
  replace (nnonuniform + #|raw| - S i) with (nnonuniform + (#|raw| - S i)) by lia.
  exact projected.
Qed.

(** Expose the application and lambda structure of a recognized recursive call. *)
Lemma recognized_recursive_call_proof_data kn mib nuniform Γ shared_args offset position ty sd
    locals ind u args r proof :
  decompose_prod_decls ty sd = (locals,tInd ind u args,r) ->
  P.make_rec_call_proof kn mib nuniform Γ shared_args offset position ty sd = Some (Some proof) ->
  ∑ component value call,
    (eqb kn ind.(inductive_mind) = true) ×
    (nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component) ×
    (apply_source_rel (locals ++ Γ) (position + #|locals|)
      (context_arguments locals 0) = Some value) ×
    (apply_rel (locals ++ Γ)
      (offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals|)
      (map (lift0 #|locals|) shared_args ++ skipn nuniform args ++ [value.(annotated_value)]) = Some call) ×
    (proof = (close_lambdas locals call).(annotated_value)).
Proof.
  intros decomposed generated.
  unfold P.make_rec_call_proof in generated. rw decomposed in generated.
  destruct (eqb kn ind.(inductive_mind)) eqn:own; [|discriminate].
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected;
    [|discriminate].
  destruct (apply_source_rel (locals ++ Γ) (position + #|locals|)
    (context_arguments locals 0)) as [value|] eqn:applied; [|discriminate].
  destruct (apply_rel (locals ++ Γ)
    (offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals|)
    (map (lift0 #|locals|) shared_args ++ skipn nuniform args ++ [value.(annotated_value)])) as [call|]
      eqn:made;
    [|discriminate].
  injection generated as <-. exists component,value,call. repeat split; assumption.
Qed.

End ConstructorSubstitutions.

Section MutualReferences.

(** Evaluate a substitution at a variable with a known declaration. *)
Lemma substitution_at_declared_entry (sub : list term) (τ : nat -> term) i value :
  nth_error sub i = Some value -> subst_consn sub τ i = value.
Proof.
  intro found. rw subst_consn_lt; [eapply nth_error_Some_length; exact found|].
  unfold subst_fn. now rw found.
Qed.

(** Recursive references select the same instantiated component after
    constructor fields, local indices and mutual binders are substituted. *)

Local Lemma instantiated_source_field_application_exact σ source_context position d locals ind ui args r
  value :
  nth_error source_context position = Some d ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) =
    (locals,tInd ind ui args,r) ->
  apply_source_rel (locals ++ source_context) (position + #|locals|)
    (context_arguments locals 0) = Some value ->
  inst (⇑^#|locals| σ) value.(annotated_value) =
    EC.apply_constructor_field
      (lift0 #|locals| (inst σ (lift0 (S position) d.(decl_type))))
      (lift0 #|locals| (σ position)) (to_extended_list (inst_context σ locals)).
Proof.
  intros selected decomposed made.
  rw (source_rel_under_locals _ _ _ _ selected) in made.
  assert (signature : recursive_signature (lift0 (S position) d.(decl_type)) = Some (ind,#|args|)).
  { pose proof (recursive_signature_decompose (lift0 (S position) d.(decl_type)) d.(decl_sort)) as signature.
    rw decomposed in signature. symmetry. exact signature. }
  pose proof (apply_source_type_inst_at_ind (⇑^#|locals| σ)
    (lift0 #|locals| (lift0 (S position) d.(decl_type))) (ind,#|args|) d.(decl_sort)
    (tRel (position + #|locals|)) [] (context_arguments locals 0) value
    ltac:(unfold lift0; rw recursive_signature_lift; exact signature) made) as transformed.
  cbn [map length] in transformed.
  assert (normalized_source : inst (⇑^0 (⇑^#|locals| σ))
      (lift0 #|locals| (lift0 (S position) d.(decl_type))) =
      lift0 #|locals| (inst σ (lift0 (S position) d.(decl_type)))).
  { transitivity (inst (⇑^#|locals| σ) (lift0 #|locals| (lift0 (S position) d.(decl_type)))).
    - apply inst_ext. exact (Upn_0 _).
    - apply inst_upn_lift. }
  rw normalized_source in transformed.
  assert (variable : inst (⇑^#|locals| σ) (tRel (position + #|locals|)) = lift0 #|locals| (σ position)).
  { replace (position + #|locals|) with (#|locals| + position) by lia.
    change (((shiftk #|locals|) ∘s (⇑^#|locals| σ)) position = lift0 #|locals| (σ position)).
    rw shiftn_Upn. symmetry. apply lift0_inst. }
  rw variable in transformed.
  rw context_arguments_extended inst_to_extended_list in transformed.
  assert (arguments_same : to_extended_list (inst_context σ locals) = to_extended_list locals).
  { pose proof (context_arguments_inst_context σ locals 0) as same.
    rw !context_arguments_extended in same. exact same. }
  rw -arguments_same in transformed.
  symmetry. exact (apply_constructor_field_source_agreement _ _ _ _ _ transformed).
Qed.

(** Substitution of an assumption prefix preserves the supplied argument syntax. *)
Local Lemma assumption_prefix_substitution_exact near far far_args near_args far_values values :
  assumption_context near -> #|near_args| = #|near| ->
  context_subst far far_args far_values ->
  context_subst (near ++ far) (far_args ++ near_args) values ->
  values = List.rev near_args ++ far_values.
Proof.
  intros assumptions count far_subst full_subst.
  pose proof (Computation.FixCase.context_subst_assumptions_prefix near far far_args far_values (List.rev
    near_args)
    assumptions ltac:(now rw List.length_rev) far_subst) as canonical.
  rw List.rev_involutive in canonical. exact (context_subst_fun full_subst canonical).
Qed.

(** Identify the parameter block after inserting declarations. *)
Local Lemma inserted_parameter_block prefix before inserted after j :
  subst_consn (prefix ++ before ++ inserted ++ after) ids
    (#|prefix| + (if j <? #|before| then j else #|inserted| + j)) =
  subst_consn (before ++ after) ids j.
Proof.
  rw subst_consn_app.
  rw (subst_consn_ge (l:=prefix) (i:=#|prefix| + (if j <? #|before| then j else #|inserted| + j)) ltac:(lia)).
  replace (#|prefix| + (if j <? #|before| then j else #|inserted| + j) - #|prefix|)
    with (if j <? #|before| then j else #|inserted| + j) by lia.
  rw !subst_consn_app.
  destruct (Nat.ltb_spec j #|before|) as [inside|outside].
  - rw (subst_consn_lt (l:=before) (i:=j) inside) (subst_consn_lt (l:=before) (i:=j) inside). reflexivity.
  - rw (subst_consn_ge (l:=before) (i:=#|inserted| + j) ltac:(lia))
      (subst_consn_ge (l:=before) (i:=j) ltac:(lia)).
    rw (subst_consn_ge (l:=inserted) (i:=#|inserted| + j - #|before|) ltac:(lia)).
    f_equal. lia.
Qed.

(** Evaluate a parallel substitution at a known list position. *)
Lemma substitution_nth values j :
  j < #|values| -> subst_consn values ids j = nth j values (tRel 0).
Proof.
  intro bound. destruct (nth_error values j) as [value|] eqn:found.
  - rw (substitution_at_declared_entry _ ids _ _ found).
    symmetry. exact (nth_error_nth _ _ _ found).
  - apply nth_error_None in found. lia.
Qed.

End MutualReferences.

Section GeneratedArguments.

(** Split the shared substitution into methods, motives and uniform parameter values. *)
Lemma generated_outer_substitution_values {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind u s ty body
    (layout : GenerationLayout.body_generation_layout mib ind u s ty body)
    params motives methods :
  let uniform := GenerationLayout.layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := GenerationLayout.layout_nonuniform _ _ _ _ _ _ layout in
  let ctors := GenerationLayout.layout_ctors _ _ _ _ _ _ layout in
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let preds := P.make_pred_context ind.(inductive_mind) u mib s uniform nonuniform in
  let outer := ctors ++ preds ++ uniform in
  let uniform_args := firstn n params in
  let outer_values := mk_ctx_subst outer (uniform_args ++ motives ++ methods) in
  on_inductive (lift_typing typing) (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib ->
  #|params| = mib.(ind_npars) -> #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EliminatorComputation.constructor_method_count mib ->
  outer_values = List.rev methods ++ List.rev motives ++ mk_ctx_subst uniform uniform_args.
Proof.
  intros uniform nonuniform ctors n preds outer uniform_args outer_values
    formed params_count motives_count methods_count.
  pose proof (GenerationLayout.layout_split _ _ _ _ _ _ layout) as split_params.
  pose proof (GenerationLayout.layout_methods _ _ _ _ _ _ layout) as generated_methods.
  destruct (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
    (count_uniform_parameters_bound _ _) split_params)
    as [uniform_count param_count].
  assert (uniform_arg_count : #|uniform_args| = context_assumptions uniform).
  { unfold uniform_args. rw length_firstn params_count uniform_count. fold n.
    apply Nat.min_l. unfold n. apply count_uniform_parameters_bound. }
  set (uniform_values := mk_ctx_subst uniform uniform_args).
  assert (uniform_subst : context_subst uniform uniform_args uniform_values).
  { apply mk_ctx_subst_spec. symmetry. exact uniform_arg_count. }
  assert (pred_assumptions : is_assumption_context preds = true).
  { apply make_pred_context_assumptions. }
  assert (ctor_assumptions : is_assumption_context ctors = true).
  { exact (make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _ generated_methods eq_refl). }
  assert (motive_args_count : #|motives| = #|preds|).
  { unfold preds. rw make_pred_context_length. exact motives_count. }
  assert (method_args_count : #|methods| = #|ctors|).
  { pose proof (Computation.Layout.make_ctor_context_assumption_count _ _ _ _ _ _ _ _ _ _ _
    generated_methods) as count.
    cbn [context_assumptions] in count. rw (assumption_context_length _ ctor_assumptions) in count.
    rw Computation.Layout.constructor_method_count_enumeration in methods_count. lia. }
  assert (outer_subst : context_subst outer (uniform_args ++ motives ++ methods) outer_values).
  { apply mk_ctx_subst_spec. unfold outer.
    rw !context_assumptions_app (assumption_context_length _ ctor_assumptions)
      (assumption_context_length _ pred_assumptions) -uniform_arg_count.
    rw !length_app method_args_count motive_args_count. lia. }
  assert (pred_subst : context_subst (preds ++ uniform) (uniform_args ++ motives)
    (List.rev motives ++ uniform_values)).
  { pose proof (Computation.FixCase.context_subst_assumptions_prefix preds uniform uniform_args uniform_values
      (List.rev motives) (assumption_context_of_boolean _ pred_assumptions)
      ltac:(rw List.length_rev;exact motive_args_count) uniform_subst) as canonical.
    now rw List.rev_involutive in canonical. }
  assert (outer_subst' : context_subst outer (uniform_args ++ motives ++ methods)
    (List.rev methods ++ List.rev motives ++ uniform_values)).
  { pose proof (Computation.FixCase.context_subst_assumptions_prefix ctors (preds ++ uniform)
      (uniform_args ++ motives) (List.rev motives ++ uniform_values) (List.rev methods)
      (assumption_context_of_boolean _ ctor_assumptions)
      ltac:(rw List.length_rev;exact method_args_count) pred_subst) as canonical.
    rw List.rev_involutive -app_assoc in canonical. exact canonical. }
  pose proof (context_subst_fun outer_subst outer_subst') as outer_values_eq.
  exact outer_values_eq.
Qed.

(** Project parameters through the substitution containing recursive function values. *)
Lemma generated_parameter_projection_with_recursive_values {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind u s ty body
    (layout : GenerationLayout.body_generation_layout mib ind u s ty body)
    component k ctor params motives methods real_args (fixed : list term) :
  let uniform := GenerationLayout.layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := GenerationLayout.layout_nonuniform _ _ _ _ _ _ layout in
  let ctors := GenerationLayout.layout_ctors _ _ _ _ _ _ layout in
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let preds := P.make_pred_context ind.(inductive_mind) u mib s uniform nonuniform in
  let outer := ctors ++ preds ++ uniform in
  let uniform_args := firstn n params in
  let nonuniform_args := skipn n params in
  let outer_values := mk_ctx_subst outer (uniform_args ++ motives ++ methods) in
  let indices := cstr_node_indices ind mib ctor u (params ++ real_args) in
  let node := tConstruct ind k u (params ++ real_args) in
  let rest := nonuniform_args ++ indices ++ [node] in
  let τ := subst_consn (List.rev rest ++ outer_values ++ fixed) ids in
  let param_values := mk_ctx_subst (subst_instance u mib.(ind_params)) params in
  on_inductive (lift_typing typing) (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets (count_uniform_parameters ind.(inductive_mind) mib) (List.rev mib.(ind_params))
    = true ->
  indices_without_lets mib = true ->
    declared_constructor Σ (ind,k) mib component ctor ->
  #|fixed| = #|mib.(ind_bodies)| ->
  #|params| = mib.(ind_npars) -> #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EliminatorComputation.constructor_method_count mib ->
  forall j, j < #|subst_instance u mib.(ind_params)| ->
  τ (S #|P.get_indices u component| +
    (if j <? #|nonuniform| then j else #|mib.(ind_bodies)| + #|ctors| + j)) =
  nth j param_values (tRel 0).
Proof.
  intros uniform nonuniform ctors n preds outer uniform_args nonuniform_args outer_values indices node
    rest τ param_values
    formed source_parameter_lets source_index_lets declared fixed_count params_count motives_count
      methods_count j bound.
  pose proof (GenerationLayout.layout_split _ _ _ _ _ _ layout) as split_params.
  pose proof (GenerationLayout.layout_methods _ _ _ _ _ _ layout) as generated_methods.
  pose proof (get_params_sep_partition _ _ _ _ _ split_params) as params_partition.
  fold uniform nonuniform n in split_params, params_partition.
  destruct (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
    (count_uniform_parameters_bound _ _) split_params)
    as [uniform_count param_count].
  destruct (get_params_sep_shape _ _ _ _ _ (local_parameter_count formed)
    (source_parameter_lets) split_params) as [nonuniform_assumptions nonuniform_length].
  assert (uniform_arg_count : #|uniform_args| = context_assumptions uniform).
  { unfold uniform_args. rw length_firstn params_count uniform_count. fold n.
    apply Nat.min_l. unfold n. apply count_uniform_parameters_bound. }
  assert (nonuniform_arg_count : #|nonuniform_args| = #|nonuniform|).
  { unfold nonuniform_args. rw length_skipn params_count nonuniform_length. reflexivity. }
  set (uniform_values := mk_ctx_subst uniform uniform_args).
  assert (uniform_subst : context_subst uniform uniform_args uniform_values).
  { apply mk_ctx_subst_spec. symmetry. exact uniform_arg_count. }
  assert (parameter_subst : context_subst (nonuniform ++ uniform) (uniform_args ++ nonuniform_args)
    param_values).
  { unfold uniform_args,nonuniform_args. rw firstn_skipn -params_partition.
    apply mk_ctx_subst_spec. rw context_assumptions_subst_instance (local_parameter_count formed).
      symmetry. exact params_count. }
  assert (parameter_values : param_values = List.rev nonuniform_args ++ uniform_values).
  { eapply assumption_prefix_substitution_exact; [apply assumption_context_of_boolean;exact
    nonuniform_assumptions|
      exact nonuniform_arg_count|exact uniform_subst|exact parameter_subst]. }
  assert (pred_assumptions : is_assumption_context preds = true).
  { apply make_pred_context_assumptions. }
  assert (ctor_assumptions : is_assumption_context ctors = true).
  { exact (make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _ generated_methods eq_refl). }
  assert (motive_args_count : #|motives| = #|preds|).
  { unfold preds. rw make_pred_context_length. exact motives_count. }
  assert (method_args_count : #|methods| = #|ctors|).
  { pose proof (Computation.Layout.make_ctor_context_assumption_count _ _ _ _ _ _ _ _ _ _ _
    generated_methods) as count.
    cbn [context_assumptions] in count. rw (assumption_context_length _ ctor_assumptions) in count.
    rw Computation.Layout.constructor_method_count_enumeration in methods_count. lia. }
  have outer_values_eq := generated_outer_substitution_values Σ mib ind u s ty body layout
    params motives methods formed params_count motives_count methods_count.
  change (outer_values = List.rev methods ++ List.rev motives ++ uniform_values) in outer_values_eq.
  assert (indices_count : #|indices| = #|P.get_indices u component|).
  { pose proof declared as [[lookup selected] constructed].
    unfold indices,cstr_node_indices,P.get_indices. rw !length_map.
    exact (@local_constructor_index_count cf gc (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib formed
      source_index_lets _ _ _ _ selected constructed). }
  set (prefix := List.rev (indices ++ [node])).
  set (before := List.rev nonuniform_args).
  set (inserted := List.rev methods ++ List.rev motives).
  assert (all_values : List.rev rest ++ outer_values ++ fixed = prefix ++ before ++ inserted ++
    (uniform_values ++ fixed)).
  { unfold rest,prefix,before,inserted. rw List.rev_app_distr outer_values_eq. now rw -!app_assoc. }
  assert (prefix_count : #|prefix| = S #|P.get_indices u component|).
  { unfold prefix. rw List.length_rev length_app indices_count. cbn [length]. lia. }
  assert (before_count : #|before| = #|nonuniform|) by (unfold before;now rw List.length_rev
    nonuniform_arg_count).
  assert (inserted_count : #|inserted| = #|mib.(ind_bodies)| + #|ctors|).
  { unfold inserted. rw !length_app !List.length_rev method_args_count motives_count. lia. }
  unfold τ. rw all_values -before_count -inserted_count -prefix_count inserted_parameter_block.
  unfold before. rw app_assoc -parameter_values subst_consn_app.
  have in_params : j < #|param_values|.
  { pose proof (context_subst_length parameter_subst) as count. now rw -count -params_partition. }
  rw (subst_consn_lt in_params).
  unfold subst_fn. destruct (nth_error param_values j) as [value|] eqn:found.
  - symmetry. exact (nth_error_nth _ _ _ found).
  - apply nth_error_None in found. lia.
Qed.

(** A field type is closed at its declared context depth. *)
Local Lemma closed_context_field_type n (ctx : context) i (d : context_decl) :
  closedn_ctx n ctx -> nth_error ctx i = Some d ->
  closedn (#|ctx| - S i + n) d.(decl_type).
Proof.
  induction ctx as [|head ctx ih] in i |- *; [destruct i;discriminate|].
  rw closedn_ctx_cons. move/andP=> [tail head_closed].
  destruct i as [|i]; cbn [nth_error]; intro found.
  - injection found as ->. cbn [length Nat.sub]. replace (S #|ctx| - 1 + n) with (n + #|ctx|) by lia.
    destruct d as [na [value|] A sd]; cbn [closed_decl test_decl decl_body decl_type] in head_closed |- *;
      [exact (proj2 (andb_prop _ _ head_closed))|exact head_closed].
  - apply (ih _ tail found).
Qed.

(** Project the constructor field type through the full recursive substitution. *)
Lemma generated_constructor_field_type_projection_with_recursive_values {cf : checker_flags} {gc :
  GuardChecker}
    (Σ : global_env_ext) mib ind u s ty body
    (layout : GenerationLayout.body_generation_layout mib ind u s ty body)
    component k ctor params motives methods real_args (fixed : list term) sub i source actual :
  let uniform := GenerationLayout.layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := GenerationLayout.layout_nonuniform _ _ _ _ _ _ layout in
  let ctors := GenerationLayout.layout_ctors _ _ _ _ _ _ layout in
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let outer := GenerationLayout.body_outer ind.(inductive_mind) u mib s uniform nonuniform ctors in
  let outer_values := mk_ctx_subst outer (firstn n params ++ motives ++ methods) in
  let indices := cstr_node_indices ind mib ctor u (params ++ real_args) in
  let node := tConstruct ind k u (params ++ real_args) in
  let τ := subst_consn (List.rev (skipn n params ++ indices ++ [node]) ++ outer_values ++ fixed) ids in
  let raw_params := subst_instance u mib.(ind_params) in
  let raw := subst_instance u ctor.(cstr_args) in
  let fields := PCUICEnvironment.lift_context (S #|P.get_indices u component|) 0
    (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + #|ctors|) #|nonuniform| raw) in
  wf Σ -> on_inductive (lift_typing typing) (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets (count_uniform_parameters ind.(inductive_mind) mib) (List.rev mib.(ind_params))
    = true ->
  indices_without_lets mib = true ->
    declared_constructor Σ (ind,k) mib component ctor ->
  #|fixed| = #|mib.(ind_bodies)| ->
  #|params| = mib.(ind_npars) -> #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EliminatorComputation.constructor_method_count mib ->
  make_context_subst (List.rev raw) real_args (mk_ctx_subst raw_params params) = Some sub ->
  nth_error raw i = Some source -> nth_error fields i = Some actual ->
  inst (subst_consn (firstn #|raw| sub) τ) (lift0 (S i) actual.(decl_type)) =
    subst0 (skipn (S i) sub) source.(decl_type).
Proof.
  intros uniform nonuniform ctors n outer outer_values indices node τ raw_params raw fields
    wfΣ formed source_parameter_lets source_index_lets declared fixed_count params_count motives_count
      methods_count made source_at actual_at.
  assert (param_subst : context_subst raw_params params (mk_ctx_subst raw_params params)).
  { apply mk_ctx_subst_spec. unfold raw_params. rw context_assumptions_subst_instance
    (local_parameter_count formed).
    symmetry. exact params_count. }
  destruct (field_substitution_preserves_parameters _ _ _ _ made) as [sub_count sub_tail].
  rw List.length_rev in sub_count,sub_tail.
  pose proof (context_subst_length param_subst) as param_count.
  assert (raw_closed : closedn_ctx #|raw_params| raw).
  { unfold raw_params,raw. rw subst_instance_length closedn_subst_instance_context.
    exact (declared_constructor_closed_args (wfΣ:=wfΣ) declared). }
  eapply (constructor_field_type_substitution_at sub τ raw #|raw_params| #|nonuniform|
    #|P.get_indices u component| (#|mib.(ind_bodies)| + #|ctors|) i source actual);
    [lia|exact source_at|exact actual_at|exact (closed_context_field_type _ _ _ _ raw_closed source_at)|].
  intros j bound.
  pose proof (generated_parameter_projection_with_recursive_values Σ mib ind u s ty body layout component
    k ctor params motives methods real_args fixed formed source_parameter_lets source_index_lets declared
    fixed_count params_count motives_count methods_count j bound) as projected.
  change (τ (S #|P.get_indices u component| +
    (if j <? #|nonuniform| then j else #|mib.(ind_bodies)| + #|ctors| + j)) =
    nth j (mk_ctx_subst raw_params params) (tRel 0)) in projected.
  rw projected. rewrite <- nth_skipn. now rw sub_tail.
Qed.

(** Decompose a term with a recursive signature into its local telescope and inductive head. *)
Lemma recursive_signature_telescope A sd ind n :
  recursive_signature A = Some (ind,n) ->
  ∑ locals ui args r, decompose_prod_decls A sd = (locals,tInd ind ui args,r) × #|args| = n.
Proof.
  induction A using term_forall_list_ind in sd,ind,n |- *;
    cbn [recursive_signature]; intro signature; try discriminate.
  - destruct (IHA2 sB ind n signature) as [locals [ui [args [r [split size]]]]].
    exists (locals ++ [vass n0 sA A1]),ui,args,r. split; [cbn [decompose_prod_decls]; now rw split|exact
      size].
  - destruct (IHA3 sd ind n signature) as [locals [ui [args [r [split size]]]]].
    exists (locals ++ [vdef n0 sB A1 A2]),ui,args,r. split; [cbn [decompose_prod_decls]; now rw
      split|exact size].
  - injection signature as <- <-. exists [],u,args,sd. split; reflexivity.
  - exact (IHA s ind n signature).
Qed.

(** Identify the specified recursive hypothesis after direct instantiation. *)
Lemma recursive_field_hypothesis_instantiated_direct target_defs mib kn u s motives methods values
  source_type field
    σ Γ position d locals ind ui args r value :
  nth_error Γ position = Some d ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) = (locals,tInd ind ui args,r) ->
  recursive_signature source_type = recursive_signature (lift0 (S position) d.(decl_type)) ->
  inst σ (lift0 (S position) d.(decl_type)) = subst0 values source_type ->
  σ position = field -> eqb kn ind.(inductive_mind) = true ->
  apply_source_rel (locals ++ Γ) (position + #|locals|) (context_arguments locals 0) = Some value ->
  let ctx := inst_context σ locals in
  let depth := #|locals| in
  let actual_args := map (inst (⇑^depth σ)) args in
  let actual_value := inst (⇑^depth σ) value.(annotated_value) in
  let target_type := option_get (tRel 0)
    (option_map dtype (nth_error target_defs ind.(inductive_ind))) in
  let call := EC.build_full_telescope_application (lift0 depth target_type) s
    (lift0 depth (tFix target_defs ind.(inductive_ind)))
    (EC.eliminator_arguments mib kn (firstn mib.(ind_npars) actual_args)
      (map (lift0 depth) motives) (map (lift0 depth) methods)
      (skipn mib.(ind_npars) actual_args) actual_value) in
  EC.recursive_field_hypothesis target_defs mib kn u s motives methods values source_type field =
    Some (it_mkLambda_or_LetIn ctx call.2 s call.1).
Proof.
  intros selected decomposed signatures types variable own made ctx depth actual_args actual_value
    target_type call.
  assert (signature : recursive_signature source_type = Some (ind,#|args|)).
  { pose proof (recursive_signature_decompose (lift0 (S position) d.(decl_type)) d.(decl_sort)) as signature.
    rw decomposed in signature. rw signatures. symmetry. exact signature. }
  destruct (recursive_signature_telescope source_type d.(decl_sort) ind #|args| signature)
    as [source_locals [source_ui [source_args [source_r [source_split source_count]]]]].
  assert (types_inst : inst σ (lift0 (S position) d.(decl_type)) = inst (subst_consn values ids) source_type).
  { now rw -subst0_inst. }
  pose proof (decomposed_inductive_inst_agreement σ (subst_consn values ids)
    _ _ _ _ _ _ _ _ _ _ _ _ _ decomposed source_split types_inst) as [same_ind same_ui].
  subst source_ui.
  destruct (decompose_prod_decls_inst_agreement σ (subst_consn values ids)
    _ _ _ _ _ _ _ _ _ _ _ decomposed source_split types_inst) as [contexts arguments].
  assert (lengths : #|locals| = #|source_locals|).
  { pose proof (f_equal (@length context_decl) contexts) as count.
    now rw !inst_context_length in count. }
  pose proof (instantiated_source_field_application_exact σ Γ position d locals ind ui args r value
    selected decomposed made) as field_application.
  unfold EC.recursive_field_hypothesis.
  rw (source_telescope_decomposition _ _ _ _ _ source_split) own.
  rw subst_context0_inst_context -contexts.
  rw inst_context_length.
  rw -subst0_inst in types_inst.
  rw -types -variable.
  rw -field_application.
  unfold call, target_type, actual_args, actual_value, ctx, depth.
  assert (rewritten_arguments : map (subst values #|locals|) source_args = map (inst (⇑^#|locals| σ)) args).
  { symmetry. rw arguments. apply map_ext. intro arg. rw lengths. symmetry. apply subst_inst'. }
  rw rewritten_arguments.
  reflexivity.
Qed.

(** Substitute through a context whose locally bound entries are already instantiated. *)
Local Lemma substitute_instantiated_bound_context entries σ value :
  subst0 entries (inst (up #|entries| σ) value) = inst (subst_consn entries σ) value.
Proof.
  rw (inst_ext _ _ (up_Upn (n:=#|entries|) (σ:=σ)) value).
  rw subst0_inst inst_assoc. apply inst_ext. apply Upn_comp. reflexivity.
Qed.

(** Identify the field substitution produced by constructor iota reduction. *)
Lemma constructor_iota_field_substitution ind mib ctor u p br σ params real_args param_values fullsub :
  let raw := subst_instance u ctor.(cstr_args) in
  context_assumptions mib.(ind_params) = #|params| ->
  #|params| = mib.(ind_npars) ->
  context_subst (subst_instance u mib.(ind_params)) params param_values ->
  make_context_subst (List.rev raw) real_args param_values = Some fullsub ->
  (inst_predicate σ p).(pparams) = params -> p.(puinst) = u ->
  br.(bcontext) = cstr_branch_context ind mib ctor ->
  iota_red mib.(ind_npars) (inst_predicate σ p) (params ++ real_args) (inst_branch σ br) =
    inst (subst_consn (firstn #|raw| fullsub) σ) br.(bbody).
Proof.
  intros raw params_count npars parameters fields predicate_params instance branch_context.
  pose proof (make_context_subst_rec_spec (subst_instance u mib.(ind_params)) params param_values
    (List.rev raw) real_args fullsub parameters fields) as all_arguments.
  rw List.rev_involutive in all_arguments.
  destruct (context_subst_app all_arguments) as [field_arguments parameter_arguments].
  pose proof (field_substitution_preserves_parameters _ _ _ _ fields)
    as [sub_count sub_tail].
  rw List.length_rev in sub_count,sub_tail.
  rw sub_tail context_assumptions_subst_instance params_count skipn_all_app in field_arguments.
  assert (field_context : inst_case_context params u (cstr_branch_context ind mib ctor) =
    subst_context param_values 0 raw).
  { unfold inst_case_context, cstr_branch_context.
    symmetry. exact (subst_context_params_expand_lets_gen u mib ctor.(cstr_args) params param_values
      params_count parameters). }
  unfold iota_red, inst_case_branch_context. cbn [inst_branch map_branch_shift bcontext bbody].
  rw predicate_params. cbn [inst_predicate map_predicate_shift puinst].
  rw instance branch_context -npars skipn_all_app field_context.
  rw -(context_subst_subst_expand_lets _ _ _ _ 0 field_arguments).
  assert (entry_count : #|firstn #|raw| fullsub| = #|raw|).
  { rw length_firstn sub_count. lia. }
  assert (cache_count : #|cstr_branch_context ind mib ctor| = #|raw|).
  { unfold raw. rw cstr_branch_context_length subst_instance_length. reflexivity. }
  rw cache_count.
  pose proof (substitute_instantiated_bound_context (firstn #|raw| fullsub) σ br.(bbody)) as combined.
  rw entry_count in combined. exact combined.
Qed.


End GeneratedArguments.

End SourceInstantiation.
Export SourceInstantiation.

(** Recover the selected constructor method and its typed application spine. *)
Module MethodApplications.

Section SelectedMethods.

(** Project the selected method variable after instantiating the branch context. *)
Lemma branch_method_variable_projection fields rest methods tail focus :
  focus < #|methods| ->
  inst (subst_consn fields (subst_consn (rest ++ List.rev methods ++ tail) ids))
    (tRel (#|fields| + #|rest| + (#|methods| - S focus))) =
    nth focus methods (tRel 0).
Proof.
  intro bound.
  replace (#|fields| + #|rest| + (#|methods| - S focus))
    with (#|fields| + (#|rest| + (#|methods| - S focus))) by lia.
  rw method_variable_substitution_prefix !subst_consn_app.
  rw (subst_consn_ge (l:=rest) (i:=#|rest| + (#|methods| - S focus)) ltac:(lia)).
  replace (#|rest| + (#|methods| - S focus) - #|rest|) with (#|methods| - S focus) by lia.
  pose proof (nth_error_rev methods focus bound) as found.
  rw (nth_error_nth' methods (tRel 0) bound) in found.
  apply substitution_at_declared_entry. symmetry. exact found.
Qed.

End SelectedMethods.

Section RecursiveComponents.

(** Locate a component fixpoint in the generated mutual recursive substitution. *)
Local Lemma direct_eliminator_fix_subst_at defs j :
  j < #|defs| -> nth_error (fix_subst defs) (#|defs| - S j) = Some (tFix defs j).
Proof.
  intro bound. rw recursive_subst_fix.
  induction (#|defs|) as [|n ih] in j,bound |- *; [lia|].
  destruct (Nat.eq_dec j n) as [->|different].
  - replace (S n - S n) with 0 by lia. reflexivity.
  - replace (S n - S j) with (S (n - S j)) by lia.
    cbn [recursive_subst]. apply ih. lia.
Qed.

(** A branch sees the constructor arguments, the case binders, the shared
    telescope, then the mutual functions. Instantiation therefore maps the
    selected recursive variable directly to its [tFix] component. *)
Lemma direct_eliminator_recursive_slot defs field_values case_values shared_values depth focus :
  let σ := subst_consn field_values
    (subst_consn (case_values ++ shared_values ++ fix_subst defs) ids) in
  focus < #|defs| ->
  inst (⇑^depth σ)
    (tRel (depth + #|field_values| + #|case_values| + #|shared_values| + (#|defs| - S focus))) =
  lift0 depth (tFix defs focus).
Proof.
  intros σ bound.
  set slot := #|defs| - S focus.
  have at_slot := direct_eliminator_fix_subst_at defs focus bound.
  have found : nth_error (case_values ++ shared_values ++ fix_subst defs)
    (#|case_values| + #|shared_values| + slot) = Some (tFix defs focus).
  { rw nth_error_app_ge; [lia|].
    replace (#|case_values| + #|shared_values| + slot - #|case_values|)
      with (#|shared_values| + slot) by lia.
    rw nth_error_app_ge; [lia|].
    replace (#|shared_values| + slot - #|shared_values|) with slot by lia.
    exact at_slot. }
  set pos := #|field_values| + #|case_values| + #|shared_values| + slot.
  have image : σ pos = tFix defs focus.
  { unfold σ, pos. rw subst_consn_ge; [lia|].
    replace (#|field_values| + #|case_values| + #|shared_values| + slot - #|field_values|)
      with (#|case_values| + #|shared_values| + slot) by lia.
    exact (substitution_at_declared_entry _ ids _ _ found). }
  replace (depth + #|field_values| + #|case_values| + #|shared_values| + slot)
    with (depth + pos) by (unfold pos; lia).
  change (((shiftk depth) ∘s (⇑^depth σ)) pos = lift0 depth (tFix defs focus)).
  rw shiftn_Upn. unfold subst_compose. cbn [inst]. now rw image -lift0_inst.
Qed.

(** Look up the generated function used by a recursive field call. *)
Lemma generated_recursive_function_lookup kn u mib s uniform nonuniform ctors types defs near j d :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let full_types := map (fun ty => close_prods outer ty.2 ty.1) types in
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  nth_error defs j = Some d ->
  let position := #|near| + (#|mib.(ind_bodies)| - S j) in
  ∑ recursive_decl,
    nth_error (near ++ generated_fix_context s full_types) position = Some recursive_decl ×
    recursive_decl.(decl_sort) = d.(dsort) ×
    lift0 (S position) recursive_decl.(decl_type) = lift0 (#|near| + #|mib.(ind_bodies)|) d.(dtype).
Proof.
  intros outer full_types returns definitions selected position.
  pose proof (GenerationLayout.return_types_length _ _ _ _ _ _ _ _ returns) as type_count.
  destruct (body_definition_data kn u mib s uniform nonuniform ctors types defs j d definitions selected)
    as [component [ty [out [component_at [type_at [case_generated body_shape]]]]]].
  set whole := close_prods outer ty.2 ty.1.
  have at_full : nth_error full_types j = Some whole.
  { unfold full_types. now rw nth_error_map type_at. }
  exists (vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) whole.2 (lift0 j whole.1)).
  split.
  - unfold position. rw nth_error_app_ge; [lia|].
    replace (#|near| + (#|mib.(ind_bodies)| - S j) - #|near|)
      with (#|mib.(ind_bodies)| - S j) by lia.
    have same : #|full_types| = #|mib.(ind_bodies)| by now rw /full_types length_map.
    rw -same. exact (generated_fix_context_lookup s full_types j whole at_full).
  - rw body_shape. cbn [dsort dtype]. split; [reflexivity|].
    cbn [vass decl_type]. rw simpl_lift; try lia.
    pose proof (nth_error_Some_length component_at). unfold position. f_equal. lia.
Qed.

(** Identify the full type of a generated recursive component. *)
Lemma generated_recursive_component_type kn u mib s uniform nonuniform ctors types defs j d :
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  nth_error defs j = Some d ->
  ∑ component result,
    (nth_error mib.(ind_bodies) j = Some component) ×
    let inner := P.make_return_context kn u j component uniform nonuniform (#|mib.(ind_bodies)| + #|ctors|) in
    let outer := body_outer kn u mib s uniform nonuniform ctors in
    (d.(dtype) = it_mkProd_or_LetIn (inner ++ outer) s result) ×
    (d.(dsort) = it_sort_of_prod (inner ++ outer) s) × (isApp result = true).
Proof.
  intros returns definitions selected.
  destruct (body_definition_data kn u mib s uniform nonuniform ctors types defs j d definitions selected)
    as [component [ty [out [component_at [type_at [case_generated body_shape]]]]]].
  destruct (sequence_options_spec _ _ returns) as [_ entries]. specialize (entries j).
  rw nth_error_mapi component_at type_at in entries. cbn [option_map] in entries.
  injection entries as returned.
  unfold P.make_return_type in returned.
  match type of returned with
  | context [P.make_pred ?Γ ?position ?params ?indices ?value] =>
    destruct (P.make_pred Γ position params indices value) as [pred|] eqn:made
  end; [|discriminate].
  injection returned as ty_shape.
  exists component,pred.(annotated_value). split; [exact component_at|].
  rw body_shape -ty_shape. cbn [dtype dsort close_prods fst snd].
  rw it_mkProd_or_LetIn_app it_sort_of_prod_app. split; [reflexivity|]. split; [reflexivity|].
  exact (make_pred_isApp _ _ _ _ _ _ made).
Qed.

(** An identity substitution preserves the application spine. *)
Local Lemma inst_substitution_identity_spine values τ :
  map (inst (subst_consn values τ)) (idsn #|values|) = values.
Proof.
  apply nth_error_ext. intro i.
  destruct (Nat.ltb_spec i #|values|) as [bound|outside].
  - rw nth_error_map (idsn_lt bound). cbn [option_map inst].
    destruct (nth_error values i) as [value|] eqn:found.
    + now rw (substitution_at_declared_entry _ _ _ _ found).
    + apply nth_error_None in found. lia.
  - assert (left_none : nth_error (map (inst (subst_consn values τ)) (idsn #|values|)) i = None).
    { apply nth_error_None. rw length_map idsn_length. lia. }
    rw left_none. symmetry. apply nth_error_None. lia.
Qed.

(** Instantiate canonical arguments referring to an entire substitution block. *)
Local Lemma context_arguments_substitution_block ctx prefix args tail :
  assumption_context ctx -> #|args| = #|ctx| ->
  map (inst (subst_consn (prefix ++ List.rev args ++ tail) ids))
    (context_arguments ctx #|prefix|) = args.
Proof.
  intros assumptions count.
  apply List.rev_inj.
  rw -map_rev (BodyTyping.FieldSubstitutions.assumption_context_arguments_offset_ids _ _ assumptions) map_map.
  transitivity (map (inst (subst_consn (List.rev args ++ tail) ids)) (idsn #|ctx|)).
  - apply map_ext. intro t. cbn [Basics.compose]. rw subst_consn_app. apply inst_substitution_prefix_lift.
  - rw -count -(List.length_rev args) subst_consn_app inst_substitution_identity_spine.
    reflexivity.
Qed.

(** Project the non-uniform parameter arguments of a branch. *)
Lemma branch_nonuniform_arguments_projection nonuniform args indices node fixed outer_values fields :
  assumption_context nonuniform -> #|args| = #|nonuniform| ->
  map (inst (subst_consn fields
    (subst_consn (List.rev (args ++ indices ++ [node]) ++ outer_values ++ fixed) ids)))
    (context_arguments nonuniform (#|fields| + S #|indices|)) = args.
Proof.
  intros assumptions count.
  rw context_arguments_substitution_prefix.
  rw List.rev_app_distr.
  set (prefix := List.rev (indices ++ [node])).
  assert (prefix_count : #|prefix| = S #|indices|).
  { unfold prefix. rw List.length_rev length_app. cbn [length]. lia. }
  rw -!app_assoc -prefix_count.
  exact (context_arguments_substitution_block _ _ _ _ assumptions count).
Qed.
End RecursiveComponents.

Section AppliedMethods.

(** Pointwise agreement of substitutions implies agreement on canonical arguments. *)
Local Lemma context_arguments_substitution_images ctx σ τ offset base :
  (forall i, i < #|ctx| -> σ (offset+i) = τ (base+i)) ->
  map (inst σ) (context_arguments ctx offset) = map (inst τ) (context_arguments ctx base).
Proof.
  induction ctx as [|d ctx ih] in offset,base |- *; intro images; [reflexivity|].
  rw !context_arguments_cons_offset !map_app.
  assert (tail : forall i, i < #|ctx| -> σ (S offset+i) = τ (S base+i)).
  { intros i bound. replace (S offset+i) with (offset+S i) by lia.
    replace (S base+i) with (base+S i) by lia. apply images. cbn. lia. }
  rw (ih (S offset) (S base) tail).
  destruct d.(decl_body); [reflexivity|]. cbn [map inst].
  pose proof (images 0 ltac:(cbn;lia)) as head. rw !Nat.add_0_r in head. now rw head.
Qed.

(** Branch arguments and case binders precede the shared telescope. Its
    references read exactly the supplied eliminator arguments even when
    additional mutual functions follow it in the substitution. *)
Lemma branch_shared_arguments_projection ctx n args values fields locals fixed :
  context_subst ctx args values ->
  map (inst (subst_consn fields (subst_consn (locals ++ values ++ fixed) ids)))
    (context_arguments (lift_context n 0 ctx) (#|fields| + #|locals|)) = args.
Proof.
  intro made. rw context_arguments_lift context_arguments_substitution_prefix.
  rw subst_consn_app -(Nat.add_0_r #|locals|) context_arguments_substitution_prefix.
  transitivity (map (inst (subst_consn values ids)) (context_arguments ctx 0)).
  - apply context_arguments_substitution_images. intros i bound.
    have inside : i < #|values| by now rw -(context_subst_length made).
    cbn [Nat.add]. rw subst_consn_app !subst_consn_lt //.
  - transitivity (map (subst0 values) (context_arguments ctx 0)).
    + apply map_ext. intro t. symmetry. apply subst0_inst.
    + rw context_arguments_extended. exact (context_subst_subst_to_extended_list_k made).
Qed.

(** Project uniform arguments through the recursive function substitution. *)
Lemma generated_uniform_arguments_projection_with_recursive_values {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body)
    component k ctor params motives methods real_args (fixed : list term) :
  let uniform := layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := layout_nonuniform _ _ _ _ _ _ layout in
  let ctors := layout_ctors _ _ _ _ _ _ layout in
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let outer := body_outer ind.(inductive_mind) u mib s uniform nonuniform ctors in
  let values := mk_ctx_subst outer (firstn n params ++ motives ++ methods) in
  let rest := skipn n params ++ cstr_node_indices ind mib ctor u (params++real_args) ++
    [tConstruct ind k u (params++real_args)] in
  let τ := subst_consn (List.rev rest ++ values ++ fixed) ids in
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  let depth := S #|P.get_indices u component| + #|nonuniform| in
  on_inductive (lift_typing typing) (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets (count_uniform_parameters ind.(inductive_mind) mib) (List.rev mib.(ind_params))
    = true ->
  indices_without_lets mib = true ->
    declared_constructor Σ (ind,k) mib component ctor ->
  #|fixed| = #|mib.(ind_bodies)| ->
  #|params| = mib.(ind_npars) -> #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EC.constructor_method_count mib ->
  map (inst τ) (context_arguments uniform (extra+depth)) = firstn n params.
Proof.
  intros uniform nonuniform ctors n outer values rest τ extra depth formed source_parameter_lets
    source_index_lets declared fixed_count params_count motives_count methods_count.
  pose proof (layout_split _ _ _ _ _ _ layout) as split_params.
  pose proof (get_params_sep_partition _ _ _ _ _ split_params) as partition.
  fold uniform nonuniform n in split_params,partition.
  pose proof (proj1 (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
    (count_uniform_parameters_bound _ _) split_params)) as uniform_count.
  set (param_values := mk_ctx_subst (subst_instance u mib.(ind_params)) params).
  assert (param_subst : context_subst (nonuniform++uniform) params param_values).
  { rw -partition. apply mk_ctx_subst_spec.
    rw context_assumptions_subst_instance (local_parameter_count formed). symmetry. exact params_count. }
  assert (uniform_arg_count : #|firstn n params| = context_assumptions uniform).
  { rw length_firstn params_count uniform_count. apply Nat.min_l. apply count_uniform_parameters_bound. }
  assert (param_partition : context_subst (nonuniform++uniform) (firstn n params ++ skipn n params)
    param_values).
  { now rw firstn_skipn. }
  pose proof (Computation.FixCase.context_arguments_substitution_partition nonuniform uniform
    (firstn n params) (skipn n params) param_values param_partition uniform_arg_count).1 as projected.
  assert (same : map (inst τ) (context_arguments uniform (extra+depth)) =
      map (inst (subst_consn param_values ids)) (context_arguments uniform #|nonuniform|)).
  { apply context_arguments_substitution_images. intros i bound.
    pose proof (generated_parameter_projection_with_recursive_values Σ mib ind u s ty body layout
      component k ctor params motives methods real_args fixed formed source_parameter_lets
      source_index_lets declared fixed_count params_count motives_count methods_count (#|nonuniform|+i))
      as image.
    specialize (image ltac:(rw partition length_app; lia)).
    change (τ (S #|P.get_indices u component| +
      (if #|nonuniform|+i <? #|nonuniform| then #|nonuniform|+i else extra+(#|nonuniform|+i))) =
      nth (#|nonuniform|+i) param_values (tRel 0)) in image.
    destruct (Nat.ltb_spec (#|nonuniform|+i) #|nonuniform|); [lia|].
    unfold depth. replace (extra+(S #|P.get_indices u component| + #|nonuniform|)+i)
      with (S #|P.get_indices u component|+(extra+(#|nonuniform|+i))) by lia.
    rw image. cbn [inst]. symmetry. apply substitution_nth.
    pose proof (context_subst_length param_subst) as count. rw length_app in count. lia. }
  rw same. transitivity (map (subst0 param_values) (context_arguments uniform #|nonuniform|)).
  - apply map_ext. intro argument. symmetry. apply subst0_inst.
  - exact projected.
Qed.

(** Instantiate canonical arguments beneath additional local binders. *)
Local Lemma context_arguments_substitution_under_locals depth σ ctx offset :
  map (inst (⇑^depth σ)) (context_arguments ctx (depth+offset)) =
  map (lift0 depth) (map (inst σ) (context_arguments ctx offset)).
Proof.
  rw -(lift_context_arguments_above ctx offset depth 0 ltac:(lia)) !map_map.
  apply map_ext. intro arg. exact (inst_upn_lift depth σ arg).
Qed.

(** Commute annotation erasure with instantiation of an argument list. *)
Local Lemma map_annotation_skeleton_inst σ args :
  map annotation_skeleton (map (inst σ) args) =
  map (inst (fun i => annotation_skeleton (σ i))) (map annotation_skeleton args).
Proof. rw !map_map. apply map_ext. intro t. apply annotation_skeleton_inst. Qed.

(** The recursive call retains the uniform prefix after full instantiation. *)
Lemma generated_recursive_uniform_prefix_with_recursive_values {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body)
    component k ctor params motives methods real_args (fixed : list term) field_values position d locals
      recursive_ind instance args r :
  let uniform := layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := layout_nonuniform _ _ _ _ _ _ layout in
  let ctors := layout_ctors _ _ _ _ _ _ layout in
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let outer := body_outer ind.(inductive_mind) u mib s uniform nonuniform ctors in
  let values := mk_ctx_subst outer (firstn n params ++ motives ++ methods) in
  let rest := skipn n params ++ cstr_node_indices ind mib ctor u (params++real_args) ++
    [tConstruct ind k u (params++real_args)] in
  let τ := subst_consn (List.rev rest ++ values ++ fixed) ids in
  let σ := subst_consn field_values τ in
  let extra := #|mib.(ind_bodies)| + #|ctors| in
  let nindices := #|P.get_indices u component| in
  let fields := PCUICEnvironment.lift_context (S nindices) 0 (PCUICEnvironment.lift_context extra
    #|nonuniform| (subst_instance u ctor.(cstr_args))) in
  on_inductive (lift_typing typing) (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets (count_uniform_parameters ind.(inductive_mind) mib) (List.rev mib.(ind_params))
    = true ->
  indices_without_lets mib = true ->
    declared_constructor Σ (ind,k) mib component ctor ->
  #|fixed| = #|mib.(ind_bodies)| ->
  #|params| = mib.(ind_npars) -> #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EC.constructor_method_count mib ->
  #|field_values| = #|fields| ->
  nth_error fields position = Some d -> d.(decl_body) = None ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) = (locals,tInd recursive_ind
    instance args,r) ->
  eqb ind.(inductive_mind) recursive_ind.(inductive_mind) &&
    (recursive_ind.(inductive_ind) <? #|mib.(ind_bodies)|) ->
  map annotation_skeleton (firstn n (map (inst (⇑^#|locals| σ)) args)) =
  map annotation_skeleton (map (lift0 #|locals|) (firstn n params)).
Proof.
  intros uniform nonuniform ctors n outer values rest τ σ extra nindices fields
    formed source_parameter_lets source_index_lets declared fixed_count params_count motives_count
      methods_count field_count selected assumption decomposed recursive.
  pose proof declared as [[lookup component_at] ctor_at].
  pose proof (layout_split _ _ _ _ _ _ layout) as split_params.
  pose proof (get_params_sep_partition _ _ _ _ _ split_params) as partition.
  fold uniform nonuniform n in split_params,partition.
  pose proof (proj1 (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
    (count_uniform_parameters_bound _ _) split_params)) as uniform_count.
  pose proof (constructor_branch_recursive_uniform_arguments ind.(inductive_mind) mib component ctor u
    uniform nonuniform
    extra nindices position d locals recursive_ind instance args r
    (nth_error_In _ _ component_at) (nth_error_In _ _ ctor_at) partition uniform_count selected
      assumption decomposed recursive)
    as canonical_uniform.
  rw uniform_count in canonical_uniform.
  rw firstn_map map_annotation_skeleton_inst canonical_uniform -map_annotation_skeleton_inst.
  fold fields.
  replace (#|locals| + #|fields| + S nindices + #|nonuniform| + extra)
    with (#|locals| + (#|field_values| + (extra+(S nindices+#|nonuniform|)))) by lia.
  rw context_arguments_substitution_under_locals.
  unfold σ. rw context_arguments_substitution_prefix.
  pose proof (generated_uniform_arguments_projection_with_recursive_values Σ mib ind u s ty body layout
    component k ctor
    params motives methods real_args fixed formed source_parameter_lets source_index_lets declared
      fixed_count params_count motives_count methods_count) as projected.
  change (map (inst τ) (context_arguments uniform (extra+(S nindices+#|nonuniform|))) = firstn n params)
    in projected.
  now rw projected.
Qed.

End AppliedMethods.

End MethodApplications.
Export MethodApplications.

(** Relate generated recursive applications to the specified induction hypotheses. *)
Module MethodConversion.

Section MethodCongruence.
(** Construct the constructor field substitution from a correctly sized argument list. *)
Lemma constructor_field_substitution_exists mib ctor u params real_args :
  #|real_args| = context_assumptions ctor.(cstr_args) ->
  ∑ sub, make_context_subst (List.rev (subst_instance u ctor.(cstr_args))) real_args
    (mk_ctx_subst (subst_instance u mib.(ind_params)) params) = Some sub.
Proof.
  intro count.
  destruct (make_context_subst_context_assumptions (List.rev (subst_instance u ctor.(cstr_args))) real_args
    (mk_ctx_subst (subst_instance u mib.(ind_params)) params)) as [sub checked].
  - now rw context_assumptions_rev context_assumptions_subst_instance count.
  - now exists sub.
Qed.

End MethodCongruence.

Section RecursiveHypotheses.

(** The generated recursive call supplies the complete component argument list. *)
Local Lemma generated_recursive_call_arity kn u mib s uniform nonuniform ctors types defs near j d args
  call component :
  let outer := body_outer kn u mib s uniform nonuniform ctors in
  let full_types := map (fun ty => close_prods outer ty.2 ty.1) types in
  let position := #|near| + (#|mib.(ind_bodies)| - S j) in
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  nth_error defs j = Some d ->
  apply_rel (near ++ generated_fix_context s full_types) position args = Some call ->
  nth_error mib.(ind_bodies) j = Some component ->
  #|args| = context_assumptions (P.make_return_context kn u j component uniform nonuniform
    (#|mib.(ind_bodies)| + #|ctors|) ++ outer).
Proof.
  intros outer full_types position returns definitions selected generated given_component.
  destruct (generated_recursive_function_lookup kn u mib s uniform nonuniform ctors types defs near j d
    returns definitions selected) as [recursive_decl [found [declaration_sort function_type]]].
  fold position in found,function_type.
  destruct (generated_recursive_component_type kn u mib s uniform nonuniform ctors types defs j d
    returns definitions selected) as [actual_component [result [component_at [type_shape [sort_shape app]]]]].
  rw given_component in component_at. injection component_at as <-.
  set (inner := P.make_return_context kn u j component uniform nonuniform (#|mib.(ind_bodies)| +
    #|ctors|) ++ outer) in *.
  assert (canonical_type : lift0 (S position) recursive_decl.(decl_type) =
    it_mkProd_or_LetIn (lift_context (#|near| + #|mib.(ind_bodies)|) 0 inner) s
      (lift (#|near| + #|mib.(ind_bodies)|) #|inner| result)).
  { rw function_type type_shape lift_it_mkProd_or_LetIn Nat.add_0_r. reflexivity. }
  assert (canonical_sort : recursive_decl.(decl_sort) =
    it_sort_of_prod (lift_context (#|near| + #|mib.(ind_bodies)|) 0 inner) s).
  { now rw declaration_sort sort_shape it_sort_of_prod_lift. }
  assert (canonical_app : isApp (lift (#|near| + #|mib.(ind_bodies)|) #|inner| result) = true).
  { destruct result; cbn in app |- *; discriminate || reflexivity. }
  unfold apply_rel in generated.
  rw found canonical_type canonical_sort
    (decompose_closed_spine _ _ _ canonical_app) in generated.
  pose proof (apply_telescope_arity _ _ _ _ _ _ _ generated) as arity.
  rw context_assumptions_rev context_assumptions_lift_context in arity. exact arity.
Qed.

(** Partition the arguments passed to a recursive eliminator call. *)
Local Lemma eliminator_recursive_arguments kn mib params motives methods arguments value depth :
  let n := count_uniform_parameters kn mib in
  map annotation_skeleton (firstn n arguments) = map annotation_skeleton (map (lift0 depth) (firstn n
    params)) ->
  map annotation_skeleton (EC.eliminator_arguments mib kn (firstn mib.(ind_npars) arguments)
    (map (lift0 depth) motives) (map (lift0 depth) methods)
    (skipn mib.(ind_npars) arguments) value) =
  map annotation_skeleton (map (lift0 depth) (firstn n params ++ motives ++ methods) ++ skipn n arguments
    ++ [value]).
Proof.
  intros n prefix. unfold EC.eliminator_arguments. fold n.
  rw firstn_firstn (Nat.min_l _ _ (count_uniform_parameters_bound kn mib)).
  rw !map_app prefix.
  pose proof (skipn_firstn_partition arguments n mib.(ind_npars)
    (count_uniform_parameters_bound kn mib)) as split.
  repeat rw -app_assoc.
  rw (app_assoc (map annotation_skeleton (skipn n (firstn mib.(ind_npars) arguments)))
    (map annotation_skeleton (skipn mib.(ind_npars) arguments))
    (map annotation_skeleton [value])).
  now rw -map_app split.
Qed.
(** Store the argument skeleton in an application annotation for the erasure comparison. *)
Local Definition retained_application_argument (arg : term) : app_annot :=
  mk_app_annot (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0
    (tSort Sort.type0) (tSort Sort.type0) (annotation_skeleton arg).

(** Erase annotations from a direct application spine. *)
Local Lemma direct_skeleton_mkApps head spine :
  annotation_skeleton (mkApps head spine) =
  mkApps (annotation_skeleton head) (map (fun arg => retained_application_argument arg.(aa_arg)) spine).
Proof.
  induction spine as [|[na sa sb A B arg] spine ih] in head |- *;
    cbn [mkApps map annotation_skeleton retained_application_argument]; [reflexivity|].
  apply ih.
Qed.

(** Compare application spines after erasing their annotations. *)
Local Lemma direct_skeleton_spine head spine spine' :
  map annotation_skeleton (map aa_arg spine) = map annotation_skeleton (map aa_arg spine') ->
  annotation_skeleton (mkApps head spine) = annotation_skeleton (mkApps head spine').
Proof.
  intro args. rw !direct_skeleton_mkApps.
  apply (f_equal (mkApps (annotation_skeleton head))).
  set (cache := fun a => mk_app_annot (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0
     (tSort Sort.type0) (tSort Sort.type0) a).
  change (map (fun arg => cache (annotation_skeleton (aa_arg arg))) spine =
    map (fun arg => cache (annotation_skeleton (aa_arg arg))) spine').
  transitivity (map cache (map annotation_skeleton (map aa_arg spine))).
  - now rw !map_map.
  - now rw args !map_map.
Qed.

(** The type and sort threaded through the lambda builder are annotations. *)
Local Lemma direct_skeleton_close_lambdas ctx A B sa sb t u :
  annotation_skeleton t = annotation_skeleton u ->
  annotation_skeleton (it_mkLambda_or_LetIn ctx A sa t) =
  annotation_skeleton (it_mkLambda_or_LetIn ctx B sb u).
Proof.
  intro same. induction ctx as [|d ctx ih] in A, B, sa, sb, t, u, same |- *;
    [exact same|].
  rw !PCUICUnivSubst.it_mkLambda_or_LetIn_cons. apply ih.
  destruct d as [na [value|] ty sort]; cbn [mkLambda_or_LetIn decl_body annotation_skeleton]; now rw same.
Qed.

(** After instantiation the original call takes the target fixpoint's shared
    arguments before its varying arguments. Its enclosing binders come from
    the constructor's function-valued argument. *)
Local Lemma instantiated_direct_recursive_ih_skeleton σ locals Γ position args out target_defs focus
    target_ty s expected_args :
  let depth := #|locals| in
  let body := lift0 depth (tFix target_defs focus) in
  let actual_args := map (inst (⇑^depth σ)) args in
  let call := EliminatorComputation.build_full_telescope_application target_ty s body
    expected_args in
  apply_rel Γ position args = Some out ->
  inst (⇑^depth σ) (tRel position) = body ->
  map annotation_skeleton actual_args = map annotation_skeleton expected_args ->
  #|actual_args| = context_assumptions (decompose_prod_assum [] target_ty).1 ->
  annotation_skeleton (inst σ (close_lambdas locals out).(annotated_value)) =
  annotation_skeleton (it_mkLambda_or_LetIn (inst_context σ locals) call.2 s call.1).
Proof.
  intros depth body actual_args call made head agrees arity.
  assert (expected_arity : #|expected_args| = context_assumptions (decompose_prod_assum [] target_ty).1).
  { pose proof (f_equal (@length term) agrees) as sizes.
    unfold actual_args in arity.
    rw !length_map in sizes. rw length_map in arity.
    exact (eq_trans (eq_sym sizes) arity). }
  unfold apply_rel in made.
  destruct (nth_error Γ position) as [d|]; [|discriminate].
  destruct (decompose_prod_decls _ _) as [[ctx result] r].
  destruct (apply_telescope_spine _ _ _ _ _ _ _ made) as [sub [walk [value _]]].
  pose proof (app_spine_tel_arguments _ r result [] args sub walk) as args_spine.
  cbn [close_lambdas annotated_value]. rw inst_it_mkLambda_or_LetIn.
  apply direct_skeleton_close_lambdas.
  rw value inst_mkApps head.
  unfold call, EliminatorComputation.build_full_telescope_application.
  destruct (decompose_prod_assum [] target_ty) as [target_ctx result_ty].
  cbn [fst] in expected_arity |- *.
  apply direct_skeleton_spine.
  rw map_aa_arg_inst args_spine.
  unfold app_spine.
  rw map_app_spine_tel_args; [now rw context_assumptions_rev|exact agrees].
Qed.

(** The instantiated recursive field call agrees with its specified hypothesis after erasure. *)
Lemma generated_constructor_recursive_field_retained {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) mib ind u s ty body
  (layout : body_generation_layout mib ind u s ty body)
  component k ctor params motives methods real_args sub i source actual proof
  :
  let uniform := layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := layout_nonuniform _ _ _ _ _ _ layout in
  let ctors := layout_ctors _ _ _ _ _ _ layout in
  let types := layout_types _ _ _ _ _ _ layout in
  let defs := layout_defs _ _ _ _ _ _ layout in
  let fixed := fix_subst defs in
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let outer := body_outer ind.(inductive_mind) u mib s uniform nonuniform ctors in
  let outer_args := firstn n params ++ motives ++ methods in
  let outer_values := mk_ctx_subst outer outer_args in
  let rest := skipn n params ++ cstr_node_indices ind mib ctor u (params++real_args) ++
    [tConstruct ind k u (params++real_args)] in
  let ctx := body_component_context ind.(inductive_mind) u mib s uniform nonuniform ctors
    ind.(inductive_ind) component in
  let raw := subst_instance u ctor.(cstr_args) in
  let fields := PCUICEnvironment.lift_context (S #|P.get_indices u component|) 0
    (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + #|ctors|) #|nonuniform| raw) in
  let shared := lift_context #|mib.(ind_bodies)| 0 outer in
  let shared_args := context_arguments shared (#|fields| + #|ctx|) in
  let full_types := map (fun ty => close_prods outer ty.2 ty.1) types in
  let sourceΓ := fields ++ ctx ++ shared ++ generated_fix_context s full_types in
  let τ := subst_consn (List.rev rest ++ outer_values ++ fixed) ids in
  let σ := subst_consn (firstn #|raw| sub) τ in
  wf Σ -> on_inductive (lift_typing typing) (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets (count_uniform_parameters ind.(inductive_mind) mib) (List.rev mib.(ind_params))
    = true ->
  indices_without_lets mib = true ->
    declared_constructor Σ (ind,k) mib component ctor ->
  context_subst outer outer_args outer_values -> #|List.rev rest| = #|ctx| ->
  #|params| = mib.(ind_npars) -> #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EC.constructor_method_count mib ->
  make_context_subst (List.rev raw) real_args (mk_ctx_subst (subst_instance u mib.(ind_params)) params) =
    Some sub ->
  nth_error raw i = Some source -> nth_error fields i = Some actual -> source.(decl_body) = None ->
  P.make_rec_call_proof ind.(inductive_mind) mib (context_assumptions uniform) sourceΓ shared_args
    (#|fields| + #|ctx| + #|shared|) i
    (lift0 (S i) actual.(decl_type)) actual.(decl_sort) = Some (Some proof) ->
  ∑ ih, EC.recursive_field_hypothesis defs mib ind.(inductive_mind) u s motives methods
    (skipn (S i) sub) source.(decl_type) (nth i sub (tRel 0)) = Some ih ×
    annotation_skeleton (inst σ proof) = annotation_skeleton ih.
Proof.
  intros uniform nonuniform ctors types defs fixed n outer outer_args outer_values rest ctx raw fields
    shared shared_args full_types sourceΓ τ σ
    wfΣ formed source_parameter_lets source_index_lets declared outer_subst rest_size params_count
      motives_count methods_count substituted source_at actual_at source_body
    recursive.
  have defs_count := layout_definition_count _ _ _ _ _ _ layout.
  fold defs in defs_count.
  have fixed_count : #|fixed| = #|mib.(ind_bodies)| by now rw /fixed fix_subst_length.
  pose proof (layout_returns _ _ _ _ _ _ layout) as returns.
  pose proof (layout_definitions _ _ _ _ _ _ layout) as definitions.
  fold uniform nonuniform ctors types defs in returns,definitions.
  assert (field_count : #|fields| = #|raw|).
  { unfold fields. now rw !(lift_context_length _ _ _). }
  assert (field_values_count : #|firstn #|raw| sub| = #|fields|).
  { destruct (field_substitution_preserves_parameters _ _ _ _ substituted) as [count tail].
    rw length_firstn List.length_rev in count |- *. rw field_count. lia. }
  assert (actual_body : actual.(decl_body) = None).
  { unfold fields in actual_at. rw !nth_error_lift_context source_at in actual_at.
    cbn [option_map] in actual_at. injection actual_at as <-. cbn [map_decl decl_body]. now rw source_body. }
  assert (signature : recursive_signature source.(decl_type) = recursive_signature (lift0 (S i)
    actual.(decl_type))).
  { unfold fields in actual_at. rw !nth_error_lift_context source_at in actual_at.
    cbn [option_map] in actual_at. injection actual_at as <-.
    cbn [map_decl decl_type]. unfold lift0. now rw !recursive_signature_lift. }
  destruct (make_rec_call_proof_recognized _ _ _ _ _ _ _ _ _ _ recursive)
    as [locals [recursive_ind [instance [arguments [r [recursive_component [decomposed [own
      component_at]]]]]]]].
  destruct (recognized_recursive_call_proof_data ind.(inductive_mind) mib (context_assumptions uniform)
    sourceΓ shared_args (#|fields| + #|ctx| + #|shared|) i (lift0 (S i) actual.(decl_type))
    actual.(decl_sort) locals recursive_ind instance arguments r proof decomposed recursive)
    as [recursive_component' [value [call [own' [component_at' [source_applied [call_applied
      proof_shape]]]]]]].
  assert (component_same : recursive_component' = recursive_component) by congruence. subst
    recursive_component'.
  destruct (Computation.FixCase.generated_definition_at _ _ _ _ _ _ _ _ _ _ _ definitions component_at)
    as [d selected].
  assert (variable : σ i = nth i sub (tRel 0)).
  { unfold σ. rw subst_consn_lt; [rw field_values_count field_count; exact (nth_error_Some_length
    source_at)|].
    unfold subst_fn. pose proof (field_prefix_lookup sub #|raw| i (nth_error_Some_length source_at)) as same.
    destruct (nth_error sub i) as [value_i|] eqn:found.
    - rw same. symmetry. exact (nth_error_nth _ _ _ found).
    - apply nth_error_None in found. destruct (field_substitution_preserves_parameters _ _ _ _
      substituted) as [count _].
      rw List.length_rev in count. pose proof (nth_error_Some_length source_at). lia. }
  assert (type_projection : inst σ (lift0 (S i) actual.(decl_type)) = subst0 (skipn (S i) sub)
    source.(decl_type)).
  { exact (generated_constructor_field_type_projection_with_recursive_values Σ mib ind u s ty body layout
    component k ctor params motives methods real_args fixed sub i source actual
      wfΣ formed source_parameter_lets source_index_lets declared fixed_count params_count motives_count
        methods_count substituted source_at actual_at). }
  pose proof (recursive_field_hypothesis_instantiated_direct defs mib ind.(inductive_mind) u s motives methods
    (skipn (S i) sub) source.(decl_type) (nth i sub (tRel 0)) σ sourceΓ i actual locals recursive_ind
      instance arguments r value
    ltac:(unfold sourceΓ; apply nth_error_app_left; exact actual_at)
    decomposed signature type_projection variable own source_applied) as specified.
  assert (uniform_count : context_assumptions uniform = n).
  { exact (proj1 (get_params_sep_counts _ _ _ _ _ (local_parameter_count formed)
      (count_uniform_parameters_bound _ _) (layout_split _ _ _ _ _ _ layout))). }
  set near := locals ++ fields ++ ctx ++ shared.
  set rec_args := map (lift0 #|locals|) shared_args ++ skipn n arguments ++ [value.(annotated_value)].
  have call_generated : apply_rel (near ++ generated_fix_context s full_types)
    (#|near| + (#|mib.(ind_bodies)| - S recursive_ind.(inductive_ind))) rec_args = Some call.
  { unfold near, rec_args. rw -!app_assoc.
    replace (#|locals ++ fields ++ ctx ++ shared| + (#|mib.(ind_bodies)| - S recursive_ind.(inductive_ind)))
      with (#|fields| + #|ctx| + #|shared| + (#|mib.(ind_bodies)| - S recursive_ind.(inductive_ind)) +
        #|locals|)
      by (rw !length_app; lia).
    rw -uniform_count. exact call_applied. }
  have shared_values : map (inst σ) shared_args = outer_args.
  { unfold σ, τ, shared_args. rw -field_values_count -rest_size.
    exact (branch_shared_arguments_projection outer #|mib.(ind_bodies)| outer_args outer_values
      (firstn #|raw| sub) (List.rev rest) fixed outer_subst). }
  assert (uniform_prefix : map annotation_skeleton (firstn n (map (inst (⇑^#|locals| σ)) arguments)) =
    map annotation_skeleton (map (lift0 #|locals|) (firstn n params))).
  { exact (generated_recursive_uniform_prefix_with_recursive_values Σ mib ind u s ty body layout
    component k ctor params motives methods real_args fixed
      (firstn #|raw| sub) i actual locals recursive_ind instance arguments r
      formed source_parameter_lets source_index_lets declared fixed_count params_count motives_count
        methods_count field_values_count actual_at actual_body decomposed
      ltac:(apply/andP; split; [exact own|apply Nat.ltb_lt; exact (nth_error_Some_length component_at)])). }
  set (public_args := EC.eliminator_arguments mib ind.(inductive_mind)
    (firstn mib.(ind_npars) (map (inst (⇑^#|locals| σ)) arguments))
    (map (lift0 #|locals|) motives) (map (lift0 #|locals|) methods)
    (skipn mib.(ind_npars) (map (inst (⇑^#|locals| σ)) arguments))
    (inst (⇑^#|locals| σ) value.(annotated_value))).
  assert (public_arguments : map annotation_skeleton public_args =
    map annotation_skeleton (map (lift0 #|locals|) outer_args ++
      map (inst (⇑^#|locals| σ)) (skipn n arguments ++ [value.(annotated_value)]))).
  { unfold public_args. rw (eliminator_recursive_arguments ind.(inductive_mind) mib params motives methods
      (map (inst (⇑^#|locals| σ)) arguments) _ #|locals| uniform_prefix).
    rw !map_app -map_skipn. cbn [map]. reflexivity. }
  have argument_values : map (inst (⇑^#|locals| σ)) rec_args =
    map (lift0 #|locals|) outer_args ++ map (inst (⇑^#|locals| σ)) (skipn n arguments ++
      [value.(annotated_value)]).
  { unfold rec_args. rw map_app !map_map.
    have aligns : forall arg, inst (⇑^#|locals| σ) (lift0 #|locals| arg) =
      lift0 #|locals| (inst σ arg) := fun arg => inst_upn_lift _ _ _.
    rewrite (map_ext (fun x => inst (⇑^#|locals| σ) (lift0 #|locals| x))
      (fun x => lift0 #|locals| (inst σ x)) shared_args aligns).
    now rw -map_map shared_values. }
  cbn zeta in specified. fold public_args in specified. rw selected in specified.
  cbn [option_map option_get] in specified. eexists. split; [exact specified|]. rw proof_shape.
  eapply instantiated_direct_recursive_ih_skeleton; [exact call_generated| | |].
  - have pos_image := direct_eliminator_recursive_slot defs (firstn #|raw| sub) (List.rev rest)
      outer_values #|locals| recursive_ind.(inductive_ind) ltac:(rw defs_count; exact
        (nth_error_Some_length component_at)).
    fold fixed τ σ in pos_image. rw field_values_count rest_size defs_count in pos_image.
    have width : #|outer_values| = #|shared| by rw /shared lift_context_length; symmetry; exact
      (context_subst_length outer_subst).
    rw width in pos_image. unfold near. rw !length_app.
    replace (#|locals| + (#|fields| + (#|ctx| + #|shared|)) + (#|mib.(ind_bodies)| - S
      recursive_ind.(inductive_ind)))
      with (#|locals| + #|fields| + #|ctx| + #|shared| + (#|mib.(ind_bodies)| - S
        recursive_ind.(inductive_ind))) by lia.
    exact pos_image.
  - rw argument_values. symmetry. exact public_arguments.
  - pose proof (generated_recursive_call_arity ind.(inductive_mind) u mib s uniform nonuniform ctors
    types defs
      near recursive_ind.(inductive_ind) d rec_args call recursive_component
      returns definitions selected call_generated component_at) as arity.
    destruct (generated_recursive_component_type ind.(inductive_mind) u mib s uniform nonuniform ctors
      types defs
      recursive_ind.(inductive_ind) d returns definitions selected)
      as [actual_component [result [actual_component_at [type_shape [sort_shape result_app]]]]].
    rw component_at in actual_component_at. injection actual_component_at as <-.
    rw type_shape lift_it_mkProd_or_LetIn.
    assert (lifted_app : forall k, isApp (lift #|locals| k result) = true).
    { destruct result; cbn in result_app |- *; discriminate || reflexivity. }
    rw (decompose_closed_application _ _ _ _ (lifted_app _)).
    cbn [fst]. now rw app_nil_r context_assumptions_lift_context length_map.
Qed.

End RecursiveHypotheses.
End MethodConversion.
Export MethodConversion.

(** Expose the selected method application reached by constructor reduction. *)
Lemma direct_constructor_method_endpoint {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) mib ind u s ty body
    (layout : GenerationLayout.body_generation_layout mib ind u s ty body)
    component k ctor params motives methods real_args fullsub out ci p branches br fixed :
  let uniform := GenerationLayout.layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := GenerationLayout.layout_nonuniform _ _ _ _ _ _ layout in
  let ctors := GenerationLayout.layout_ctors _ _ _ _ _ _ layout in
  let types := GenerationLayout.layout_types _ _ _ _ _ _ layout in
  let outer := GenerationLayout.body_outer ind.(inductive_mind) u mib s uniform nonuniform ctors in
  let ctx := GenerationLayout.body_component_context ind.(inductive_mind) u mib s uniform nonuniform
    ctors ind.(inductive_ind) component in
  let shared := lift_context #|mib.(ind_bodies)| 0 outer in
  let Γ := ctx ++ shared ++ generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let outer_values := mk_ctx_subst outer (firstn n params ++ motives ++ methods) in
  let indices := cstr_node_indices ind mib ctor u (params ++ real_args) in
  let node := tConstruct ind k u (params ++ real_args) in
  let rest := skipn n params ++ indices ++ [node] in
  let combined := subst_consn (List.rev rest ++ outer_values ++ fixed) ids in
  let raw := subst_instance u ctor.(cstr_args) in
  let σ := subst_consn (firstn #|raw| fullsub) combined in
  let nindices := #|P.get_indices u component| in
  let fields := PCUICEnvironment.lift_context (S nindices) 0
    (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + #|ctors|) #|nonuniform| raw) in
  on_inductive (lift_typing typing) (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets (count_uniform_parameters ind.(inductive_mind) mib) (List.rev mib.(ind_params))
    = true ->
  indices_without_lets mib = true ->
    declared_constructor Σ (ind,k) mib component ctor ->
  #|params| = mib.(ind_npars) -> #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EliminatorComputation.constructor_method_count mib ->
  #|fixed| = #|mib.(ind_bodies)| ->
  make_context_subst (List.rev raw) real_args
    (mk_ctx_subst (subst_instance u mib.(ind_params)) params) = Some fullsub ->
  P.make_case ind.(inductive_mind) u mib s ind.(inductive_ind) component uniform nonuniform #|ctors|
    shared Γ = Some out ->
  out.(annotated_value) = tCase ci p (tRel 0) branches -> nth_error branches k = Some br ->
  (inst_predicate combined p).(pparams) = params -> p.(puinst) = u ->
  ∑ values method args,
    P.compute_args_fix ind.(inductive_mind) mib #|context_arguments uniform 0| (fields ++ Γ)
      (context_arguments shared (#|fields| + #|ctx|)) (#|fields| + #|ctx| + #|shared|) (List.rev (mapi
        (fun j d => (j,d)) fields)) = Some values ×
    nth_error methods (EliminatorComputation.constructor_method_index mib ind k) = Some method ×
    iota_red mib.(ind_npars) (inst_predicate combined p) (params ++ real_args) (inst_branch combined br) =
      mkApps method args ×
    map aa_arg args = skipn n params ++ map (inst σ) values.
Proof.
  intros uniform nonuniform ctors types outer ctx shared Γ n outer_values indices node rest combined raw
    σ nindices fields
    formed source_parameter_lets source_index_lets declared params_count motives_count methods_count
      fixed_count made generated shape branch_at predicate_params instance.
  pose proof declared as [[lookup selected] constructed].
  pose proof (GenerationLayout.layout_split _ _ _ _ _ _ layout) as split_params.
  destruct (get_params_sep_shape _ _ _ _ _ (local_parameter_count formed)
    (source_parameter_lets) split_params) as [nonuniform_assumptions nonuniform_length].
  fold nonuniform n in nonuniform_assumptions,nonuniform_length.
  assert (nonuniform_args_count : #|skipn n params| = #|nonuniform|).
  { rw length_skipn params_count nonuniform_length. reflexivity. }
  assert (indices_count : #|indices| = nindices).
  { unfold indices,cstr_node_indices,nindices,P.get_indices. rw !length_map.
    exact (@local_constructor_index_count cf gc (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib formed
      source_index_lets _ _ _ _ selected constructed). }
  assert (ctx_count : #|ctx| = #|nonuniform| + nindices + 1).
  { unfold ctx,GenerationLayout.body_component_context. rw lift_context_length
    make_return_context_length. fold nindices. lia. }
  destruct (field_substitution_preserves_parameters _ _ _ _ made) as [sub_count sub_tail].
  rw List.length_rev in sub_count,sub_tail.
  assert (fields_count : #|firstn #|raw| fullsub| = #|raw|).
  { rw length_firstn sub_count. lia. }
  assert (args_count : #|firstn #|raw| fullsub| = #|fields|).
  { unfold fields. now rw !(lift_context_length _ _ _) fields_count. }
  destruct (BodyTyping.MethodApplications.generated_case_branch_data ind.(inductive_mind) u mib s
    ind.(inductive_ind)
    component uniform nonuniform #|ctors| shared Γ out ci p branches k ctor br generated shape
      constructed branch_at)
    as [values [call [computed [applied [cache branch_body]]]]].
  replace (mkInd ind.(inductive_mind) ind.(inductive_ind)) with ind in cache by (destruct ind; reflexivity).
  change (P.get_args u ctor).1 with raw in computed,applied.
  change (P.compute_args_fix ind.(inductive_mind) mib #|context_arguments uniform 0| (fields ++ Γ)
    (context_arguments shared (#|fields| + (#|nonuniform| + nindices + 1)))
    (#|fields| + (#|nonuniform| + nindices + 1) + #|shared|)
    (List.rev (mapi (fun j d => (j,d)) fields)) = Some values) in computed.
  rw -ctx_count in computed.
  pose proof (GenerationLayout.layout_methods _ _ _ _ _ _ layout) as generated_methods.
  assert (ctor_count : #|ctors| = #|methods|).
  { pose proof (make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _
      generated_methods eq_refl) as assumptions.
    pose proof (Computation.Layout.make_ctor_context_assumption_count _ _ _ _ _ _ _ _ _ _ _
      generated_methods) as count.
    cbn [context_assumptions] in count.
    fold ctors in assumptions,count.
    rw (assumption_context_length _ assumptions) in count.
    rw Computation.Layout.constructor_method_count_enumeration in methods_count. lia. }
  set (focus := constructor_offset mib ind.(inductive_ind) + k).
  assert (focus_bound : focus < #|methods|).
  { rw methods_count Computation.Layout.constructor_method_count_enumeration.
    exact (nth_error_Some_length (constructors_nth mib ind.(inductive_ind) component k ctor selected
      constructed)). }
  fold focus in applied.
  set (position := #|fields| + (#|nonuniform| + nindices + 1) +
    (#|ctors| - S focus)) in applied.
  assert (method_at : inst σ (tRel position) = nth focus methods (tRel 0)).
  { pose proof (generated_outer_substitution_values Σ mib ind u s ty body layout
      params motives methods formed params_count motives_count methods_count) as outer_eq.
    cbn zeta in outer_eq. fold uniform nonuniform ctors n in outer_eq.
    change (outer_values = List.rev methods ++ List.rev motives ++ mk_ctx_subst uniform (firstn n
      params)) in outer_eq.
    unfold σ, combined, position. rw outer_eq; repeat rw -app_assoc.
    replace (#|fields| + (#|nonuniform| + nindices + 1) + (#|ctors| - S focus))
      with (#|firstn #|raw| fullsub| +  #|List.rev rest| + (#|methods| - S focus)).
    - exact (branch_method_variable_projection (firstn #|raw| fullsub) (List.rev rest) methods
        (List.rev motives ++ mk_ctx_subst uniform (firstn n params) ++ fixed) focus focus_bound).
    - unfold rest. rw args_count ctor_count List.length_rev !length_app indices_count nonuniform_args_count.
      cbn [length]; lia. }
  change (apply_rel (fields ++ Γ) position
    (context_arguments nonuniform (#|fields| + S nindices) ++ values) = Some call) in applied.
  unfold apply_rel in applied.
  destruct (nth_error (fields ++ Γ) position) as [d|]; [|discriminate].
  destruct (decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort)) as [[method_ctx
    method_result] r].
  destruct (apply_telescope_spine _ _ _ _ _ _ _ applied) as [sub [walk [call_body _]]].
  set (args := app_spine_tel (List.rev method_ctx) r method_result []
    (context_arguments nonuniform (#|fields| + S nindices) ++ values)).
  fold args in call_body.
  pose proof (app_spine_tel_arguments _ r method_result [] _ sub walk) as spine_args.
  fold args in spine_args.
  exists values, (nth focus methods (tRel 0)), (map (map_annot_shift inst up σ) args).
  split; [exact computed|].
  split; [now apply nth_error_nth'|].
  split.
  - assert (param_subst : context_subst (subst_instance u mib.(ind_params)) params
      (mk_ctx_subst (subst_instance u mib.(ind_params)) params)).
    { apply mk_ctx_subst_spec. rw context_assumptions_subst_instance (local_parameter_count formed).
      symmetry. exact params_count. }
    pose proof (constructor_iota_field_substitution ind mib ctor u p br combined params real_args
      (mk_ctx_subst (subst_instance u mib.(ind_params)) params) fullsub
      ltac:(rw (local_parameter_count formed); symmetry; exact params_count)
      params_count param_subst made predicate_params instance cache) as endpoint.
    fold raw σ in endpoint. rw endpoint branch_body call_body inst_mkApps method_at. reflexivity.
  - rw map_aa_arg_inst spine_args map_app.
    f_equal.
    replace (#|fields| + S nindices) with (#|firstn #|raw| fullsub| + S #|indices|) by
      now rw args_count indices_count.
    exact (branch_nonuniform_arguments_projection nonuniform (skipn n params) indices node fixed outer_values
      (firstn #|raw| fullsub) (assumption_context_of_boolean _ nonuniform_assumptions) nonuniform_args_count).
Qed.

(** Compare the arguments of the reduct with the specification. The
    non-uniform parameter prefix is the same on both sides. The selected
    branch comparison accounts for the constructor arguments and IHs. *)
Lemma constructor_method_arguments_retained {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body)
    component k ctor params motives methods real_args sub generated args :
  let uniform := layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := layout_nonuniform _ _ _ _ _ _ layout in
  let ctors := layout_ctors _ _ _ _ _ _ layout in
  let types := layout_types _ _ _ _ _ _ layout in
  let defs := layout_defs _ _ _ _ _ _ layout in
  let fixed := fix_subst defs in
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let outer := body_outer ind.(inductive_mind) u mib s uniform nonuniform ctors in
  let outer_args := firstn n params ++ motives ++ methods in
  let outer_values := mk_ctx_subst outer outer_args in
  let rest := skipn n params ++ cstr_node_indices ind mib ctor u (params ++ real_args) ++
    [tConstruct ind k u (params ++ real_args)] in
  let ctx := body_component_context ind.(inductive_mind) u mib s uniform nonuniform ctors
    ind.(inductive_ind) component in
  let raw := subst_instance u ctor.(cstr_args) in
  let fields := PCUICEnvironment.lift_context (S #|P.get_indices u component|) 0
    (PCUICEnvironment.lift_context (#|mib.(ind_bodies)| + #|ctors|) #|nonuniform| raw) in
  let shared := lift_context #|mib.(ind_bodies)| 0 outer in
  let shared_args := context_arguments shared (#|fields| + #|ctx|) in
  let full_types := map (fun ty => close_prods outer ty.2 ty.1) types in
  let sourceΓ := fields ++ ctx ++ shared ++ generated_fix_context s full_types in
  let values := mk_ctx_subst (subst_instance u mib.(ind_params)) params in
  let τ := subst_consn (List.rev rest ++ outer_values ++ fixed) ids in
  let σ := subst_consn (firstn #|raw| sub) τ in
  let retained := fun t => PCUICNamelessDef.nl (annotation_skeleton t) in
  wf Σ -> on_inductive (lift_typing typing) (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets n (List.rev mib.(ind_params)) = true ->
  indices_without_lets mib = true ->
  declared_constructor Σ (ind,k) mib component ctor ->
  context_subst outer outer_args outer_values -> #|List.rev rest| = #|ctx| ->
  #|params| = mib.(ind_npars) -> #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EC.constructor_method_count mib ->
  make_context_subst (List.rev raw) real_args values = Some sub ->
  P.compute_args_fix ind.(inductive_mind) mib (context_assumptions uniform) sourceΓ shared_args
    (#|fields| + #|ctx| + #|shared|)
    (List.rev (mapi (fun j d => (j,d)) fields)) = Some generated ->
  map aa_arg args = skipn n params ++ map (inst σ) generated ->
  map (fun arg => retained arg.(aa_arg)) args =
  map retained (EC.constructor_method_arguments defs mib ind ctor u s params motives methods real_args).
Proof.
  intros uniform nonuniform ctors types defs fixed n outer outer_args outer_values rest ctx raw fields
    shared shared_args full_types sourceΓ values τ σ retained
    wfΣ formed source_parameter_lets source_index_lets declared outer_subst rest_size params_count
      motives_count methods_count
    substituted computed argument_values.
  have fields_retained := constructor_branch_fields_retained defs mib ind.(inductive_mind) u s
    motives methods sub τ raw #|nonuniform| (#|mib.(ind_bodies)| + #|ctors|)
    #|P.get_indices u component| (context_assumptions uniform) sourceΓ shared_args (#|fields| + #|ctx| +
      #|shared|)
    real_args values generated substituted computed.
  forward fields_retained.
  { intros i source actual proof source_at actual_at recursive source_body.
    destruct (generated_constructor_recursive_field_retained Σ mib ind u s ty body layout
      component k ctor params motives methods real_args sub i source actual proof
      wfΣ formed source_parameter_lets source_index_lets declared outer_subst rest_size params_count
        motives_count methods_count
      substituted source_at actual_at source_body recursive) as [ih [generated_ih same]].
    exists ih. split; [exact generated_ih|]. exact (f_equal PCUICNamelessDef.nl same). }
  cbn zeta in fields_retained. fold σ retained in fields_retained.
  unfold EC.constructor_method_arguments. fold n raw values.
  rw -(map_map aa_arg retained args) argument_values !map_app.
  have map_agree lhs rhs :
    All2 (fun actual specified => retained actual = retained specified) lhs rhs ->
    map retained lhs = map retained rhs.
  { intros agree. induction agree; cbn; congruence. }
  now rw (map_agree _ _ fields_retained).
Qed.

End MethodArguments.

Import GenerationLayout BodyTyping MethodArguments FixCase PCUICSyntacticPositivityUniformParameters.
Import PCUICNormalCertificate.TypingCertificates ComputationalSoundness.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

(** The structural argument is looked up in the supplied, fully annotated
    spine. Its argument typing is recovered directly from the typed call. *)
Local Lemma constructor_fix_start {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ mib ind constructor ctor u s defs params motives methods fields
    inner result body T :
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let node := tConstruct ind constructor u (params ++ fields) in
  let prefix := firstn n params ++ motives ++ methods ++ skipn n params ++
    cstr_node_indices ind mib ctor u (params ++ fields) in
  let spine := app_spine inner s result (prefix ++ [node]) in
  let focus := ind.(inductive_ind) in
  wf Σ ->
  #|prefix| + 1 = context_assumptions inner ->
  forall declaration,
    nth_error inner 0 = Some declaration ->
    declaration.(decl_body) = None ->
    unfold_fix defs focus = Some (#|prefix|, body) ->
    isSortRel declaration.(decl_sort) Relevant ->
    typing Σ Γ (mkApps (tFix defs focus) spine) T ->
    whred1 Σ Γ (mkApps (tFix defs focus) spine) (mkApps body spine) ×
  convSpec0 typing Σ Γ (mkApps (tFix defs focus) spine) (mkApps body spine) T.
Proof.
  intros n node prefix spine focus wfΣ count declaration first assumption unfolded relevance typed.
  destruct inner as [|d rest]; [discriminate first|].
  injection first as <-.
  destruct (make_context_subst_context_assumptions (List.rev rest) prefix [])
    as [sub made].
  { rw context_assumptions_rev.
    cbn [context_assumptions] in count. rw assumption in count. lia. }
  have underlying : ∑ arg, nth_error spine #|prefix| = Some arg ×
      arg.(aa_arg) = node × arg.(aa_sdom) = d.(decl_sort).
  { unfold spine, app_spine. cbn [List.rev].
    pose proof (app_spine_tel_selected_annotation (List.rev rest) d [] s result [] prefix sub node []
      made assumption) as selected.
    exists (mk_app_annot d.(decl_name) d.(decl_sort) s
      (subst sub 0 d.(decl_type)) (subst sub 1 result) node).
    cbn [app List.rev it_sort_of_prod it_mkProd_or_LetIn] in selected |- *.
    rw ?app_nil_r in selected. repeat split; try reflexivity. exact selected. }
  destruct underlying as [arg [selected [arg_value arg_sort]]].
  assert (ctor_at : is_constructor #|prefix| (map aa_arg spine) = true).
  { unfold is_constructor. rw nth_error_map selected. change (isConstruct_app arg.(aa_arg) = true). rw
    arg_value. reflexivity. }
  destruct (annotated_mkApps_argument typed selected) as [typed_arg typed_sort].
  have relevant : isSortRel arg.(aa_sdom) Relevant by now rw arg_sort.
  split.
  - eapply dn_fix; try eassumption.
    exists arg.(aa_sdom). split; [exact typed_sort|]. now constructor.
  - exact (fix_step_comparison_sound wfΣ typed unfolded ctor_at selected relevant).
Qed.
(** Lift weak-head reduction into an application spine. *)
Local Lemma direct_eliminator_step_apps {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ from to args :
  whred1 Σ Γ from to ->
  whred1 Σ Γ (mkApps from args) (mkApps to args).
Proof.
  intros reduced. induction args as [|[na sd sc A B arg] args ih]
    in from, to, reduced |- *.
  - exact reduced.
  - cbn [mkApps]. apply ih. now apply dn_step_app.
Qed.

(** Consume an annotated prefix, preserving the remaining applications. *)
Local Lemma direct_eliminator_telescope_continue {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ telescope body ty s values args suffix substitution target :
  make_context_subst telescope (map aa_arg args) values = Some substitution ->
  whred Σ Γ (mkApps (subst0 substitution body) suffix) target ->
  whred Σ Γ
    (mkApps (subst0 values (it_mkLambda_or_LetIn (List.rev telescope) ty s body))
      (args ++ suffix)) target.
Proof.
  induction telescope as [|[na [let_value|] A sd] telescope ih]
    in values, args, substitution |- *.
  - destruct args; cbn [make_context_subst map] in *; [|discriminate].
    intros [= <-] last. exact last.
  - cbn [make_context_subst map]. intros made last.
    rw it_mkLambda_or_LetIn_app.
    cbn [it_mkLambda_or_LetIn subst0 subst].
    eapply dn_red_step.
    + apply direct_eliminator_step_apps. apply dn_zeta.
    + rw /subst1 -subst_app_simpl. cbn [app]. eapply ih; eassumption.
  - destruct args as [|arg args]; cbn [make_context_subst map]; [discriminate|].
    intros made last. rw it_mkLambda_or_LetIn_app.
    cbn [it_mkLambda_or_LetIn subst0 subst app mkApps].
    eapply dn_red_step.
    + apply direct_eliminator_step_apps. apply dn_beta.
    + rw /subst1 -subst_app_simpl. cbn [app]. eapply ih; eassumption.
Qed.

End AbstractPositivity.


(** Unfolding substitutes the mutual fixpoints underneath the shared binders.
    The lift on this telescope cancels. The remaining substitution acts on
    the selected component directly, including its type annotations. *)
Local Lemma direct_eliminator_unfold_closed defs focus d outer inner :
  nth_error defs focus = Some d ->
  d.(dbody) = (close_lambdas (lift_context #|defs| 0 outer) inner).(annotated_value) ->
  unfold_fix defs focus = Some (d.(rarg),
    it_mkLambda_or_LetIn outer
      (subst (fix_subst defs) #|outer| inner.(annotated_type))
      inner.(annotated_sort)
      (subst (fix_subst defs) #|outer| inner.(annotated_value))).
Proof.
  intros selected shape. unfold unfold_fix. rw selected.
  cbn [option_map]. rw shape. cbn [close_lambdas annotated_value].
  rw subst_annotated_lambda (lift_context_length _ _ _) Nat.add_0_r.
  now rw subst_context_lift_cancel // fix_subst_length.
Qed.

(** Fix unfolding restores the public inner telescope and its annotated
    result type. Only the case body still refers to the recursive block. *)
Local Lemma direct_eliminator_unfold_component defs focus d outer inner out result s :
  let n := #|defs| in
  let width := #|outer| in
  let ctx := lift_context n width inner in
  nth_error defs focus = Some d ->
  d.(dbody) = (close_lambdas (lift_context n 0 outer)
    (close_lambdas ctx out)).(annotated_value) ->
  out.(annotated_type) = lift n (#|inner| + width) result ->
  out.(annotated_sort) = s ->
  assumption_context inner ->
  unfold_fix defs focus = Some (d.(rarg),
    it_mkLambda_or_LetIn outer (it_mkProd_or_LetIn inner s result) (it_sort_of_prod inner s)
      (it_mkLambda_or_LetIn inner result s
        (subst (fix_subst defs) (#|inner| + width) out.(annotated_value)))).
Proof.
  intros n width ctx selected shape annotation sorted assumptions.
  rw (direct_eliminator_unfold_closed defs focus d outer (close_lambdas ctx out) selected shape).
  cbn [close_lambdas annotated_type annotated_value annotated_sort].
  rw sorted annotation (close_lambdas_assumption_annotations _ _ _
    (observer_assumption_context_lift _ _ _ assumptions)).
  cbn [fst snd]. fold width. unfold ctx.
  have count : n = #|fix_subst defs| by unfold n; now rw fix_subst_length.
  rw -lift_it_mkProd_or_LetIn (simpl_subst_k _ _ _ _ count)
    it_sort_of_prod_lift subst_annotated_lambda lift_context_length
    (subst_context_lift_cancel _ _ _ _ count) (simpl_subst_k _ _ _ _ count).
  reflexivity.
Qed.

(** Conversion follows the supplied telescope, using the typing of its
    annotations. The suffix stays attached with its original annotations. *)
Local Lemma direct_eliminator_prefix_conversion {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ tail na sd A body ty s args suffix T :
  let ctx := vass na sd A :: tail in
  let head := it_mkLambda_or_LetIn ctx ty s body in
  wf Σ ->
  #|args| = context_assumptions ctx ->
  typing Σ Γ (mkApps (mkApps head (app_spine ctx s ty args)) suffix) T ->
  convSpec0 typing Σ Γ
    (mkApps (mkApps head (app_spine ctx s ty args)) suffix)
    (mkApps (subst0 (mk_ctx_subst ctx args) body) suffix) T.
Proof.
  intros ctx head wfΣ size typed.
  destruct (annotated_mkApps_head typed) as [U prefix_typed].
  destruct (annotated_mkApps_head prefix_typed) as [V head_typed].
  destruct (Beta.closed_assumption_body_parts Σ Γ tail na sd A body ty s V head_typed)
    as [body_typed sort_typed].
  pose proof (ctx_inst_of_app_spine size prefix_typed) as arguments_typed.
  exact (Beta.closed_telescope_beta_suffix Σ Γ ctx args body ty s suffix T
    wfΣ arguments_typed body_typed sort_typed typed).
Qed.


(** Reduce the fully applied eliminator to its generated case expression. *)
Local Lemma direct_eliminator_applied_to_case {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ mib ind k ctor u s
    defs params motives methods fields outer inner result open_body open_case T :
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let node := tConstruct ind k u (params ++ fields) in
  let shared := firstn n params ++ motives ++ methods in
  let rest_prefix := skipn n params ++ cstr_node_indices ind mib ctor u (params ++ fields) in
  let rest := rest_prefix ++ [node] in
  let values := mk_ctx_subst outer shared in
  let inner' := subst_context values 0 inner in
  let result' := subst values #|inner| result in
  let rarg := (context_assumptions outer + #|rest_prefix|)%nat in
  let fixbody := it_mkLambda_or_LetIn outer (it_mkProd_or_LetIn inner s result)
    (it_sort_of_prod inner s) open_body in
  let args := app_spine (inner ++ outer) s result (shared ++ rest) in
  let lhs := mkApps (tFix defs ind.(inductive_ind)) args in
  let next := mkApps fixbody args in
  let case := subst0 (mk_ctx_subst inner' rest) open_case in
  wf Σ ->
  #|shared| = context_assumptions outer ->
  #|rest| = context_assumptions inner ->
  (∑ na sd A tail, outer = vass na sd A :: tail) ->
  (∑ na sd A tail, (inner = vass na sd A :: tail) × isSortRel sd Relevant) ->
  unfold_fix defs ind.(inductive_ind) = Some (rarg, fixbody) ->
  subst0 values open_body = it_mkLambda_or_LetIn inner' result' s open_case ->
  typing Σ Γ lhs T ->
  whred1 Σ Γ lhs next × typing Σ Γ case T ×
  (forall target, whred1 Σ Γ case target -> whred Σ Γ next target).
Proof.
  intros n node shared rest_prefix rest values inner' result' rarg fixbody args lhs next case
    wfΣ shared_count rest_count [na [sd [A [outer_tail outer_shape]]]]
    [x [sx [Ax [inner_tail [inner_shape relevant]]]]] unfolded head_after_shared typed.
  have shape : inner ++ outer = vass x sx Ax :: (inner_tail ++ outer).
  { now rw inner_shape. }
  have args_joint : shared ++ rest =
    (firstn n params ++ motives ++ methods ++ skipn n params ++
      cstr_node_indices ind mib ctor u (params ++ fields)) ++ [node].
  { unfold shared, rest, rest_prefix. now rw !app_assoc. }
  have joint_rarg : #|firstn n params ++ motives ++ methods ++ skipn n params ++
      cstr_node_indices ind mib ctor u (params ++ fields)| = rarg.
  { unfold shared, rest_prefix, rarg in *. rw !length_app in shared_count |- *. lia. }
  have total : (rarg + 1)%nat = context_assumptions (inner ++ outer).
  { unfold rarg. rw context_assumptions_app -rest_count /rest length_app. cbn [length]. lia. }
  have first : whred1 Σ Γ lhs next × convSpec0 typing Σ Γ lhs next T.
  { pose proof typed as source. unfold lhs, args in source. rw args_joint in source.
    unfold lhs, next, args. rw args_joint.
    eapply (constructor_fix_start Σ Γ mib ind k ctor u s defs params motives methods fields
      (inner ++ outer) result fixbody T wfΣ ltac:(now rw joint_rarg) (vass x sx Ax)).
    - now rw shape.
    - reflexivity.
    - now rw joint_rarg.
    - exact relevant.
    - exact source. }
  destruct first as [step compare].
  have next_typed : typing Σ Γ next T := (@conv_typing syntactic_positivity_criterion
    syntactic_positivity_stable cf gc gcc Σ wfΣ Γ _ _ T compare).2.
  have shared_substitution : make_context_subst (List.rev outer) shared [] = Some values.
  { destruct (make_context_subst_context_assumptions (List.rev outer) shared [])
      as [vals made]; [now rw context_assumptions_rev|].
    unfold values, mk_ctx_subst. now rw made. }
  set pre := app_spine outer (it_sort_of_prod inner s) (it_mkProd_or_LetIn inner s result) shared.
  set post := app_spine inner' s result' rest.
  have args_split : args = pre ++ post.
  { unfold args. rw /app_spine List.rev_app_distr.
    rw (app_spine_tel_split _ _ _ _ _ _ _ _ shared_substitution) List.rev_involutive.
    unfold pre, post, inner', result'. now rw app_spine_subst_acc. }
  have outer_call : typing Σ Γ (mkApps (mkApps fixbody pre) post) T.
  { rw -mkApps_app -args_split. exact next_typed. }
  have outer_comparison : convSpec0 typing Σ Γ (mkApps (mkApps fixbody pre) post)
      (mkApps (subst0 values open_body) post) T.
  { unfold fixbody, pre, values in *. rw outer_shape in outer_call, shared_count |- *.
    exact (direct_eliminator_prefix_conversion Σ Γ outer_tail na sd A open_body
      (it_mkProd_or_LetIn inner s result) (it_sort_of_prod inner s)
      shared post T wfΣ shared_count outer_call). }
  have inner_call : typing Σ Γ (mkApps (subst0 values open_body) post) T := (@conv_typing
    syntactic_positivity_criterion syntactic_positivity_stable cf gc gcc Σ wfΣ Γ _ _ T outer_comparison).2.
  rw head_after_shared in inner_call.
  have inner'_shape : inner' = vass x sx (subst values #|inner_tail| Ax) ::
    subst_context values 0 inner_tail.
  { unfold inner'. rw inner_shape subst_context_snoc. cbn [subst_decl map_decl].
    now rw Nat.add_0_r. }
  have inner'_size : #|rest| = context_assumptions inner'.
  { now rw /inner' context_assumptions_subst_context. }
  have inner_comparison : convSpec0 typing Σ Γ
      (mkApps (it_mkLambda_or_LetIn inner' result' s open_case) post) case T.
  { unfold case, post in *. rw inner'_shape in inner_call, inner'_size |- *.
    exact (direct_eliminator_prefix_conversion Σ Γ _ _ _ _ open_case result' s
      rest [] T wfΣ inner'_size inner_call). }
  split; [exact step|].
  split; [exact (@conv_typing syntactic_positivity_criterion syntactic_positivity_stable cf gc gcc Σ wfΣ
    Γ _ _ T inner_comparison).2|].
  intros target iota.
  have inner_substitution : make_context_subst (List.rev inner') rest [] =
    Some (mk_ctx_subst inner' rest).
  { destruct (make_context_subst_context_assumptions (List.rev inner') rest [])
      as [vals made]; [now rw context_assumptions_rev|]. now rw /mk_ctx_subst made. }
  unfold next, fixbody. rw args_split.
  pose proof (direct_eliminator_telescope_continue Σ Γ (List.rev outer) open_body
    (it_mkProd_or_LetIn inner s result) (it_sort_of_prod inner s) [] pre post values target)
    as outer_red.
  rw List.rev_involutive subst_empty in outer_red.
  apply outer_red.
  - unfold pre. now rw /app_spine map_app_spine_tel_args // context_assumptions_rev.
  - rw head_after_shared.
    pose proof (direct_eliminator_telescope_continue Σ Γ (List.rev inner') open_case
      result' s [] post [] (mk_ctx_subst inner' rest) target) as inner_red.
    rw List.rev_involutive subst_empty app_nil_r in inner_red.
    apply inner_red.
    + unfold post. now rw /app_spine map_app_spine_tel_args // context_assumptions_rev.
    + eapply dn_red_step; [exact iota|apply dn_red_refl].
Qed.


(** Recover the exact open case and the list of instantiated mutual calls
    from a fully applied direct eliminator. *)
Local Lemma direct_eliminator_constructor_stage {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ mib ind u s ty target
    (layout : GenerationLayout.body_generation_layout mib ind u s ty (tFix target ind.(inductive_ind)))
    component k ctor params motives methods fields T :
  let uniform := GenerationLayout.layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := GenerationLayout.layout_nonuniform _ _ _ _ _ _ layout in
  let ctors := GenerationLayout.layout_ctors _ _ _ _ _ _ layout in
  let types := GenerationLayout.layout_types _ _ _ _ _ _ layout in
  let outer := GenerationLayout.body_outer ind.(inductive_mind) u mib s uniform nonuniform ctors in
  let ctx := GenerationLayout.body_component_context ind.(inductive_mind) u mib s uniform nonuniform
    ctors ind.(inductive_ind) component in
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let shared := firstn n params ++ motives ++ methods in
  let values := mk_ctx_subst outer shared in
  let rest := skipn n params ++ cstr_node_indices ind mib ctor u (params ++ fields) ++
    [tConstruct ind k u (params ++ fields)] in
  let lhs := (EliminatorComputation.apply_eliminator_to_constructor mib ind k ctor u s ty
    (tFix target ind.(inductive_ind)) params motives methods fields).1 in
  wf Σ ->
  on_inductive (lift_typing typing) (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
  indices_without_lets mib = true ->
  negb (eqb component.(ind_sort) Sort.sSProp) = true ->
  declared_constructor Σ (ind,k) mib component ctor ->
  #|params| = mib.(ind_npars) -> #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EliminatorComputation.constructor_method_count mib ->
  typing Σ Γ lhs T ->
  ∑ (out : annotated_term) (next : term),
    let case := subst0 (List.rev rest ++ values ++ fix_subst target) out.(annotated_value) in
    assumption_context outer × context_subst outer shared values ×
    (P.make_case ind.(inductive_mind) u mib s ind.(inductive_ind) component uniform nonuniform #|ctors|
      (lift_context #|mib.(ind_bodies)| 0 outer)
      (ctx ++ lift_context #|mib.(ind_bodies)| 0 outer ++
        generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types)) = Some out) ×
    whred1 Σ Γ lhs next × typing Σ Γ case T ×
    (forall target, whred1 Σ Γ case target -> whred Σ Γ next target).
Proof.
  intros uniform nonuniform ctors types outer ctx n shared values rest lhs
    wfΣ formed parameter_lets index_lets not_sprop declared params_count motives_count methods_count typed.
  pose proof declared as [[lookup selected] constructed].
  have component_agrees : component = GenerationLayout.layout_component _ _ _ _ _ _ layout.
  { pose proof (GenerationLayout.layout_selected _ _ _ _ _ _ layout) as same.
    rw selected in same. now injection same. }
  have target_eq : target = GenerationLayout.layout_defs _ _ _ _ _ _ layout.
  { pose proof (GenerationLayout.layout_body _ _ _ _ _ _ layout) as same. now injection same. }
  have split_params := GenerationLayout.layout_split _ _ _ _ _ _ layout.
  have methods_generated := GenerationLayout.layout_methods _ _ _ _ _ _ layout.
  have definitions := GenerationLayout.layout_definitions _ _ _ _ _ _ layout.
  have returns := GenerationLayout.layout_returns _ _ _ _ _ _ layout.
  have returned := GenerationLayout.layout_return _ _ _ _ _ _ layout.
  have ret_at := GenerationLayout.layout_result_at _ _ _ _ _ _ layout.
  have type_shape := GenerationLayout.layout_type _ _ _ _ _ _ layout.
  have defs_count := GenerationLayout.layout_definition_count _ _ _ _ _ _ layout.
  have types_count := GenerationLayout.layout_type_count _ _ _ _ _ _ layout.
  set (ret := GenerationLayout.layout_result _ _ _ _ _ _ layout) in ret_at, returned, type_shape.
  rw -component_agrees in returned.
  rw -target_eq in definitions, defs_count.
  fold uniform nonuniform ctors types outer n in split_params, methods_generated, definitions,
    returns, returned, ret_at, type_shape, defs_count, types_count.
  set inner := P.make_return_context ind.(inductive_mind) u ind.(inductive_ind) component uniform nonuniform
    (#|mib.(ind_bodies)| + #|ctors|).
  destruct (BodyTyping.Instantiation.make_return_type_lift_decompose _ _ _ _ _ _ _ _ _ _ _ 0 returned)
    as [res [made_res [ret_shape _]]].
  set result := res.(annotated_value).
  have result_app : isApp result = true := make_pred_isApp _ _ _ _ _ _ made_res.
  have ret_body : ret.1 = it_mkProd_or_LetIn inner s result by rw ret_shape.
  have ret_sort : ret.2 = it_sort_of_prod inner s by rw ret_shape.
  destruct (BodyTyping.Definitions.body_definition_entry _ _ _ _ _ _ _ _ _ _ _ _
    definitions selected ret_at) as [out [generated selected_def]].
  have annotation := FixCase.generated_case_result_annotation ind.(inductive_mind) u mib s uniform nonuniform
    ctors _ ind.(inductive_ind) component res out result made_res generated eq_refl.
  destruct (BodyTyping.CaseViews.make_case_result _ _ _ _ _ _ _ _ _ _ _ _ generated)
    as [case_res [case_made [case_type case_sort]]].
  set full_type := close_prods outer ret.2 ret.1.
  set d := {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
      dtype := full_type.1; dsort := full_type.2;
      dbody := (close_lambdas (lift_context #|mib.(ind_bodies)| 0 outer)
        (close_lambdas ctx out)).(annotated_value);
      rarg := context_assumptions outer + ((mib.(ind_npars) - n) +
        #|context_arguments component.(ind_indices) 0|) |}.
  fold ctx outer in selected_def. fold d in selected_def.
  have outer_assumptions : assumption_context outer.
  { apply assumption_context_of_boolean.
    have param_assumptions : is_assumption_context (subst_instance u mib.(ind_params)) = true.
    { now rw assumption_context_instance -assumption_context_rev
        -FixpointWellformed.parameters_without_lets_assumptions. }
    rw (get_params_sep_partition _ _ _ _ _ split_params) assumption_context_app in param_assumptions.
    move/andP: param_assumptions => [_ uniform_assumptions].
    unfold outer, GenerationLayout.body_outer.
    rw !assumption_context_app (make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _ methods_generated eq_refl)
      make_pred_context_assumptions uniform_assumptions. reflexivity. }
  have shared_count : #|shared| = context_assumptions outer.
  { unfold outer. rw (Layout.generated_outer_argument_count Σ _ _ _ _ _ _ _ formed split_params
    methods_generated).
    unfold shared, n. exact (Beta.constructor_outer_arguments_length _ _ _ _ _ params_count motives_count
      methods_count). }
  have outer_substitution : context_subst outer shared values.
  { apply mk_ctx_subst_spec. symmetry. exact shared_count. }
  have values_count : #|values| = #|outer| := eq_sym (context_subst_length outer_substitution).
  have parameter_suffix : parameters_without_lets n (List.rev mib.(ind_params)) = true.
  { exact (FixpointWellformed.parameters_without_lets_weaken _ n parameter_lets). }
  destruct (get_params_sep_shape _ _ _ _ _ (local_parameter_count formed) parameter_suffix split_params)
    as [nonuniform_assumptions nonuniform_length].
  have index_assumptions := indices_without_lets_component _ _ index_lets selected.
  have [inner_assumptions inner_length] := make_return_context_shape
    ind.(inductive_mind) u ind.(inductive_ind) component uniform nonuniform
    (#|mib.(ind_bodies)| + #|ctors|) nonuniform_assumptions index_assumptions.
  fold inner in inner_assumptions,inner_length.
  have position := FixCase.constructor_fix_argument_position Σ mib ind component k ctor u params fields
    formed index_lets declared params_count.
  fold n in position.
  have rest_count : #|rest| = context_assumptions inner.
  { unfold rest. rw app_assoc length_app -position.
    rw (assumption_context_length _ inner_assumptions) inner_length nonuniform_length
      context_arguments_length (assumption_context_length _ index_assumptions).
    cbn [length]. lia. }
  set branch := subst (fix_subst target) (#|inner| + #|outer|) out.(annotated_value).
  set open_body := it_mkLambda_or_LetIn inner result s branch.
  set inner' := subst_context values 0 inner.
  set open_case := subst values #|inner| branch.
  have after_shared : subst0 values open_body =
    it_mkLambda_or_LetIn inner' (subst values #|inner| result) s open_case.
  { unfold open_body, inner', open_case. now rw subst_annotated_lambda Nat.add_0_r. }
  have outer_head : ∑ na sd A tail, outer = vass na sd A :: tail.
  { exact (Layout.generated_outer_assumption_head _ _ _ _ _ _ _ _ _
      selected methods_generated). }
  have inner_head : ∑ na sd A tail, (inner = vass na sd A :: tail) × isSortRel sd Relevant.
  { unfold inner, P.make_return_context. cbn.
    eexists _, _, _, _. split; [reflexivity|].
    apply relevance_subst.
    pose proof (nth_error_alli selected (onInductives formed)) as component_formed.
    pose proof (ind_relevance_compat component_formed) as relevant.
    rw (FixCase.formed_component_relevant_at (Σ.1,mib.(ind_universes)) _ _ _ _ formed selected not_sprop)
      in relevant.
    exact relevant. }
  have unfolded_shape : unfold_fix target ind.(inductive_ind) = Some
      ((context_assumptions outer + #|skipn n params ++
          cstr_node_indices ind mib ctor u (params ++ fields)|)%nat,
       it_mkLambda_or_LetIn outer (it_mkProd_or_LetIn inner s result) (it_sort_of_prod inner s) open_body).
  { have unfolded := direct_eliminator_unfold_component target ind.(inductive_ind) d outer inner out result s.
    fold branch open_body in unfolded. rw defs_count in unfolded.
    cbn beta zeta in unfolded. fold ctx in unfolded. specialize (unfolded selected_def eq_refl annotation
      case_sort
      (assumption_context_of_boolean _ inner_assumptions)).
    cbn [rarg d] in unfolded. now rw position in unfolded. }
  have lhs_shape : lhs = mkApps (tFix target ind.(inductive_ind))
        (app_spine (inner ++ outer) s result (shared ++ rest)).
  { unfold lhs, EliminatorComputation.apply_eliminator_to_constructor,
      EliminatorComputation.build_full_telescope_application,
      EliminatorComputation.eliminator_arguments_for_constructor,
      EliminatorComputation.eliminator_arguments.
    rw type_shape. cbn [close_prods fst]. rw ret_body ret_sort -it_mkProd_or_LetIn_app.
    rw (decompose_closed_application _ [] _ _ result_app) app_nil_r. cbn [fst].
    unfold shared, rest, n. now rw !app_assoc. }
  have case_shape : subst0 (mk_ctx_subst inner' rest) open_case =
    subst0 (List.rev rest ++ values ++ fix_subst target) out.(annotated_value).
  { have public_assumptions : assumption_context inner'.
    { apply assumption_context_subst_ctx. now apply assumption_context_of_boolean. }
    have rest_length : #|inner'| = #|rest|.
    { unfold inner'. rw subst_context_length rest_count (assumption_context_length _ inner_assumptions).
      reflexivity. }
    unfold open_case, branch.
    replace (#|inner| + #|outer|) with (#|values| + #|inner|) by lia.
    exact (FixCase.constructor_case_endpoint_substitution inner' rest values (fix_subst target) #|inner|
      out.(annotated_value) public_assumptions rest_length ltac:(now rw /inner' subst_context_length)). }
  rw lhs_shape in typed |- *.
  have rest_assoc : (skipn n params ++ cstr_node_indices ind mib ctor u (params ++ fields)) ++
    [tConstruct ind k u (params ++ fields)] = rest.
  { unfold rest. now rw -app_assoc. }
  have typed_assoc := typed.
  rw -rest_assoc in typed_assoc.
  pose proof (direct_eliminator_applied_to_case Σ Γ mib ind k ctor u s target params motives methods fields
    outer inner result open_body open_case T wfΣ shared_count ltac:(now rw rest_assoc) outer_head inner_head
    unfolded_shape after_shared typed_assoc) as reduction.
  cbn zeta in reduction. fold n shared values inner' in reduction.
  rw rest_assoc case_shape in reduction.
  eexists out,_.
  split; [exact outer_assumptions|]. split; [exact outer_substitution|].
  split; [exact generated|]. exact reduction.
Qed.

(** The instantiated case takes a single iota step. Its parameter cache is
    the concatenation of the original uniform and nonuniform arguments. *)
Local Lemma direct_eliminator_case_iota {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body)
    component k ctor params motives methods fields out T :
  let uniform := layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := layout_nonuniform _ _ _ _ _ _ layout in
  let ctors := layout_ctors _ _ _ _ _ _ layout in
  let types := layout_types _ _ _ _ _ _ layout in
  let defs := layout_defs _ _ _ _ _ _ layout in
  let n := count_uniform_parameters ind.(inductive_mind) mib in
  let outer := body_outer ind.(inductive_mind) u mib s uniform nonuniform ctors in
  let shared := lift_context #|mib.(ind_bodies)| 0 outer in
  let ctx := body_component_context ind.(inductive_mind) u mib s uniform nonuniform ctors
    ind.(inductive_ind) component in
  let outer_values := mk_ctx_subst outer (firstn n params ++ motives ++ methods) in
  let indices := cstr_node_indices ind mib ctor u (params ++ fields) in
  let node := tConstruct ind k u (params ++ fields) in
  let rest := skipn n params ++ indices ++ [node] in
  let all_values := List.rev rest ++ outer_values ++ fix_subst defs in
  let σ := subst_consn all_values ids in
  wf Σ -> on_inductive (lift_typing typing) (Σ.1,mib.(ind_universes)) ind.(inductive_mind) mib ->
  parameters_without_lets n (List.rev mib.(ind_params)) = true ->
  indices_without_lets mib = true -> component.(ind_relevance) = Relevant ->
  declared_constructor Σ (ind,k) mib component ctor ->
  #|params| = mib.(ind_npars) -> #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EC.constructor_method_count mib -> #|fields| = context_assumptions ctor.(cstr_args) ->
  P.make_case ind.(inductive_mind) u mib s ind.(inductive_ind) component uniform nonuniform #|ctors| shared
    (ctx ++ shared ++ generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types)) = Some
      out ->
  typing Σ Γ (subst0 all_values out.(annotated_value)) T ->
  ∑ p branches br,
    (out.(annotated_value) = tCase
      {|ci_ind := ind; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s|} p (tRel 0)
        branches) ×
    (nth_error branches k = Some br) ×
    ((inst_predicate σ p).(pparams) = params) × (p.(puinst) = u) ×
    whred1 Σ Γ (subst0 all_values out.(annotated_value))
      (iota_red mib.(ind_npars) (inst_predicate σ p) (params ++ fields) (inst_branch σ br)).
Proof.
  intros uniform nonuniform ctors types defs n outer shared ctx outer_values indices node rest all_values σ
    wfΣ formed parameter_lets index_lets relevant declared params_count motives_count methods_count
      fields_count
    generated case_typed.
  pose proof declared as [[lookup selected] constructed].
  destruct ind as [kn i]. cbn [inductive_mind inductive_ind] in *.
  destruct (BodyTyping.CaseViews.generated_case_view _ _ _ _ _ _ _ _ _ _ _ _ generated)
    as [p [branches shape]].
  have branch_count := BodyTyping.CaseViews.generated_case_branches_length _ _ _ _ _ _ _ _ _ _ _ _ _ _
    generated shape.
  have bound : k < #|branches| by rw branch_count; exact (nth_error_Some_length constructed).
  destruct (nth_error branches k) as [br|] eqn:branch; [|apply nth_error_None in branch; lia].
  destruct (BodyTyping.CaseViews.generated_case_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ generated shape)
    as [pred_return [result [ci_eq [predicate_made [return_eq [params_eq [indices_eq
      [instance_eq [sort_eq [cache_eq [result_made [type_eq out_sort]]]]]]]]]]]].
  destruct (get_params_sep_shape _ _ _ _ _ (local_parameter_count formed) parameter_lets
    (layout_split _ _ _ _ _ _ layout)) as [nonuniform_assumptions nonuniform_length].
  have nonuniform_count : #|skipn n params| = #|nonuniform| by now rw length_skipn params_count
    nonuniform_length.
  have index_count : #|indices| = #|P.get_indices u component|.
  { unfold indices,cstr_node_indices,P.get_indices. rw !length_map.
    exact (@local_constructor_index_count cf gc (Σ.1,mib.(ind_universes)) kn mib formed index_lets _ _ _
      _ selected constructed). }
  have parameters : (inst_predicate σ p).(pparams) = params.
  { change (map (inst σ) p.(pparams) = params). rw params_eq map_app.
    have unif := generated_uniform_arguments_projection_with_recursive_values Σ mib _ u s ty body layout
      component k ctor params motives methods fields (fix_subst defs) formed parameter_lets index_lets
      declared ltac:(rw fix_subst_length; exact (layout_definition_count _ _ _ _ _ _ layout))
      params_count motives_count methods_count.
    change (map (inst σ) (context_arguments uniform
      (#|mib.(ind_bodies)| + #|ctors| + (S #|P.get_indices u component| + #|nonuniform|))) =
      firstn n params) in unif.
    replace (#|nonuniform| + #|P.get_indices u component| + 1)
      with (S #|P.get_indices u component| + #|nonuniform|) by lia.
    rw unif -index_count.
    have nu := branch_nonuniform_arguments_projection nonuniform (skipn n params) indices node
      (fix_subst defs) outer_values [] (assumption_context_of_boolean _ nonuniform_assumptions)
        nonuniform_count.
    rw subst_consn_nil in nu. cbn [length Nat.add] in nu. rw nu. apply firstn_skipn. }
  destruct (BodyTyping.MethodApplications.generated_case_branch_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    generated shape constructed branch) as [arguments [result' [computed [applied [branch_ctx
      branch_body]]]]].
  have source : subst0 all_values out.(annotated_value) =
    tCase {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |}
      (inst_predicate σ p) node (map (inst_branch σ) branches).
  { rw shape subst0_inst. cbn [inst]. unfold σ, all_values, rest.
    now rw (app_assoc (skipn n params) indices [node]) List.rev_app_distr. }
  exists p, branches, br. split; [exact shape|]. split; [exact branch|].
  split; [exact parameters|]. split; [exact instance_eq|].
  rw source in case_typed |- *. eapply constructor_case_iota; try eassumption.
  - reflexivity.
  - change (#|fields| = context_assumptions br.(bcontext)).
    rw branch_ctx /cstr_branch_context context_assumptions_expand_lets_ctx. exact fields_count.
  - now rw nth_error_map branch.
Qed.

(** Constructor applications unfold immediately to the generated fixpoint body.
    Its lambda and case steps reach the selected method application. *)
Theorem eliminator_constructor_computation
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) mib ind u s ty target :
  wf Σ ->
  (forall component, nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component ->
    negb (eqb component.(ind_sort) Sort.sSProp) = true) ->
  P.gen_elim_type mib ind u s = Some ty ->
  P.gen_elim_term mib ind u s = Some (tFix target ind.(inductive_ind)) ->
  eliminator_computation_rule Σ mib ind u s ty target.
Proof.
  intros wfΣ not_sprop type_generated body_generated.
  pose proof (gen_elim_body_layout _ _ _ _ _ _ type_generated body_generated) as layout.
  unfold eliminator_computation_rule.
  intros Γ component k ctor params motives methods fields declared
    params_count motives_count methods_count fields_count.
  destruct (EliminatorComputation.apply_eliminator_to_constructor mib ind k ctor u s ty
    (tFix target ind.(inductive_ind)) params motives methods fields) as [lhs T] eqn:application.
  intro typed.
  pose proof declared as [[lookup selected] constructed].
  pose proof (on_declared_minductive wfΣ lookup) as formed.
  assert (accepted : check_syntactic_positivity_shape ind.(inductive_mind) mib = true).
  { destruct (on_inductive_positive formed) as [staged|[accepted]]; [|exact (proj1 (andb_prop _ _ accepted))].
    pose proof (f_equal (fun block => nth_error block.(ind_bodies) ind.(inductive_ind)) staged) as empty.
    cbn [arities_decl ind_bodies] in empty. rw nth_error_map selected in empty.
    injection empty as empty.
    assert (ctors_empty : component.(ind_ctors) = []) by (rw -empty; reflexivity).
    rw ctors_empty in constructed. destruct k; discriminate. }
  destruct (syntactic_positivity_no_lets _ _ accepted) as [parameter_lets index_lets].
  pose proof (FixpointWellformed.parameters_without_lets_weaken
    _ (count_uniform_parameters ind.(inductive_mind) mib) parameter_lets) as nonuniform_lets.
  pose proof (FixCase.formed_component_relevant_at _ _ _ _ _ formed selected
    (not_sprop component selected)) as relevant.
  have applied : typing Σ Γ
    (EliminatorComputation.apply_eliminator_to_constructor mib ind k ctor u s ty
      (tFix target ind.(inductive_ind)) params motives methods fields).1 T.
  { now rw application. }
  destruct (direct_eliminator_constructor_stage Σ Γ mib ind u s ty target layout component k ctor
    params motives methods fields T wfΣ formed parameter_lets index_lets (not_sprop component selected)
    declared params_count motives_count methods_count applied)
    as [out [next [outer_assumptions [outer_subst [case_generated [first [case_typed continue]]]]]]].
  set (uniform := layout_uniform _ _ _ _ _ _ layout) in *.
  set (nonuniform := layout_nonuniform _ _ _ _ _ _ layout) in *.
  set (ctors := layout_ctors _ _ _ _ _ _ layout) in *.
  set (types := layout_types _ _ _ _ _ _ layout) in *.
  set (defs := layout_defs _ _ _ _ _ _ layout) in *.
  set (outer := body_outer ind.(inductive_mind) u mib s uniform nonuniform ctors) in *.
  set (n := count_uniform_parameters ind.(inductive_mind) mib) in *.
  set (shared := firstn n params ++ motives ++ methods) in *.
  set (outer_values := mk_ctx_subst outer shared) in *.
  have target_eq : target = defs.
  { pose proof (layout_body _ _ _ _ _ _ layout) as same. now injection same. }
  rewrite (f_equal fix_subst target_eq) in case_typed, continue.
  set (fixed := fix_subst defs) in *.
  have types_count : #|types| = #|mib.(ind_bodies)| := layout_type_count _ _ _ _ _ _ layout.
  have defs_count : #|defs| = #|mib.(ind_bodies)| := layout_definition_count _ _ _ _ _ _ layout.
  have fixed_count : #|fixed| = #|mib.(ind_bodies)| by now rw /fixed fix_subst_length.
  have split_params := layout_split _ _ _ _ _ _ layout.
  destruct (direct_eliminator_case_iota Σ Γ mib ind u s ty _ layout
    component k ctor params motives methods fields out T wfΣ formed nonuniform_lets index_lets relevant
    declared params_count motives_count methods_count fields_count case_generated case_typed) as [p
      [branches [br
      [shape [branch_at [predicate_params [instance iota]]]]]]].
  destruct (constructor_field_substitution_exists mib ctor u params fields fields_count) as [sub substituted].
  destruct (direct_constructor_method_endpoint Σ mib ind u s ty (tFix target ind.(inductive_ind)) layout
    component k ctor params motives methods fields sub out _ p branches br fixed formed nonuniform_lets
      index_lets
    declared params_count motives_count methods_count fixed_count substituted case_generated shape branch_at
    predicate_params instance) as [generated [method [args [computed [method_at [endpoint arg_values]]]]]].
  cbn zeta in *.
  exists next, method, args.
  split; [exact method_at|].
  split; [now rw application in first|].
  split.
  - rw -endpoint. exact (continue _ iota).
  - set (ctx := body_component_context ind.(inductive_mind) u mib s uniform nonuniform ctors
    ind.(inductive_ind) component).
    set (indices := cstr_node_indices ind mib ctor u (params ++ fields)).
    set (rest := skipn n params ++ indices ++ [tConstruct ind k u (params ++ fields)]).
    have count_rest : #|List.rev rest| = #|ctx|.
    { have partition := get_params_sep_shape _ _ _ _ _ (local_parameter_count formed)
        nonuniform_lets split_params.
      destruct partition as [_ nonuniform_count].
      fold n nonuniform in nonuniform_count.
      have indices_count : #|indices| = #|P.get_indices u component|.
      { unfold indices,cstr_node_indices,P.get_indices. rw !length_map.
        exact (@local_constructor_index_count cf gc (Σ.1,mib.(ind_universes)) ind.(inductive_mind)
          mib formed index_lets _ _ _ _ selected constructed). }
      unfold rest, ctx, body_component_context.
      rw List.length_rev !length_app indices_count length_skipn params_count lift_context_length
        make_return_context_length nonuniform_count.
      cbn [length]. lia. }
    rw target_eq.
    eapply (constructor_method_arguments_retained Σ mib ind u s ty (tFix target ind.(inductive_ind)) layout
      component k ctor params motives methods fields sub generated args wfΣ formed nonuniform_lets
      index_lets declared outer_subst count_rest params_count motives_count methods_count substituted).
    + rw -(context_arguments_length uniform 0). exact computed.
    + exact arg_values.
Qed.

End Computation.


(** * 8. Assemble the eliminator specification *)
(** Collect the proved guarantees for any supporting guard and the PCUIC generator. *)
Theorem eliminator_intermediate_specification
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    {guard_eliminators : GuardAcceptsEliminators syntactic_positivity_criterion P.gen_elim_term} :
  EliminatorIntermediateSpecification syntactic_positivity_criterion P.gen_elim_type P.gen_elim_term.
Proof.
  constructor.
  - intros Σ mib ind u s wfΣ declared selected.
    exact (Generation.eliminator_type_generation_success_with_lets Σ mib ind u s wfΣ declared
      (on_declared_minductive wfΣ declared) selected).
  - intros Σ mib ind u s wfΣ declared selected.
    exact (Generation.eliminator_body_generation_success_with_lets Σ mib ind u s wfΣ declared
      (on_declared_minductive wfΣ declared) selected).
  - intros Σ mib ind u s defs wfΣ declared finite no_eta completed generated.
    pose proof (on_declared_minductive wfΣ declared) as formed.
    assert (found : ∑ component, nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component).
    { unfold P.gen_elim_term in generated.
      destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [eauto|discriminate]. }
    destruct found as [component selected].
    destruct (syntactic_positivity_no_lets _ _
      (syntactic_positivity_of_completed formed selected (nth_error_all selected completed)))
      as [parameters indices].
    exact (FixpointWellformed.gen_elim_term_wf_fixpoint Σ mib ind u s defs
      (declared_minductive_to_gen (wfΣ := wfΣ) declared) (onNpars formed)
      parameters indices finite no_eta completed generated).
  - intros Σ mib ind u s ty wfΣ declared completed instance sorted generated.
    pose proof (on_declared_minductive wfΣ declared) as formed.
    assert (found : ∑ component, nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component).
    { rewrite P.gen_elim_type_equation in generated. unfold P.make_shared_context in generated.
      destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [eauto|discriminate]. }
    destruct found as [component selected].
    destruct (syntactic_positivity_no_lets _ _
      (syntactic_positivity_of_completed formed selected (completed component selected)))
      as [parameters indices].
    exact (TypeChecking.eliminator_type_checks Σ
      mib ind u s ty wfΣ declared formed
      (FixpointWellformed.parameters_without_lets_weaken _ _ parameters)
      indices (on_inductive_recursive_instances formed) instance sorted generated).
  - intros Σ mib ind u s ty body wfΣ declared finite no_eta instance sorted permitted typed generated.
    pose proof (on_declared_minductive wfΣ declared) as formed.
    pose proof (BodyTyping.Definitions.elimination_permissions_completed mib s permitted) as completed.
    assert (found : ∑ component, nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component).
    { unfold P.gen_elim_term in generated.
      destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [eauto|discriminate]. }
    destruct found as [component selected].
    destruct (syntactic_positivity_no_lets _ _
      (syntactic_positivity_of_completed formed selected (nth_error_all selected completed)))
      as [parameters indices].
    exact (BodyTyping.eliminator_body_checks Σ
      mib ind u s ty body wfΣ declared formed
      parameters indices finite no_eta (on_inductive_recursive_instances formed) instance sorted
        permitted typed generated).
  - exact Computation.eliminator_constructor_computation.
Qed.

(** The combined specification follows from the intermediate guarantees. *)
Theorem eliminator_specification
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    {guard_eliminators : GuardAcceptsEliminators syntactic_positivity_criterion P.gen_elim_term} :
  EliminatorSpecification syntactic_positivity_criterion P.gen_elim_type P.gen_elim_term.
Proof.
  exact (eliminator_specification_of_intermediate gcc _ _ _
    syntactic_positivity_stable eliminator_intermediate_specification).
Qed.
