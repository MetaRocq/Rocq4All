(* Distributed under the terms of the MIT license. *)
(** Generated PCUIC eliminators pass ElimGuard. The shape proof rebuilds the
    block on erased declarations. The annotation proof considers the actual
    generated term, including its application and lambda caches. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAnnotationSkeleton
  PCUICAstUtils PCUICWeakeningEnv PCUICAnnotationSkeletonLemmas PCUICInstConv
  PCUICSigmaCalculus PCUICInduction PCUICNamelessDef PCUICReflect PCUICEquality
  PCUICOnFreeVars PCUICUnivSubst PCUICClosed PCUICClosedTyp PCUICCases
  PCUICLiftSubst PCUICUnivSubstitutionConv PCUICOnOne
  PCUICAnnotatedSpine PCUICContextSubst PCUICBranchInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver PCUICOnFreeVarsConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.Recursion.Specification Require Import EliminatorGuardAcceptsSpecification.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivity PCUICSyntacticPositivityCorrect PCUICSyntacticPositivityLemmas.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators Require Import
  PCUICEliminators PCUICUniformParameters PCUICEliminatorsCorrect.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require Import PCUICFixElimGuard
  PCUICFixElimGuardUniverses PCUICFixElimGuardCorrect.
Import PCUICEnvironment OptionMonadNotation.
Import GenerationLayout BodyTyping.

Module Regeneration.
(** The guarded argument lies inside the retained telescope after skipping
    the shared prefix. Counting assumptions skips let-ins. *)
Lemma structural_domain_after_products ctx ty sd n :
  structural_domain (context_assumptions ctx + n) (it_mkProd_or_LetIn ctx sd ty) =
  structural_domain n ty.
Proof.
  induction ctx as [|decl ctx ih] using rev_ind; [reflexivity|].
  rw it_mkProd_or_LetIn_app context_assumptions_app.
  destruct decl as [na [value|] A sA]; cbn [it_mkProd_or_LetIn fold_left
    mkProd_or_LetIn context_assumptions decl_body decl_type decl_sort decl_name
    structural_domain].
  - now rw Nat.add_0_r.
  - replace (context_assumptions ctx + 1 + n) with (S (context_assumptions ctx + n)) by lia.
    apply ih.
Qed.

Lemma structural_domain_skeleton rarg ty :
  structural_domain rarg (annotation_skeleton ty) =
    option_map annotation_skeleton (structural_domain rarg ty).
Proof.
  induction ty in rarg |- *; cbn; try reflexivity.
  - destruct rarg; cbn; auto.
  - apply IHty3.
Qed.

(** Recovery uses only the declaration order, domains, and terminal head of
    the product telescope. Replacing cached sorts does not change them. *)
Lemma decompose_prod_decls_skeleton ty sd sd' :
  (P.decompose_prod_decls (annotation_skeleton ty) sd').1 =
    let '(ctx, head, _) := P.decompose_prod_decls ty sd in
      (recursive_skeleton_context ctx, annotation_skeleton head).
Proof.
  induction ty in sd, sd' |- *; cbn [annotation_skeleton P.decompose_prod_decls]; try reflexivity.
  - specialize (IHty2 sB Sort.type0).
    destruct (P.decompose_prod_decls ty2 sB) as [[ctx head] r].
    destruct (P.decompose_prod_decls (annotation_skeleton ty2) Sort.type0) as [[ctx' head'] r'].
    cbn [fst] in IHty2. injection IHty2 as -> ->.
    unfold recursive_skeleton_context, map_context_su. now rw map_app.
  - specialize (IHty3 sd sd').
    destruct (P.decompose_prod_decls ty3 sd) as [[ctx head] r].
    destruct (P.decompose_prod_decls (annotation_skeleton ty3) sd') as [[ctx' head'] r'].
    cbn [fst] in IHty3. injection IHty3 as -> ->.
    unfold recursive_skeleton_context, map_context_su. now rw map_app.
Qed.

Lemma eliminator_sort_skeleton n def :
  eliminator_sort n (skeleton_def def) = eliminator_sort n def.
Proof.
  unfold eliminator_sort. cbn [skeleton_def map_def_su dtype dsort].
  pose proof (decompose_prod_decls_skeleton def.(dtype) def.(dsort) Sort.type0) as decomposed.
  destruct (P.decompose_prod_decls def.(dtype) def.(dsort)) as [[ctx head] r].
  destruct (P.decompose_prod_decls (annotation_skeleton def.(dtype)) Sort.type0)
    as [[ctx' head'] r']. cbn [fst] in decomposed.
  injection decomposed as -> _.
  unfold recursive_skeleton_context, map_context_su. rw -map_rev nth_error_map.
  destruct (nth_error (List.rev ctx) n) as [motive|]; [|reflexivity].
  cbn [option_map map_decl_su decl_type decl_sort].
  pose proof (decompose_prod_decls_skeleton motive.(decl_type) motive.(decl_sort)
    Sort.type0) as result.
  destruct (P.decompose_prod_decls motive.(decl_type) motive.(decl_sort))
    as [[motive_ctx codomain] motive_sort].
  destruct (P.decompose_prod_decls (annotation_skeleton motive.(decl_type)) Sort.type0)
    as [[comp_ctx comp_codomain] comp_sort].
  cbn [fst] in result. injection result as _ ->. destruct codomain; reflexivity.
Qed.

Lemma decompose_generated_products ctx s ty :
  P.decompose_prod_decls ty s = ([],ty,s) ->
  P.decompose_prod_decls (it_mkProd_or_LetIn ctx s ty) (it_sort_of_prod ctx s) =
    (ctx,ty,s).
Proof.
  induction ctx using rev_ind; [easy|].
  rw it_mkProd_or_LetIn_app it_sort_of_prod_app.
  destruct x as [na [value|] A sd]; cbn [it_mkProd_or_LetIn it_sort_of_prod
    fold_left mkProd_or_LetIn sort_of_prod_or_LetIn decl_body decl_name decl_sort decl_type fst snd
    P.decompose_prod_decls]; intros exposed; now rw IHctx.
Qed.

Lemma first_motive_in_layout kn u mib s uniform nonuniform ctors inner component :
  nth_error mib.(ind_bodies) 0 = Some component ->
  nth_error (List.rev (inner ++ body_outer kn u mib s uniform nonuniform ctors)) #|uniform| =
    Some (let ty := P.make_type_pred kn u 0 component s uniform nonuniform 0 in
      vass (mkBindAnn (nNamed "P") Relevant) ty.2 ty.1).
Proof.
  intros first.
  unfold body_outer. rw !List.rev_app_distr -!app_assoc.
  rw (nth_error_app2 (List.rev uniform) _ ltac:(now rw List.length_rev)) List.length_rev Nat.sub_diag.
  unfold P.make_pred_context. rw List.rev_involutive.
  destruct mib.(ind_bodies) eqn:bodies; [discriminate first|].
  injection first as <-. reflexivity.
Qed.

(** The type of the first closed definition exposes the source block and
    its motive's result sort, even on the checker’s annotation skeleton. *)
Lemma direct_eliminator_first_def_layout mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body) :
  let kn := ind.(inductive_mind) in
  let n := count_uniform_parameters kn mib in
  let uniform := layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := layout_nonuniform _ _ _ _ _ _ layout in
  let closed := layout_defs _ _ _ _ _ _ layout in
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  exists header,
    nth_error closed 0 = Some header /\
    (exists args, structural_domain header.(rarg) (annotation_skeleton header.(dtype)) =
      Some (tInd (mkInd kn 0) u args)) /\
    eliminator_sort #|uniform| (skeleton_def header) = Some s.
Proof.
  intros kn n uniform nonuniform closed npars.
  set (ctors := layout_ctors _ _ _ _ _ _ layout).
  set (types := layout_types _ _ _ _ _ _ layout).
  set (outer := body_outer kn u mib s uniform nonuniform ctors).
  have split_params := layout_split _ _ _ _ _ _ layout.
  have body_at := layout_selected _ _ _ _ _ _ layout.
  have methods := layout_methods _ _ _ _ _ _ layout.
  have returns := layout_returns _ _ _ _ _ _ layout.
  have definitions := layout_definitions _ _ _ _ _ _ layout.
  fold kn n uniform nonuniform ctors types outer closed in split_params, body_at, methods, returns, definitions |- *.
  have body_count := nth_error_Some_length body_at.
  destruct (nth_error mib.(ind_bodies) 0) as [component|] eqn:first.
  2: { apply nth_error_None in first. lia. }
  destruct (sequence_options_spec _ _ definitions) as [_ definitions_at].
  destruct (sequence_options_spec _ _ returns) as [_ types_at].
  specialize (definitions_at 0). specialize (types_at 0).
  rw nth_error_mapi first in definitions_at, types_at.
  cbn [option_map] in definitions_at, types_at.
  fold outer in definitions_at. rw nth_error_map in definitions_at.
  destruct (nth_error types 0) as [inner_type|] eqn:inner_at.
  2: { destruct (nth_error closed 0); discriminate definitions_at || discriminate types_at. }
  cbn [option_map] in definitions_at.
  set shared := lift_context #|mib.(ind_bodies)| 0 outer in definitions_at.
  set full_types := map (fun ty => P.close_prods outer ty.2 ty.1) types in definitions_at.
  destruct (P.make_case kn u mib s 0 component uniform nonuniform #|ctors| shared
    (body_component_context kn u mib s uniform nonuniform ctors 0 component ++
      shared ++ generated_fix_context s full_types)) as [out|] eqn:case_generated.
  2: { destruct (nth_error closed 0); discriminate definitions_at. }
  destruct (nth_error closed 0) as [header|] eqn:header_at; [|discriminate definitions_at].
  injection definitions_at as desc.
  rw nth_error_mapi first in types_at. cbn [option_map] in types_at.
  injection types_at as returned.
  set (tail := P.make_return_context kn u 0 component uniform nonuniform
    (#|mib.(ind_bodies)| + #|ctors|)).
  unfold P.make_return_type in returned. fold tail in returned. fold outer in returned.
  destruct (P.make_pred _ _ _ _ _) as [result|] eqn:motive_applied; [|discriminate returned].
  injection returned as <-.
  exists header. split; [reflexivity|]. subst header. cbn [dtype dsort rarg P.close_prods fst snd].
  split.
  - rw structural_domain_skeleton structural_domain_after_products.
    have [_ nonuniform_count] := get_params_sep_counts n mib u uniform nonuniform
      npars (count_uniform_parameters_bound kn mib) split_params.
    have [uniform_count _] := get_params_sep_counts n mib u uniform nonuniform
      npars (count_uniform_parameters_bound kn mib) split_params.
    rw context_arguments_length.
    unfold tail, P.make_return_context. cbn zeta.
    set (indices := P.get_indices u component).
    set (suffix := lift_context (#|mib.(ind_bodies)| + #|ctors|) #|nonuniform| indices ++
      lift_context (#|mib.(ind_bodies)| + #|ctors|) 0 nonuniform).
    rw it_mkProd_or_LetIn_cons.
    have suffix_count : context_assumptions suffix =
      (mib.(ind_npars) - n) + context_assumptions component.(ind_indices).
    { unfold suffix, indices, P.get_indices.
      rw context_assumptions_app !context_assumptions_lift_context context_assumptions_subst_instance. lia. }
    rw -suffix_count -(Nat.add_0_r (context_assumptions suffix)) structural_domain_after_products.
    cbn [mkProd_or_LetIn decl_body decl_type structural_domain P.make_ind annotation_skeleton].
    eexists. reflexivity.
  - rw eliminator_sort_skeleton. unfold eliminator_sort.
    rw -it_mkProd_or_LetIn_app -it_sort_of_prod_app.
    have exposed : P.decompose_prod_decls result.(P.generated_value) s =
      ([], result.(P.generated_value), s).
    { pose proof (make_pred_isApp _ _ _ _ _ _ motive_applied) as applied.
      destruct result as [result result_ty result_sort]. cbn in applied |- *.
      destruct result; try discriminate applied. reflexivity. }
    rw (decompose_generated_products _ _ _ exposed).
    rw (first_motive_in_layout _ _ _ _ _ _ _ _ _ first).
    cbn [option_map decl_sort decl_type].
    unfold P.make_type_pred, P.close_prods. cbn [fst snd].
    now rw MotiveTyping.decompose_closed_sort.
Qed.

Lemma recursive_skeleton_context_instance u (Γ : context) :
  recursive_skeleton_context (subst_instance u Γ) =
    subst_instance u (recursive_skeleton_context Γ).
Proof.
  unfold recursive_skeleton_context, map_context_su.
  change (map (map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton)
    (map (map_decl_su (subst_instance u) (subst_instance u)) Γ) =
    map (map_decl_su (subst_instance u) (subst_instance u))
      (map (map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton) Γ)).
  rw !map_map. apply map_ext. intros [na [value|] A s];
    unfold map_decl_su; cbn [decl_body decl_type decl_sort decl_name option_map].
  all: have zero : subst_instance u Sort.type0 = Sort.type0 := subst_instance_sort_type0 u.
  all: now rw !annotation_skeleton_subst_instance zero.
Qed.

Lemma recursive_skeleton_context_rev (Γ : context) :
  recursive_skeleton_context (List.rev Γ) = List.rev (recursive_skeleton_context Γ).
Proof. apply map_rev. Qed.

Lemma split_parameter_prefix_skeleton n (Γ : context) :
  P.split_parameter_prefix n (recursive_skeleton_context Γ) =
    let '(prefix, suffix) := P.split_parameter_prefix n Γ in
      (recursive_skeleton_context prefix, recursive_skeleton_context suffix).
Proof.
  induction Γ as [|[na [value|] A s] Γ ih] in n |- *;
    destruct n; cbn [P.split_parameter_prefix recursive_skeleton_context
      map_context_su map_decl_su map decl_body decl_type decl_sort decl_name];
    try reflexivity.
  - rw (ih (S n)). now destruct (P.split_parameter_prefix (S n) Γ).
  - rw (ih n). now destruct (P.split_parameter_prefix n Γ).
Qed.

(** The checker computes the same parameter split after erasure, with the
    annotations of the resulting declarations erased. *)
Lemma get_params_sep_skeleton n mib u :
  P.get_params_sep n (guard_block_skeleton mib) u =
    let '(uniform, nonuniform) := P.get_params_sep n mib u in
      (recursive_skeleton_context uniform, recursive_skeleton_context nonuniform).
Proof.
  unfold P.get_params_sep. cbn [guard_block_skeleton ind_params].
  rw -recursive_skeleton_context_instance -recursive_skeleton_context_rev split_parameter_prefix_skeleton.
  destruct (P.split_parameter_prefix n (List.rev (subst_instance u mib.(ind_params))));
    now rw !recursive_skeleton_context_rev.
Qed.

(** If rebuilding the skeleton produces the canonical block, then the
    checker recovers it from the original generated definitions. *)
Lemma direct_eliminator_recovered_layout (Σ : global_env) mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body) canonical :
  let kn := ind.(inductive_mind) in
  let closed := layout_defs _ _ _ _ _ _ layout in
  let n := count_uniform_parameters kn mib in
  lookup_env Σ kn = Some (InductiveDecl mib) ->
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  P.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  P.gen_elim_block mib kn u s = Some closed ->
  expected_eliminator_layout Σ (map skeleton_def closed) = Some canonical /\
  check_block_result_sorts Σ closed = forallb (check_result_sorts s) closed /\
  expected_model_eliminator Σ closed = Some closed.
Proof.
  intros kn closed n lookup npars complete rebuilt raw.
  destruct (direct_eliminator_first_def_layout _ _ _ _ _ _ layout npars)
    as [header [first [[arguments domain] sorted]]].
  fold closed in first.
  destruct closed as [|definition tail]; [discriminate first|].
  injection first as <-.
  cbn [map]. unfold expected_eliminator_layout, check_block_result_sorts,
    expected_model_eliminator.
  cbn [skeleton_def map_def_su rarg dtype]. rw domain.
  cbn [inductive_mind]. rw lookup.
  have body_at := layout_selected _ _ _ _ _ _ layout.
  have bound := nth_error_Some_length body_at.
  destruct mib.(ind_bodies) as [|component bodies] eqn:components; [cbn in bound; lia|].
  have completed : component.(ind_kelim) <> None.
  { now inversion complete. }
  have first_skeleton : nth_error (guard_block_skeleton mib).(ind_bodies) 0 =
    Some (guard_inductive_skeleton component).
  { cbn [guard_block_skeleton ind_bodies]. now rw nth_error_map components. }
  rw first_skeleton. cbn [guard_inductive_skeleton ind_kelim].
  destruct component.(ind_kelim) as [permission|]; [|contradiction].
  have count_uniform :
    count_uniform_parameters kn (guard_block_skeleton mib) = n.
  { unfold n. apply count_uniform_parameters_skeleton. }
  rw count_uniform -(get_params_sep_uniform_length u n (guard_block_skeleton mib))
    get_params_sep_skeleton.
  have split_params := layout_split _ _ _ _ _ _ layout.
  fold kn n in split_params. rw split_params.
  cbn beta iota zeta.
  unfold recursive_skeleton_context, map_context_su. rw length_map sorted.
  now repeat split.
Qed.

Lemma gen_elim_term_block mib ind u s defs :
  P.gen_elim_term mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
  P.gen_elim_block mib ind.(inductive_mind) u s = Some defs.
Proof.
  unfold P.gen_elim_term.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [|discriminate].
  destruct (P.gen_elim_block mib ind.(inductive_mind) u s); [|discriminate].
  now intros [= <-].
Qed.

Lemma skeleton_lift n k t :
  annotation_skeleton (lift n k t) = lift n k (annotation_skeleton t).
Proof. now rw !lift_rename annotation_skeleton_rename. Qed.

Lemma skeleton_lift_context n k Γ :
  recursive_skeleton_context (lift_context n k Γ) =
    lift_context n k (recursive_skeleton_context Γ).
Proof.
  induction Γ as [|decl Γ ih]; [reflexivity|].
  change (recursive_skeleton_context (lift_context n k (decl :: Γ)) =
    lift_context n k (map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton decl ::
      recursive_skeleton_context Γ)).
  rw !lift_context_snoc0.
  have size : #|recursive_skeleton_context Γ| = #|Γ| by apply length_map.
  rw size.
  change (map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton (lift_decl n (#|Γ| + k) decl) ::
    recursive_skeleton_context (lift_context n k Γ) =
    lift_decl n (#|Γ| + k) (map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton decl) ::
      lift_context n k (recursive_skeleton_context Γ)).
  rw ih. destruct decl as [na [value|] A s];
    unfold lift_decl, map_decl, map_decl_su; cbn [decl_type decl_body decl_sort decl_name option_map];
    now rw !skeleton_lift.
Qed.

Lemma skeleton_subst0 terms t :
  annotation_skeleton (subst0 terms t) =
    subst0 (map annotation_skeleton terms) (annotation_skeleton t).
Proof.
  rw !subst0_inst. apply annotation_skeleton_inst_gen. intro i.
  destruct (lt_dec i #|terms|) as [inside|outside].
  - have mapped_inside : i < #|map annotation_skeleton terms| by now rw length_map.
    rw (subst_consn_lt inside) (subst_consn_lt mapped_inside).
    unfold subst_fn. rw nth_error_map.
    destruct (nth_error terms i) eqn:found; [reflexivity|].
    apply nth_error_None in found. lia.
  - have mapped_outside : #|map annotation_skeleton terms| <= i by (rw length_map; lia).
    have outer_bound : #|terms| <= i by lia.
    rw (subst_consn_ge outer_bound) (subst_consn_ge mapped_outside) length_map.
    reflexivity.
Qed.

(** Closing products depends on declaration bodies and types. The recorded
    universe sorts are erased when the completed type is compared. *)
Lemma close_prods_same_skeleton Γ Δ s r t v :
  recursive_skeleton_context Γ = recursive_skeleton_context Δ ->
  annotation_skeleton t = annotation_skeleton v ->
  annotation_skeleton (P.close_prods Γ s t).1 =
    annotation_skeleton (P.close_prods Δ r v).1.
Proof.
  revert Δ s r t v.
  induction Γ as [|[na [value|] A sd] Γ ih]; intros [|[nb [value'|] B rd] Δ] s r t v same body;
    try discriminate same; try exact body.
  all: unfold recursive_skeleton_context, map_context_su in same;
    cbn [map map_decl_su decl_name decl_type decl_body decl_sort option_map] in same.
  all: have tail := f_equal (@tl context_decl) same.
  all: cbn [tl] in tail.
  all: injection same; intros; subst nb.
  all: cbn [P.close_prods fst]; rw !it_mkProd_or_LetIn_cons;
    apply ih; [exact tail|].
  all: cbn [mkProd_or_LetIn decl_body decl_type decl_sort decl_name annotation_skeleton];
    congruence.
Qed.

Lemma close_lambdas_same_skeleton Γ Δ A B s r t v :
  recursive_skeleton_context Γ = recursive_skeleton_context Δ ->
  annotation_skeleton t = annotation_skeleton v ->
  annotation_skeleton (it_mkLambda_or_LetIn Γ A s t) =
    annotation_skeleton (it_mkLambda_or_LetIn Δ B r v).
Proof.
  revert Δ A B s r t v.
  induction Γ as [|[na [value|] D sd] Γ ih];
    intros [|[nb [value'|] E rd] Δ] A B s r t v same body;
    try discriminate same; try exact body.
  all: unfold recursive_skeleton_context, map_context_su in same;
    cbn [map map_decl_su decl_name decl_type decl_body decl_sort option_map] in same.
  all: have tail := f_equal (@tl context_decl) same.
  all: cbn [tl] in tail.
  all: injection same; intros; subst nb.
  all: rw !it_mkLambda_or_LetIn_cons; apply ih; [exact tail|].
  all: cbn [mkLambda_or_LetIn decl_body decl_type decl_sort decl_name annotation_skeleton];
    congruence.
Qed.

(** The generated prefix is a sequence of applications. Its skeleton
    contains exactly the supplied arguments and retains no domain caches. *)
Lemma context_arguments_skeleton Γ k :
  P.context_arguments (recursive_skeleton_context Γ) k = P.context_arguments Γ k.
Proof.
  unfold P.context_arguments, mapi. f_equal.
  generalize 0 as start.
  induction Γ as [|[na [value|] A sd] Γ ih]; intro start; [reflexivity| |].
  all: cbn [recursive_skeleton_context map_context_su map map_decl_su mapi_rec
    flat_map decl_body fst snd option_map].
  all: now rw ih.
Qed.

Lemma context_assumptions_skeleton Γ :
  context_assumptions (recursive_skeleton_context Γ) = context_assumptions Γ.
Proof.
  induction Γ as [|[na [value|] A sd] Γ ih]; [reflexivity| |].
  all: cbn [recursive_skeleton_context map_context_su map map_decl_su context_assumptions
    decl_body option_map]; now rw ih.
Qed.

Lemma product_arity_skeleton ty :
  product_arity (annotation_skeleton ty) = product_arity ty.
Proof. induction ty; cbn [annotation_skeleton product_arity]; congruence. Qed.

(** Applications have the same skeleton when their heads and argument lists
    agree after erasure, regardless of the domain and codomain caches. *)
Lemma apply_telescope_value_skeleton decls result r head values args out :
  P.apply_telescope decls result r head values args = Some out ->
  annotation_skeleton out.(P.generated_value) = fold_left (fun f a =>
    tApp (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0 (tSort Sort.type0)
      (tSort Sort.type0) f a) (map annotation_skeleton args) (annotation_skeleton head).
Proof.
  induction decls as [|[na [value|] A s] decls ih] in head, values, args, out |- *.
  - destruct args; [intros [= <-]; reflexivity|discriminate].
  - apply ih.
  - destruct args as [|arg args]; [discriminate|]. exact (ih _ _ args _).
Qed.

Lemma apply_source_type_value_skeleton ty r head values args out :
  P.apply_source_type ty r head values args = Some out ->
  annotation_skeleton out.(P.generated_value) = fold_left (fun f a =>
    tApp (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0 (tSort Sort.type0)
      (tSort Sort.type0) f a) (map annotation_skeleton args) (annotation_skeleton head).
Proof.
  induction ty in r, head, values, args, out |- *;
    cbn [P.apply_source_type];
    try solve [destruct args; [intros [= <-]; reflexivity|discriminate]].
  - destruct args as [|arg args]; [discriminate|]. exact (IHty2 _ _ _ args _).
  - apply IHty3.
Qed.

Lemma context_skeleton_at Γ Δ i d :
  recursive_skeleton_context Γ = recursive_skeleton_context Δ ->
  nth_error Γ i = Some d ->
  exists d', nth_error Δ i = Some d' /\
    annotation_skeleton d.(decl_type) = annotation_skeleton d'.(decl_type).
Proof.
  intros same found.
  pose proof (f_equal (fun ctx => nth_error ctx i) same) as indexed.
  unfold recursive_skeleton_context, map_context_su in indexed.
  rw !nth_error_map found in indexed.
  destruct (nth_error Δ i) as [d'|] eqn:found'; [|discriminate].
  cbn [option_map] in indexed.
  apply (f_equal (fun o => option_map decl_type o)) in indexed.
  cbn [option_map map_decl_su decl_type] in indexed.
  injection indexed as typed.
  now exists d'.
Qed.

Lemma apply_rel_value_skeleton Γ position args out d :
  nth_error Γ position = Some d ->
  P.apply_rel Γ position args = Some out ->
  #|args| = product_arity d.(decl_type) /\
  annotation_skeleton out.(P.generated_value) = fold_left (fun f a =>
    tApp (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0 (tSort Sort.type0)
      (tSort Sort.type0) f a) (map annotation_skeleton args) (tRel position).
Proof.
  unfold P.apply_rel. intros found. rw found. cbn beta iota zeta.
  have arity := product_arity_decompose (lift0 (S position) d.(decl_type)) d.(decl_sort).
  destruct (P.decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort))
    as [[ctx result] r].
  intro application. split.
  - have count := apply_telescope_arity _ _ _ _ _ _ _ application.
    now rw context_assumptions_rev arity product_arity_lift in count.
  - exact (apply_telescope_value_skeleton _ _ _ _ _ _ _ application).
Qed.

Lemma apply_rel_same_skeleton Γ Δ i args args' result :
  recursive_skeleton_context Γ = recursive_skeleton_context Δ ->
  map annotation_skeleton args = map annotation_skeleton args' ->
  P.apply_rel Γ i args = Some result ->
  exists result', P.apply_rel Δ i args' = Some result' /\
    annotation_skeleton result.(P.generated_value) =
      annotation_skeleton result'.(P.generated_value).
Proof.
  intros same argument_eq generated.
  destruct (nth_error Γ i) as [d|] eqn:found; [|unfold P.apply_rel in generated; now rw found in generated].
  destruct (context_skeleton_at Γ Δ i d same found) as [d' [found' typed]].
  destruct (apply_rel_value_skeleton _ _ _ _ _ found generated) as [arity value].
  have count : #|args| = #|args'|.
  { have lens := f_equal (@List.length term) argument_eq. now rw !length_map in lens. }
  have arity' : #|args'| = product_arity d'.(decl_type).
  { rw -count arity -(product_arity_skeleton d.(decl_type)) typed product_arity_skeleton. reflexivity. }
  destruct (apply_rel_success Δ i args' d' found' arity') as [result' success].
  destruct (apply_rel_value_skeleton _ _ _ _ _ found' success) as [_ value'].
  exists result'. split; [exact success|]. now rw value value' argument_eq.
Qed.

Lemma apply_source_rel_same_skeleton Γ Δ i args args' result :
  recursive_skeleton_context Γ = recursive_skeleton_context Δ ->
  map annotation_skeleton args = map annotation_skeleton args' ->
  P.apply_source_rel Γ i args = Some result ->
  exists result', P.apply_source_rel Δ i args' = Some result' /\
    annotation_skeleton result.(P.generated_value) =
      annotation_skeleton result'.(P.generated_value).
Proof.
  intros same argument_eq generated.
  unfold P.apply_source_rel in generated.
  destruct (nth_error Γ i) as [d|] eqn:found; [|discriminate].
  destruct (context_skeleton_at Γ Δ i d same found) as [d' [found' typed]].
  have arity := apply_source_type_arity _ _ _ _ _ _ generated.
  rw product_arity_lift in arity.
  have count : #|args| = #|args'|.
  { have lens := f_equal (@List.length term) argument_eq. now rw !length_map in lens. }
  have arity' : #|args'| = product_arity d'.(decl_type).
  { rw -count arity -(product_arity_skeleton d.(decl_type)) typed product_arity_skeleton. reflexivity. }
  destruct (apply_source_rel_success Δ i args' d' found' arity') as [result' success].
  exists result'. split; [exact success|].
  unfold P.apply_source_rel in success. rw found' in success.
  now rw (apply_source_type_value_skeleton _ _ _ _ _ _ generated)
    (apply_source_type_value_skeleton _ _ _ _ _ _ success) argument_eq.
Qed.

Lemma recursive_skeleton_context_cons decl Γ :
  recursive_skeleton_context (decl :: Γ) =
    map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton decl :: recursive_skeleton_context Γ.
Proof. reflexivity. Qed.

Lemma recursive_skeleton_context_app Γ Δ :
  recursive_skeleton_context (Γ ++ Δ) =
    recursive_skeleton_context Γ ++ recursive_skeleton_context Δ.
Proof. apply map_app. Qed.

Lemma recursive_skeleton_context_length Γ : #|recursive_skeleton_context Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma same_skeleton_context_length Γ Δ :
  recursive_skeleton_context Γ = recursive_skeleton_context Δ -> #|Γ| = #|Δ|.
Proof. intro same. now rw -(recursive_skeleton_context_length Γ) same recursive_skeleton_context_length. Qed.

Lemma same_skeleton_context_arguments Γ Δ k :
  recursive_skeleton_context Γ = recursive_skeleton_context Δ ->
  P.context_arguments Γ k = P.context_arguments Δ k.
Proof. intro same. now rw -(context_arguments_skeleton Γ k) same context_arguments_skeleton. Qed.

Lemma recursive_skeleton_context_idempotent Γ :
  recursive_skeleton_context (recursive_skeleton_context Γ) = recursive_skeleton_context Γ.
Proof.
  unfold recursive_skeleton_context, map_context_su.
  rw map_map. apply map_ext. intros [na [value|] A s];
    unfold map_decl_su; cbn [decl_type decl_body decl_sort decl_name option_map];
    now rw !annotation_skeleton_idempotent.
Qed.

Lemma get_indices_skeleton u ind :
  P.get_indices u (guard_inductive_skeleton ind) =
    recursive_skeleton_context (P.get_indices u ind).
Proof. apply Logic.eq_sym. apply recursive_skeleton_context_instance. Qed.

Lemma get_args_skeleton u ctor :
  P.get_args u (guard_constructor_skeleton ctor) =
    ((recursive_skeleton_context (P.get_args u ctor).1),
      map annotation_skeleton (P.get_args u ctor).2).
Proof.
  unfold P.get_args. cbn [guard_constructor_skeleton cstr_indices cstr_args fst snd].
  rw -recursive_skeleton_context_instance !map_map.
  f_equal. apply map_ext. intro t. symmetry. apply annotation_skeleton_subst_instance.
Qed.

Lemma make_ind_same_skeleton kn u i uniform uniform' nonuniform nonuniform' indices indices' depth :
  recursive_skeleton_context uniform = recursive_skeleton_context uniform' ->
  recursive_skeleton_context nonuniform = recursive_skeleton_context nonuniform' ->
  recursive_skeleton_context indices = recursive_skeleton_context indices' ->
  P.make_ind kn u i uniform nonuniform indices depth =
    P.make_ind kn u i uniform' nonuniform' indices' depth.
Proof.
  intros uniform_eq nonuniform_eq indices_eq.
  unfold P.make_ind. rw (same_skeleton_context_length _ _ nonuniform_eq)
    (same_skeleton_context_length _ _ indices_eq).
  now rw !(same_skeleton_context_arguments _ _ _ uniform_eq)
    !(same_skeleton_context_arguments _ _ _ nonuniform_eq)
    !(same_skeleton_context_arguments _ _ _ indices_eq).
Qed.

Lemma make_type_pred_skeleton kn u i ind s uniform uniform' nonuniform nonuniform' depth :
  recursive_skeleton_context uniform = recursive_skeleton_context uniform' ->
  recursive_skeleton_context nonuniform = recursive_skeleton_context nonuniform' ->
  annotation_skeleton (P.make_type_pred kn u i ind s uniform nonuniform depth).1 =
    annotation_skeleton (P.make_type_pred kn u i (guard_inductive_skeleton ind)
      s uniform' nonuniform' depth).1.
Proof.
  intros uniform_eq nonuniform_eq. unfold P.make_type_pred. cbn beta zeta.
  have indices_eq : recursive_skeleton_context (P.get_indices u ind) =
    recursive_skeleton_context (P.get_indices u (guard_inductive_skeleton ind)).
  { now rw get_indices_skeleton recursive_skeleton_context_idempotent. }
  rw (make_ind_same_skeleton _ _ _ _ _ _ _ _ _ _ uniform_eq nonuniform_eq indices_eq).
  apply close_prods_same_skeleton; [|reflexivity].
  rw !recursive_skeleton_context_cons.
  cbn [guard_inductive_skeleton ind_relevance ind_sort].
  f_equal.
  rw !recursive_skeleton_context_app !skeleton_lift_context indices_eq nonuniform_eq
    (same_skeleton_context_length _ _ nonuniform_eq). reflexivity.
Qed.

Lemma make_pred_context_skeleton kn u mib s uniform uniform' nonuniform nonuniform' :
  recursive_skeleton_context uniform = recursive_skeleton_context uniform' ->
  recursive_skeleton_context nonuniform = recursive_skeleton_context nonuniform' ->
  recursive_skeleton_context (P.make_pred_context kn u mib s uniform nonuniform) =
    recursive_skeleton_context (P.make_pred_context kn u (guard_block_skeleton mib) s uniform' nonuniform').
Proof.
  intros uniform_eq nonuniform_eq. unfold P.make_pred_context.
  cbn [guard_block_skeleton ind_bodies].
  rw !recursive_skeleton_context_rev. f_equal.
  unfold recursive_skeleton_context, map_context_su.
  rw mapi_map !map_mapi. apply mapi_ext. intros i component.
  unfold map_decl_su. cbn [vass decl_type decl_body decl_sort decl_name option_map].
  now rw (make_type_pred_skeleton _ _ _ _ _ _ _ _ _ _ uniform_eq nonuniform_eq).
Qed.

Lemma make_return_context_skeleton kn u i ind uniform uniform' nonuniform nonuniform' depth :
  recursive_skeleton_context uniform = recursive_skeleton_context uniform' ->
  recursive_skeleton_context nonuniform = recursive_skeleton_context nonuniform' ->
  recursive_skeleton_context (P.make_return_context kn u i ind uniform nonuniform depth) =
    recursive_skeleton_context (P.make_return_context kn u i (guard_inductive_skeleton ind)
      uniform' nonuniform' depth).
Proof.
  intros uniform_eq nonuniform_eq. unfold P.make_return_context. cbn beta zeta.
  have indices_eq : recursive_skeleton_context (P.get_indices u ind) =
    recursive_skeleton_context (P.get_indices u (guard_inductive_skeleton ind)).
  { now rw get_indices_skeleton recursive_skeleton_context_idempotent. }
  rw (make_ind_same_skeleton _ _ _ _ _ _ _ _ _ _ uniform_eq nonuniform_eq indices_eq).
  cbn [guard_inductive_skeleton ind_relevance ind_sort].
  rw !recursive_skeleton_context_cons.
  now rw !recursive_skeleton_context_app !skeleton_lift_context indices_eq nonuniform_eq
    (same_skeleton_context_length _ _ nonuniform_eq).
Qed.

Lemma make_pred_same_skeleton Γ Δ i params params' indices indices' value value' result :
  recursive_skeleton_context Γ = recursive_skeleton_context Δ ->
  map annotation_skeleton params = map annotation_skeleton params' ->
  map annotation_skeleton indices = map annotation_skeleton indices' ->
  annotation_skeleton value = annotation_skeleton value' ->
  P.make_pred Γ i params indices value = Some result ->
  exists result', P.make_pred Δ i params' indices' value' = Some result' /\
    annotation_skeleton result.(P.generated_value) =
      annotation_skeleton result'.(P.generated_value).
Proof.
  unfold P.make_pred. intros same params_eq indices_eq value_eq generated.
  eapply apply_rel_same_skeleton; [exact same| |exact generated].
  now rw !map_app params_eq indices_eq /= value_eq.
Qed.

Lemma make_return_type_skeleton kn u i ind s uniform uniform' nonuniform nonuniform'
    ninds nctors outer outer' ty :
  recursive_skeleton_context uniform = recursive_skeleton_context uniform' ->
  recursive_skeleton_context nonuniform = recursive_skeleton_context nonuniform' ->
  recursive_skeleton_context outer = recursive_skeleton_context outer' ->
  P.make_return_type kn u i ind s uniform nonuniform ninds nctors outer = Some ty ->
  exists ty', P.make_return_type kn u i (guard_inductive_skeleton ind) s
    uniform' nonuniform' ninds nctors outer' = Some ty' /\
    annotation_skeleton ty.1 = annotation_skeleton ty'.1.
Proof.
  intros uniform_eq nonuniform_eq outer_eq.
  have indices_eq : recursive_skeleton_context (P.get_indices u ind) =
    recursive_skeleton_context (P.get_indices u (guard_inductive_skeleton ind)).
  { now rw get_indices_skeleton recursive_skeleton_context_idempotent. }
  have return_eq := make_return_context_skeleton kn u i ind
    uniform uniform' nonuniform nonuniform' (ninds + nctors) uniform_eq nonuniform_eq.
  unfold P.make_return_type. cbn beta zeta.
  set (indices := P.get_indices u ind) in indices_eq |- *.
  set (indices' := P.get_indices u (guard_inductive_skeleton ind)) in indices_eq |- *.
  set (ctx := P.make_return_context kn u i ind uniform nonuniform (ninds + nctors)) in return_eq |- *.
  set (ctx' := P.make_return_context kn u i (guard_inductive_skeleton ind) uniform' nonuniform' (ninds + nctors)) in return_eq |- *.
  set pos := #|nonuniform| + #|indices| + 1 + nctors + (ninds - S i).
  fold pos.
  destruct (P.make_pred (ctx ++ outer) pos (P.context_arguments nonuniform (S #|indices|))
    (P.context_arguments indices 1) (tRel 0)) as [result|] eqn:applied; [|discriminate].
  intros [= <-].
  have ctx_agrees : recursive_skeleton_context (ctx ++ outer) = recursive_skeleton_context (ctx' ++ outer').
  { now rw !recursive_skeleton_context_app return_eq outer_eq. }
  rw -(same_skeleton_context_length _ _ nonuniform_eq)
    -(same_skeleton_context_length _ _ indices_eq) -?(same_skeleton_context_arguments _ _ _ nonuniform_eq)
    -?(same_skeleton_context_arguments _ _ _ indices_eq).
  fold pos.
  destruct (make_pred_same_skeleton _ _ _ _ _ _ _ _ _ _ ctx_agrees eq_refl eq_refl eq_refl applied)
    as [op [callee value_eq]].
  rw callee. exists (P.close_prods ctx' s op.(P.generated_value)).
  split; [reflexivity|]. now apply close_prods_same_skeleton.
Qed.

Lemma decompose_prod_decls_same_skeleton ty ty' sd sd' locals locals' head head' r r' :
  annotation_skeleton ty = annotation_skeleton ty' ->
  P.decompose_prod_decls ty sd = (locals, head, r) ->
  P.decompose_prod_decls ty' sd' = (locals', head', r') ->
  recursive_skeleton_context locals = recursive_skeleton_context locals' /\
  annotation_skeleton head = annotation_skeleton head'.
Proof.
  intros same first second.
  have left := decompose_prod_decls_skeleton ty sd Sort.type0.
  have right := decompose_prod_decls_skeleton ty' sd' Sort.type0.
  rw first in left. rw second in right.
  rw -same left in right. now injection right.
Qed.

Lemma make_rec_call_proof_skeleton kn mib n Γ Γ' shared_args off i ty ty' sd sd' out :
  recursive_skeleton_context Γ = recursive_skeleton_context Γ' ->
  annotation_skeleton ty = annotation_skeleton ty' ->
  P.make_rec_call_proof kn mib n Γ shared_args off i ty sd = Some out ->
  exists out', P.make_rec_call_proof kn (guard_block_skeleton mib) n Γ' shared_args off i ty' sd' = Some out' /\
    option_map annotation_skeleton out = option_map annotation_skeleton out'.
Proof.
  intros ctx_eq type_eq. unfold P.make_rec_call_proof.
  destruct (P.decompose_prod_decls ty sd) as [[locals head] r] eqn:source.
  destruct (P.decompose_prod_decls ty' sd') as [[locals' head'] r'] eqn:target.
  destruct (decompose_prod_decls_same_skeleton _ _ _ _ _ _ _ _ _ _ type_eq source target)
    as [locals_eq head_eq].
  destruct head; destruct head'; cbn [annotation_skeleton] in head_eq;
    try discriminate head_eq; try solve [intros [= <-]; exists None; split; reflexivity].
  injection head_eq as eq_ind eq_instance args_eq.
  subst.
  destruct (eqb kn (inductive_mind ind0)); [|intros [= <-]; exists None; split; reflexivity].
  cbn [guard_block_skeleton ind_bodies]. rw nth_error_map length_map.
  destruct (nth_error mib.(ind_bodies) ind0.(inductive_ind)); cbn [option_map]; [|discriminate].
  rw -(same_skeleton_context_length _ _ locals_eq) -(same_skeleton_context_arguments _ _ _ locals_eq).
  have local_eq : recursive_skeleton_context (locals ++ Γ) = recursive_skeleton_context (locals' ++ Γ').
  { now rw !recursive_skeleton_context_app locals_eq ctx_eq. }
  destruct (P.apply_source_rel (locals ++ Γ) (i + #|locals|) (P.context_arguments locals 0))
    as [value|] eqn:generated_field; [|discriminate].
  destruct (apply_source_rel_same_skeleton _ _ _ _ _ _ local_eq eq_refl generated_field)
    as [value' [field' field_eq]].
  rw field'.
  destruct (P.apply_rel (locals ++ Γ) (off + (#|mib.(ind_bodies)| - S ind0.(inductive_ind)) + #|locals|)
    (map (lift0 #|locals|) shared_args ++ skipn n args ++ [value.(P.generated_value)])) as [call|] eqn:generated_call; [|discriminate].
  have arguments_eq : map annotation_skeleton (map (lift0 #|locals|) shared_args ++ skipn n args ++ [value.(P.generated_value)]) =
      map annotation_skeleton (map (lift0 #|locals|) shared_args ++ skipn n args0 ++ [value'.(P.generated_value)]).
  { now rw !map_app !map_skipn args_eq /= field_eq. }
  destruct (apply_rel_same_skeleton _ _ _ _ _ _ local_eq arguments_eq generated_call)
    as [call' [applied' call_eq]].
  rw applied'. intros [= <-].
  eexists (Some _). split; [reflexivity|]. cbn [option_map P.close_lambdas P.generated_value].
  f_equal. now apply close_lambdas_same_skeleton.
Qed.

Lemma make_rec_call_hyp_skeleton kn mib s n Γ Γ' off i ty ty' sd sd' out :
  recursive_skeleton_context Γ = recursive_skeleton_context Γ' ->
  annotation_skeleton ty = annotation_skeleton ty' ->
  P.make_rec_call_hyp kn mib s n Γ off i ty sd = Some out ->
  exists out', P.make_rec_call_hyp kn (guard_block_skeleton mib) s n Γ' off i ty' sd' = Some out' /\
    option_map (fun p => annotation_skeleton p.1) out =
      option_map (fun p => annotation_skeleton p.1) out'.
Proof.
  intros ctx_eq type_eq. unfold P.make_rec_call_hyp.
  destruct (P.decompose_prod_decls ty sd) as [[locals head] r] eqn:source.
  destruct (P.decompose_prod_decls ty' sd') as [[locals' head'] r'] eqn:target.
  destruct (decompose_prod_decls_same_skeleton _ _ _ _ _ _ _ _ _ _ type_eq source target)
    as [locals_eq head_eq].
  destruct head; destruct head'; cbn [annotation_skeleton] in head_eq;
    try discriminate head_eq; try solve [intros [= <-]; exists None; split; reflexivity].
  injection head_eq as eq_ind eq_instance args_eq. subst.
  destruct (eqb kn (inductive_mind ind0)); [|intros [= <-]; exists None; split; reflexivity].
  cbn [guard_block_skeleton ind_bodies ind_npars]. rw nth_error_map length_map.
  destruct (nth_error mib.(ind_bodies) ind0.(inductive_ind)); cbn [option_map]; [|discriminate].
  rw -(same_skeleton_context_length _ _ locals_eq) -(same_skeleton_context_arguments _ _ _ locals_eq).
  have local_eq : recursive_skeleton_context (locals ++ Γ) = recursive_skeleton_context (locals' ++ Γ').
  { now rw !recursive_skeleton_context_app locals_eq ctx_eq. }
  destruct (P.apply_source_rel (locals ++ Γ) (i + #|locals|) (P.context_arguments locals 0))
    as [value|] eqn:generated_field; [|discriminate].
  destruct (apply_source_rel_same_skeleton _ _ _ _ _ _ local_eq eq_refl generated_field)
    as [value' [field' field_eq]].
  rw field'.
  destruct (P.make_pred (locals ++ Γ) (off + (#|mib.(ind_bodies)| - S ind0.(inductive_ind)) + #|locals|)
    (skipn n (firstn mib.(ind_npars) args)) (skipn mib.(ind_npars) args) value.(P.generated_value))
    as [call|] eqn:generated_call; [|discriminate].
  have parameters_eq : map annotation_skeleton (skipn n (firstn mib.(ind_npars) args)) =
      map annotation_skeleton (skipn n (firstn mib.(ind_npars) args0)).
  { now rw !map_skipn -!List.firstn_map args_eq. }
  have indices_eq : map annotation_skeleton (skipn mib.(ind_npars) args) =
      map annotation_skeleton (skipn mib.(ind_npars) args0).
  { now rw !map_skipn args_eq. }
  destruct (make_pred_same_skeleton _ _ _ _ _ _ _ _ _ _ local_eq parameters_eq indices_eq field_eq generated_call)
    as [call' [applied' call_eq]].
  rw applied'. intros [= <-].
  eexists (Some _). split; [reflexivity|]. cbn [option_map].
  f_equal. now apply close_prods_same_skeleton.
Qed.

Lemma compute_args_fix_skeleton kn mib n Γ Γ' shared_args off fields fields' values :
  recursive_skeleton_context Γ = recursive_skeleton_context Γ' ->
  All2 (fun '(i, d) '(j,d') => i = j ×
    map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton d =
    map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton d') fields fields' ->
  P.compute_args_fix kn mib n Γ shared_args off fields = Some values ->
  exists values', P.compute_args_fix kn (guard_block_skeleton mib) n Γ' shared_args off fields' = Some values' /\
    map annotation_skeleton values = map annotation_skeleton values'.
Proof.
  intros ctx_eq related. induction related as [|[i d] [j d'] fields fields' [<- decl_eq] related ih]
    in values |- *.
  - intros [= <-]. now exists [].
  - cbn [P.compute_args_fix].
    destruct (P.compute_args_fix kn mib n Γ shared_args off fields) as [rest|] eqn:rest_at; [|discriminate].
    destruct (ih _ eq_refl) as [rest' [generated_rest same_rest]].
    rw generated_rest.
    destruct d as [na [value|] A s], d' as [na' [value'|] A' s'];
      unfold map_decl_su in decl_eq; cbn [decl_type decl_body decl_sort decl_name option_map] in decl_eq |- *;
      try discriminate decl_eq.
    + intro generated. injection generated as <-. now exists rest'.
    + injection decl_eq as _ typed.
      have lift_eq : annotation_skeleton (lift0 (S i) A) =
        annotation_skeleton (lift0 (S i) A') by now rw !skeleton_lift typed.
      destruct (P.make_rec_call_proof kn mib n Γ shared_args off i (lift0 (S i) A) s)
        as [call|] eqn:call_at; [|discriminate].
      destruct (make_rec_call_proof_skeleton kn mib n Γ Γ' shared_args off i (lift0 (S i) A) (lift0 (S i) A') s s' call
          ctx_eq lift_eq call_at)
        as [call' [generated_call same_call]].
      rw generated_call. intros [= <-].
      eexists. split; [reflexivity|].
      destruct call, call'; cbn [option_map map annotation_skeleton] in same_call |- *;
        try discriminate same_call; try now rw same_rest.
Qed.

Lemma relocate_fields_skeleton positions depth t :
  annotation_skeleton (P.relocate_fields positions depth t) =
    P.relocate_fields positions depth (annotation_skeleton t).
Proof.
  unfold P.relocate_fields. rw skeleton_subst0 skeleton_lift map_map. reflexivity.
Qed.

Lemma relocate_fields_same_skeleton_decl positions depth d d' :
  map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton d =
    map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton d' ->
  map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton
    (map_decl (P.relocate_fields positions depth) d) =
  map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton
    (map_decl (P.relocate_fields positions depth) d').
Proof.
  destruct d as [na [value|] A s], d' as [na' [value'|] A' s'];
    unfold map_decl, map_decl_su; cbn [decl_type decl_body decl_sort decl_name option_map];
    try discriminate; intros same; injection same; intros; subst;
    now rw !relocate_fields_skeleton.
Qed.

Lemma interleave_induction_hypotheses_skeleton build build' s depth fields fields'
    Γ Γ' refs output :
  (forall ctx ctx' source source' d d' h,
    recursive_skeleton_context ctx = recursive_skeleton_context ctx' ->
    map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton d =
      map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton d' ->
    build ctx source d = Some h ->
    exists h', build' ctx' source' d' = Some h' /\
      option_map (fun p => annotation_skeleton p.1) h =
        option_map (fun p => annotation_skeleton p.1) h') ->
  All2 (fun p q => map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton p.2 =
    map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton q.2) fields fields' ->
  recursive_skeleton_context Γ = recursive_skeleton_context Γ' ->
  P.interleave_induction_hypotheses build s depth fields Γ refs = Some output ->
  exists output', P.interleave_induction_hypotheses build' s depth fields' Γ' refs = Some output' /\
    recursive_skeleton_context output.1 = recursive_skeleton_context output'.1 /\ output.2 = output'.2.
Proof.
  intros transfer related. induction related as [|[source old] [source' old'] fields fields' arg_eq related ih]
    in Γ, Γ', refs, output |- *.
  - intros same [= <-]. now exists (Γ',refs).
  - intros same. cbn [P.interleave_induction_hypotheses snd] in *.
    rw -(same_skeleton_context_length _ _ same).
    set arg := map_decl (P.relocate_fields refs (#|Γ| - depth)) old.
    set arg' := map_decl (P.relocate_fields refs (#|Γ| - depth)) old'.
    have arg_skeleton := relocate_fields_same_skeleton_decl refs (#|Γ| - depth) old old' arg_eq.
    fold arg arg' in arg_skeleton.
    destruct (build Γ source arg) as [hyp|] eqn:built; [|discriminate].
    destruct (transfer Γ Γ' source source' arg arg' hyp same arg_skeleton built) as [hyp' [built' hyp_eq]].
    rw built'.
    have arg_context : recursive_skeleton_context (arg :: Γ) = recursive_skeleton_context (arg' :: Γ').
    { now rw !recursive_skeleton_context_cons same arg_skeleton. }
    destruct hyp as [[ty sd]|], hyp' as [[ty' sd']|]; cbn [option_map fst snd] in hyp_eq |- *;
      try discriminate hyp_eq.
    + injection hyp_eq as hyp_type.
      have extended : recursive_skeleton_context
          (vass (mkBindAnn nAnon (relevance_of_sort s)) sd ty :: arg :: Γ) =
        recursive_skeleton_context (vass (mkBindAnn nAnon (relevance_of_sort s)) sd' ty' :: arg' :: Γ').
      { rw !recursive_skeleton_context_cons in arg_context |- *.
        unfold map_decl_su. cbn [decl_body decl_type decl_sort decl_name option_map].
        now rw hyp_type arg_context. }
      exact (ih _ _ _ _ extended).
    + exact (ih _ _ _ _ arg_context).
Qed.

Lemma make_args_and_rec_calls_skeleton kn mib s n offset base base' args args' Γ Γ' refs output :
  recursive_skeleton_context base = recursive_skeleton_context base' ->
  recursive_skeleton_context args = recursive_skeleton_context args' ->
  recursive_skeleton_context Γ = recursive_skeleton_context Γ' ->
  P.make_args_and_rec_calls kn mib s n offset base args Γ refs = Some output ->
  exists output', P.make_args_and_rec_calls kn (guard_block_skeleton mib) s n offset
      base' args' Γ' refs = Some output' /\
    recursive_skeleton_context output.1 = recursive_skeleton_context output'.1 /\ output.2 = output'.2.
Proof.
  intros base_eq args_eq ctx_eq. unfold P.make_args_and_rec_calls.
  apply interleave_induction_hypotheses_skeleton; [| |exact ctx_eq].
  - intros Δ Δ' source source' d d' h same decl_eq built.
    destruct d as [na [value|] A sd], d' as [na' [value'|] A' sd'];
      unfold map_decl_su in decl_eq; cbn [decl_body decl_name decl_type decl_sort option_map] in decl_eq, built |- *;
      try discriminate decl_eq.
    + injection built as <-. now exists None.
    + have widened : annotation_skeleton (lift0 1 A) = annotation_skeleton (lift0 1 A').
      { injection decl_eq as _ typed. now rw !skeleton_lift typed. }
      have local_eq : recursive_skeleton_context (vass na sd A :: Δ ++ base) =
        recursive_skeleton_context (vass na' sd' A' :: Δ' ++ base').
      { rw !recursive_skeleton_context_cons !recursive_skeleton_context_app.
        unfold map_decl_su. cbn [vass decl_type decl_body decl_sort decl_name option_map].
        now rw decl_eq same base_eq. }
      rw -(same_skeleton_context_length _ _ same).
      exact (make_rec_call_hyp_skeleton _ _ _ _ _ _ _ _ _ _ _ _ _ local_eq widened built).
  - unfold recursive_skeleton_context, map_context_su in args_eq.
    have raw : All2 (fun d d' => map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton d =
      map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton d') args args'.
    { apply All2_map_inv. now apply All2_eq_eq. }
    exact (All2_map (f := fun d => (d,d)) (g := fun d => (d,d)) raw).
Qed.

Lemma constructor_argument_values_skeleton args args' positions :
  recursive_skeleton_context args = recursive_skeleton_context args' ->
  flat_map (fun di => match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine args positions) =
  flat_map (fun di => match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine args' positions).
Proof.
  revert args' positions.
  induction args as [|[na [value|] A s] args ih];
    intros [|[na' [value'|] A' s'] suffix] ps same;
    destruct ps; try reflexivity; try discriminate same.
  all: rw !recursive_skeleton_context_cons in same.
  all: have tail := f_equal (@tl context_decl) same.
  all: cbn [tl combine flat_map decl_body fst snd List.app].
  all: now rw (ih _ _ tail).
Qed.

Lemma make_type_ctor_skeleton kn u mib s i j ctor uniform uniform' nonuniform nonuniform'
    previous outer outer' ty :
  recursive_skeleton_context uniform = recursive_skeleton_context uniform' ->
  recursive_skeleton_context nonuniform = recursive_skeleton_context nonuniform' ->
  recursive_skeleton_context outer = recursive_skeleton_context outer' ->
  P.make_type_ctor kn u mib s i j ctor uniform nonuniform previous outer = Some ty ->
  exists ty', P.make_type_ctor kn u (guard_block_skeleton mib) s i j
    (guard_constructor_skeleton ctor) uniform' nonuniform' previous outer' = Some ty' /\
    annotation_skeleton ty.1 = annotation_skeleton ty'.1.
Proof.
  intros uniform_eq nonuniform_eq outer_eq. unfold P.make_type_ctor.
  rw get_args_skeleton.
  destruct (P.get_args u ctor) as [args indices]. cbn [fst snd].
  cbn [guard_block_skeleton ind_bodies]. rw length_map.
  rw -(same_skeleton_context_length _ _ nonuniform_eq)
    -(same_skeleton_context_arguments _ _ _ uniform_eq).
  set extra := #|mib.(ind_bodies)| + previous.
  set base := lift_context extra 0 nonuniform ++ outer.
  set base' := lift_context extra 0 nonuniform' ++ outer'.
  set raw := List.rev (lift_context extra #|nonuniform| args).
  set raw' := List.rev (lift_context extra #|nonuniform| (recursive_skeleton_context args)).
  have base_eq : recursive_skeleton_context base = recursive_skeleton_context base'.
  { unfold base, base'. now rw !recursive_skeleton_context_app !skeleton_lift_context nonuniform_eq outer_eq. }
  have raw_eq : recursive_skeleton_context raw = recursive_skeleton_context raw'.
  { unfold raw, raw'.
    rw (recursive_skeleton_context_rev (lift_context extra #|nonuniform| args))
      (recursive_skeleton_context_rev (lift_context extra #|nonuniform| (recursive_skeleton_context args))).
    now rw !skeleton_lift_context recursive_skeleton_context_idempotent. }
  have args_eq : recursive_skeleton_context args =
    recursive_skeleton_context (recursive_skeleton_context args) by now rw recursive_skeleton_context_idempotent.
  match goal with
  | |- context [P.make_args_and_rec_calls kn mib s ?count ?offset base raw [] []] =>
    destruct (P.make_args_and_rec_calls kn mib s count offset base raw [] [])
      as [[fields positions]|] eqn:built
  end; [|discriminate].
  destruct (make_args_and_rec_calls_skeleton _ _ _ _ _ _ _ _ _ _ _ _ _ base_eq raw_eq eq_refl built)
    as [[fields' positions'] [built' [field_eq pos_eq]]].
  cbn [fst snd] in field_eq, pos_eq. subst positions'.
  rw built'. cbn beta iota zeta.
  have local_eq : recursive_skeleton_context (fields ++ base) = recursive_skeleton_context (fields' ++ base').
  { now rw (recursive_skeleton_context_app fields base)
      (recursive_skeleton_context_app fields' base') field_eq base_eq. }
  rw -(same_skeleton_context_length _ _ field_eq) recursive_skeleton_context_length
    -?(same_skeleton_context_arguments _ _ _ uniform_eq) -?(same_skeleton_context_arguments _ _ _ nonuniform_eq)
    -(constructor_argument_values_skeleton _ _ positions args_eq).
  set depth := #|fields|.
  set value := tConstruct (mkInd kn i) j u _.
  match goal with
  | |- context [P.make_pred (fields ++ base) ?pos ?pars ?inds value] =>
    destruct (P.make_pred (fields ++ base) pos pars inds value) as [result|] eqn:applied
  end; [|discriminate].
  have indices_eq :
    map annotation_skeleton (map (fun t => P.relocate_fields positions depth
      (lift extra (#|args| + #|nonuniform|) t)) indices) =
    map annotation_skeleton (map (fun t => P.relocate_fields positions depth
      (lift extra (#|args| + #|nonuniform|) t)) (map annotation_skeleton indices)).
  { rw !map_map. apply map_ext. intro t. now rw !relocate_fields_skeleton !skeleton_lift annotation_skeleton_idempotent. }
  destruct (make_pred_same_skeleton _ _ _ _ _ _ _ _ _ _ local_eq eq_refl indices_eq eq_refl applied)
    as [result' [applied' result_eq]].
  rw applied'. intros [= <-]. eexists. split; [reflexivity|].
  apply close_prods_same_skeleton; [|exact result_eq].
  now rw !recursive_skeleton_context_app !skeleton_lift_context field_eq nonuniform_eq.
Qed.

Lemma constructors_skeleton mib :
  P.constructors (guard_block_skeleton mib) =
  map (fun '(i, j, ctor) => (i, j, guard_constructor_skeleton ctor)) (P.constructors mib).
Proof.
  unfold P.constructors. cbn [guard_block_skeleton ind_bodies].
  have map_concat (f : nat * nat * constructor_body -> nat * nat * constructor_body) xs :
    map f (concat xs) = concat (map (map f) xs).
  { induction xs; cbn; [reflexivity|]. now rw map_app IHxs. }
  rw map_concat mapi_map map_mapi. f_equal.
  apply mapi_ext. intros i component. cbn [guard_inductive_skeleton ind_ctors].
  now rw mapi_map map_mapi.
Qed.

Lemma make_ctor_context_skeleton kn u mib s uniform uniform' nonuniform nonuniform'
    preds preds' constructors previous fields fields' output :
  recursive_skeleton_context uniform = recursive_skeleton_context uniform' ->
  recursive_skeleton_context nonuniform = recursive_skeleton_context nonuniform' ->
  recursive_skeleton_context preds = recursive_skeleton_context preds' ->
  recursive_skeleton_context fields = recursive_skeleton_context fields' ->
  P.make_ctor_context kn u mib s uniform nonuniform preds constructors previous fields = Some output ->
  exists output', P.make_ctor_context kn u (guard_block_skeleton mib) s uniform' nonuniform'
    preds' (map (fun '(i, j, ctor) => (i, j, guard_constructor_skeleton ctor)) constructors) previous fields' =
    Some output' /\ recursive_skeleton_context output = recursive_skeleton_context output'.
Proof.
  intros uniform_eq nonuniform_eq pred_eq.
  induction constructors as [|[[i j] ctor] constructors ih] in previous, fields, fields' |- *.
  - intros field_eq [= <-]. now exists fields'.
  - intros field_eq. cbn [P.make_ctor_context map].
    have local_eq : recursive_skeleton_context (fields ++ preds ++ uniform) =
      recursive_skeleton_context (fields' ++ preds' ++ uniform').
    { now rw !recursive_skeleton_context_app field_eq pred_eq uniform_eq. }
    destruct (P.make_type_ctor kn u mib s i j ctor uniform nonuniform previous (fields ++ preds ++ uniform))
      as [ty|] eqn:generated; [|discriminate].
    destruct (make_type_ctor_skeleton _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ uniform_eq nonuniform_eq
      local_eq generated) as [ty' [generated' type_eq]].
    rw generated'. apply ih.
    rw !recursive_skeleton_context_cons field_eq.
    unfold map_decl_su. cbn [decl_type decl_body decl_sort decl_name option_map].
    now rw type_eq.
Qed.

Lemma mapi_success_projection {A B C D} (f : nat -> A -> option B) (g : nat -> A -> option C)
    (observe : B -> D) (observe' : C -> D) xs output :
  (forall i x y, nth_error xs i = Some x -> f i x = Some y ->
    exists y', g i x = Some y' /\ observe y = observe' y') ->
  map_option_out (mapi f xs) = Some output ->
  exists output', map_option_out (mapi g xs) = Some output' /\
    map observe output = map observe' output'.
Proof.
  induction xs as [|x xs ih] in f, g, output |- *.
  - intros _ [= <-]. now exists [].
  - intros same generated.
    rw mapi_cons in generated. cbn [map_option_out] in generated.
    destruct (f 0 x) as [y|] eqn:head; [|discriminate].
    destruct (map_option_out (mapi (fun i => f (S i)) xs)) as [tail|] eqn:rest; [|discriminate].
    injection generated as <-.
    destruct (same 0 x y eq_refl head) as [y' [head' head_eq]].
    have later i a b found made := same (S i) a b found made.
    destruct (ih (fun i => f (S i)) (fun i => g (S i)) tail later rest) as [tail' [rest' tail_eq]].
    rw mapi_cons. cbn [map_option_out]. rw head' rest'.
    exists (y' :: tail'). split; [reflexivity|]. cbn [map]. now rw head_eq tail_eq.
Qed.

Lemma recursive_skeleton_context_names ctx :
  map decl_name (recursive_skeleton_context ctx) = map decl_name ctx.
Proof. unfold recursive_skeleton_context, map_context_su. now rw map_map. Qed.

Lemma erased_context_of_names Γ Δ :
  map decl_name Γ = map decl_name Δ -> erased_context Γ = erased_context Δ.
Proof.
  unfold erased_context.
  rw -(map_map decl_name (fun name => vass name Sort.type0 (tSort Sort.type0)) Γ)
    -(map_map decl_name (fun name => vass name Sort.type0 (tSort Sort.type0)) Δ).
  now intros ->.
Qed.

Lemma predicate_cache_skeleton ind mib component :
  erased_context (ind_predicate_context ind mib component) =
  erased_context (ind_predicate_context ind (guard_block_skeleton mib) (guard_inductive_skeleton component)).
Proof.
  apply erased_context_of_names. unfold ind_predicate_context.
  cbn [map decl_name guard_inductive_skeleton guard_block_skeleton ind_name ind_indices ind_relevance ind_params].
  have names P F : map decl_name (expand_lets_ctx P F) = map decl_name F :=
    observer_expand_lets_context_names P F.
  now rw !names recursive_skeleton_context_names.
Qed.

Lemma branch_cache_skeleton ind mib ctor :
  erased_context (cstr_branch_context ind mib ctor) =
  erased_context (cstr_branch_context ind (guard_block_skeleton mib) (guard_constructor_skeleton ctor)).
Proof.
  apply erased_context_of_names. unfold cstr_branch_context.
  cbn [guard_block_skeleton guard_constructor_skeleton ind_params cstr_args].
  have names P F : map decl_name (expand_lets_ctx P F) = map decl_name F :=
    observer_expand_lets_context_names P F.
  now rw !names recursive_skeleton_context_names.
Qed.

Lemma indexed_context_same_skeleton Γ Δ :
  recursive_skeleton_context Γ = recursive_skeleton_context Δ ->
  All2 (fun '(i, d) '(j,d') => i = j ×
    map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton d =
    map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton d')
    (List.rev (mapi (fun i d => (i,d)) Γ))
    (List.rev (mapi (fun i d => (i,d)) Δ)).
Proof.
  intros same. apply All2_rev. apply All2_from_nth_error.
  - now rw !mapi_length (same_skeleton_context_length _ _ same).
  - intros i [j d] [k d'] bound first second.
    rw nth_error_mapi in first. rw nth_error_mapi in second.
    destruct (nth_error Γ i) as [source|] eqn:source_at; [|discriminate].
    destruct (nth_error Δ i) as [target|] eqn:target_at; [|discriminate].
    cbn [option_map] in first, second. injection first as <- <-. injection second as <- <-.
    split; [reflexivity|].
    have paired := f_equal (fun ctx => nth_error ctx i) same.
    unfold recursive_skeleton_context, map_context_su in paired.
    rw !nth_error_map source_at target_at in paired.
    exact (f_equal (option_get source) paired).
Qed.

Lemma constructor_offsets_skeleton mib i :
  fold_left (fun n b => n + #|b.(ind_ctors)|)
    (firstn i (guard_block_skeleton mib).(ind_bodies)) 0 =
  fold_left (fun n b => n + #|b.(ind_ctors)|) (firstn i mib.(ind_bodies)) 0.
Proof.
  cbn [guard_block_skeleton ind_bodies]. rw List.firstn_map.
  generalize 0 as count. induction (firstn i mib.(ind_bodies)) as [|component components ih];
    intro count; cbn [map fold_left guard_inductive_skeleton ind_ctors]; [reflexivity|].
  now rw length_map.
Qed.

Lemma make_case_skeleton kn u mib s i component uniform uniform' nonuniform nonuniform' nctors shared shared' Γ Γ' out :
  recursive_skeleton_context uniform = recursive_skeleton_context uniform' ->
  recursive_skeleton_context nonuniform = recursive_skeleton_context nonuniform' ->
  recursive_skeleton_context shared = recursive_skeleton_context shared' ->
  recursive_skeleton_context Γ = recursive_skeleton_context Γ' ->
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  exists out', P.make_case kn u (guard_block_skeleton mib) s i (guard_inductive_skeleton component)
    uniform' nonuniform' nctors shared' Γ' = Some out' /\
    annotation_skeleton out.(P.generated_value) = annotation_skeleton out'.(P.generated_value).
Proof.
  intros uniform_eq nonuniform_eq shared_eq ctx_eq.
  have indices_eq : recursive_skeleton_context (P.get_indices u component) =
    recursive_skeleton_context (P.get_indices u (guard_inductive_skeleton component)).
  { now rw get_indices_skeleton recursive_skeleton_context_idempotent. }
  unfold P.make_case. cbn beta zeta.
  set indices := P.get_indices u component.
  set indices' := P.get_indices u (guard_inductive_skeleton component).
  fold indices indices' in indices_eq |- *.
  rw constructor_offsets_skeleton.
  cbn [guard_block_skeleton ind_bodies ind_npars]. rw length_map.
  rw -(same_skeleton_context_length _ _ nonuniform_eq)
    -(same_skeleton_context_length _ _ indices_eq)
    -!(same_skeleton_context_arguments _ _ _ uniform_eq) -!(same_skeleton_context_arguments _ _ _ nonuniform_eq)
    -?(same_skeleton_context_arguments _ _ _ indices_eq).
  set ninds := #|mib.(ind_bodies)|.
  set nindices := #|indices|.
  set extra := ninds + nctors.
  set depth := #|nonuniform| + nindices + 1.
  set params := P.context_arguments uniform (extra + depth) ++ P.context_arguments nonuniform (S nindices).
  set pred_indices := lift_context (S nindices) 0 (lift_context extra #|nonuniform| indices).
  set pred_indices' := lift_context (S nindices) 0 (lift_context extra #|nonuniform| indices').
  have pred_indices_eq : recursive_skeleton_context pred_indices = recursive_skeleton_context pred_indices'.
  { unfold pred_indices, pred_indices'. now rw !skeleton_lift_context indices_eq. }
  rw -(same_skeleton_context_arguments _ _ _ pred_indices_eq).
  cbn [guard_inductive_skeleton ind_relevance ind_sort ind_ctors].
  set pred_head := vass (mkBindAnn nAnon component.(ind_relevance)) (subst_instance_sort u component.(ind_sort))
    (tInd (mkInd kn i) u (map (lift0 nindices) params ++ P.context_arguments pred_indices 0)).
  set pred_ctx := pred_head :: pred_indices.
  set pred_ctx' := pred_head :: pred_indices'.
  have pred_eq : recursive_skeleton_context (pred_ctx ++ Γ) = recursive_skeleton_context (pred_ctx' ++ Γ').
  { unfold pred_ctx, pred_ctx'. now rw !recursive_skeleton_context_app !recursive_skeleton_context_cons
      pred_indices_eq ctx_eq. }
  match goal with
  | |- context [P.make_pred (pred_ctx ++ Γ) ?pos ?pars ?inds (tRel 0)] =>
    destruct (P.make_pred (pred_ctx ++ Γ) pos pars inds (tRel 0)) as [ret|] eqn:pred_return
  end; [|discriminate].
  destruct (make_pred_same_skeleton _ _ _ _ _ _ _ _ _ _ pred_eq eq_refl eq_refl eq_refl pred_return)
    as [ret' [pred_return' return_eq]].
  rw pred_return'.
  rw mapi_map.
  match goal with
  | |- context [map_option_out (mapi ?build component.(ind_ctors))] =>
     set (source_branch := build)
  end.
  lazymatch goal with
  | |- _ -> exists _ : _, ?target = Some _ /\ _ =>
    lazymatch target with context [map_option_out (mapi ?build component.(ind_ctors))] =>
      set (target_branch := build)
    end
  end.
  set branch_skeleton := fun br : branch term =>
    {| bcontext := erased_context br.(bcontext); bbody := annotation_skeleton br.(bbody) |}.
  have branch_walk : forall j ctor br,
    nth_error component.(ind_ctors) j = Some ctor ->
    source_branch j ctor = Some br ->
    exists br', target_branch j ctor = Some br' /\ branch_skeleton br = branch_skeleton br'.
  { intros j ctor br selected generated. unfold source_branch in generated. unfold target_branch.
    rw get_args_skeleton. cbn [fst snd] in generated |- *.
    set args := (P.get_args u ctor).1 in generated |- *.
    set fields := lift_context (S nindices) 0 (lift_context extra #|nonuniform| args) in generated |- *.
    set (fields' := lift_context (S nindices) 0 (lift_context extra #|nonuniform| (recursive_skeleton_context args))).
    have fields_eq : recursive_skeleton_context fields = recursive_skeleton_context fields'.
    { unfold fields, fields'. now rw !skeleton_lift_context recursive_skeleton_context_idempotent. }
    rw -(same_skeleton_context_length _ _ fields_eq).
    have local_eq : recursive_skeleton_context (fields ++ Γ) = recursive_skeleton_context (fields' ++ Γ').
    { now rw !recursive_skeleton_context_app fields_eq ctx_eq. }
    destruct (P.compute_args_fix kn mib #|P.context_arguments uniform 0| (fields ++ Γ)
      (P.context_arguments shared (#|fields| + depth)) (#|fields| + depth + #|shared|) (List.rev (mapi (fun i d => (i,d)) fields))) as [values|] eqn:computed;
      [|discriminate generated].
    destruct (compute_args_fix_skeleton _ _ _ _ _ _ _ _ _ _ local_eq
      (indexed_context_same_skeleton _ _ fields_eq) computed) as [values' [computed' values_eq]].
    rw -(same_skeleton_context_arguments _ _ (#|fields| + depth) shared_eq)
      -(same_skeleton_context_length _ _ shared_eq) computed'.
    match type of generated with
    | context [P.apply_rel (fields ++ Γ) ?pos ?args] =>
      destruct (P.apply_rel (fields ++ Γ) pos args) as [result|] eqn:applied
    end; [|discriminate generated].
    have argv_eq : map annotation_skeleton (P.context_arguments nonuniform (#|fields| + S nindices) ++ values) =
      map annotation_skeleton (P.context_arguments nonuniform (#|fields| + S nindices) ++ values').
    { now rw !map_app values_eq. }
    destruct (apply_rel_same_skeleton _ _ _ _ _ _ local_eq argv_eq applied)
      as [result' [applied' result_eq]].
    rw -(same_skeleton_context_arguments _ _ (#|fields| + S nindices) nonuniform_eq) applied'.
    injection generated as <-.
    eexists. split; [reflexivity|]. unfold branch_skeleton.
    cbn [bcontext bbody]. now rw branch_cache_skeleton result_eq. }
  destruct (map_option_out (mapi source_branch component.(ind_ctors))) as [branches|] eqn:branches_at;
    [|discriminate].
  destruct (mapi_success_projection source_branch target_branch branch_skeleton branch_skeleton
    _ branches branch_walk branches_at) as [branches' [branches_at' branches_eq]].
  rw branches_at'.
  match goal with
  | |- context [P.make_pred Γ ?pos ?pars ?inds (tRel 0)] =>
    destruct (P.make_pred Γ pos pars inds (tRel 0)) as [result|] eqn:applied
  end; [|discriminate].
  destruct (make_pred_same_skeleton _ _ _ _ _ _ _ _ _ _ ctx_eq eq_refl eq_refl eq_refl applied)
    as [result' [applied' result_eq]].
  rw applied'. intros [= <-]. eexists. split; [reflexivity|].
  cbn [P.generated_value annotation_skeleton pcontext preturn pparams puinst pindices].
  fold branch_skeleton. now rw predicate_cache_skeleton return_eq branches_eq.
Qed.

Lemma return_type_skeleton_at types types' i ty :
  map (fun p : term * sort => annotation_skeleton p.1) types =
    map (fun p : term * sort => annotation_skeleton p.1) types' ->
  nth_error types i = Some ty ->
  exists ty', nth_error types' i = Some ty' /\
    annotation_skeleton ty.1 = annotation_skeleton ty'.1.
Proof.
  intros same found.
  have at_i := f_equal (fun types => nth_error types i) same.
  rw !nth_error_map found in at_i.
  destruct (nth_error types' i) eqn:found'; [|discriminate].
  exists p. split; [reflexivity|]. now injection at_i.
Qed.

Lemma generated_fix_context_skeleton s types types' :
  map (fun p : term * sort => annotation_skeleton p.1) types =
    map (fun p : term * sort => annotation_skeleton p.1) types' ->
  recursive_skeleton_context (generated_fix_context s types) =
    recursive_skeleton_context (generated_fix_context s types').
Proof.
  intro same. unfold generated_fix_context.
  rw !recursive_skeleton_context_rev. f_equal.
  unfold recursive_skeleton_context, map_context_su.
  rw !map_mapi. apply All2_eq. apply All2_from_nth_error.
  - rw !mapi_length.
    have bounds := f_equal (@List.length term) same. now rw !length_map in bounds.
  - intros i d d' bound first second.
    rw nth_error_mapi in first. rw nth_error_mapi in second.
    destruct (nth_error types i) as [source|] eqn:source_at; [|discriminate].
    cbn [option_map] in first. injection first as <-.
    destruct (return_type_skeleton_at types types' i source same source_at) as [target [target_at type_eq]].
    rw target_at in second. cbn [option_map] in second. injection second as <-.
    unfold map_decl_su. cbn [vass decl_type decl_body decl_sort decl_name option_map].
    now rw !skeleton_lift type_eq.
Qed.

Lemma gen_elim_block_skeleton mib kn u s defs :
  P.gen_elim_block mib kn u s = Some defs ->
  exists defs', P.gen_elim_block (guard_block_skeleton mib) kn u s = Some defs' /\
    map skeleton_def defs = map skeleton_def defs'.
Proof.
  unfold P.gen_elim_block. cbn [guard_block_skeleton ind_bodies].
  rw count_uniform_parameters_skeleton get_params_sep_skeleton.
  set n := count_uniform_parameters kn mib.
  destruct (P.get_params_sep n mib u) as [uniform nonuniform].
  cbn beta iota zeta.
  set uniform' := recursive_skeleton_context uniform.
  set nonuniform' := recursive_skeleton_context nonuniform.
  have up_eq : recursive_skeleton_context uniform = recursive_skeleton_context uniform'.
  { now unfold uniform'; rw recursive_skeleton_context_idempotent. }
  have nu_eq : recursive_skeleton_context nonuniform = recursive_skeleton_context nonuniform'.
  { now unfold nonuniform'; rw recursive_skeleton_context_idempotent. }
  set preds := P.make_pred_context kn u mib s uniform nonuniform.
  set preds' := P.make_pred_context kn u (guard_block_skeleton mib) s uniform' nonuniform'.
  have pred_eq := make_pred_context_skeleton kn u mib s uniform uniform' nonuniform nonuniform' up_eq nu_eq.
  fold preds preds' in pred_eq.
  rw constructors_skeleton.
  destruct (P.make_ctor_context kn u mib s uniform nonuniform preds (P.constructors mib) 0 [])
    as [methods|] eqn:ctors; [|discriminate].
  destruct (make_ctor_context_skeleton kn u mib s uniform uniform' nonuniform nonuniform'
    preds preds' (P.constructors mib) 0 [] [] methods up_eq nu_eq pred_eq eq_refl ctors) as [methods' [ctors' method_eq]].
  rw ctors'. cbn beta iota zeta.
  set shared := methods ++ preds ++ uniform.
  set shared' := methods' ++ preds' ++ uniform'.
  have shared_eq : recursive_skeleton_context shared = recursive_skeleton_context shared'.
  { unfold shared, shared'. now rw !recursive_skeleton_context_app method_eq pred_eq up_eq. }
  have method_count := same_skeleton_context_length _ _ method_eq.
  rw !length_map -method_count.
  set ninds := #|mib.(ind_bodies)|.
  set returns := fun j comp => P.make_return_type kn u j comp s uniform nonuniform ninds #|methods| shared.
  set returns' := fun j comp => P.make_return_type kn u j (guard_inductive_skeleton comp)
    s uniform' nonuniform' ninds #|methods| shared'.
  fold returns.
  destruct (map_option_out (mapi returns mib.(ind_bodies))) as [types|] eqn:generated_types;
    [|discriminate].
  rw (mapi_map (fun j comp => P.make_return_type kn u j comp s uniform' nonuniform' ninds #|methods| shared') _ guard_inductive_skeleton). fold returns'.
  have return_walk j comp ty :
    nth_error mib.(ind_bodies) j = Some comp -> returns j comp = Some ty ->
    exists ty', returns' j comp = Some ty' /\ annotation_skeleton ty.1 = annotation_skeleton ty'.1.
  { intros selected generated.
    exact (make_return_type_skeleton kn u j comp s uniform uniform' nonuniform nonuniform'
      ninds #|methods| shared shared' ty up_eq nu_eq shared_eq generated). }
  destruct (mapi_success_projection returns returns'
    (fun p => annotation_skeleton p.1) (fun p => annotation_skeleton p.1) _ types return_walk generated_types)
    as [types' [generated_types' type_eq]].
  rw generated_types'. cbn beta iota zeta.
  set full_types := map (fun ty => P.close_prods shared ty.2 ty.1) types.
  set full_types' := map (fun ty => P.close_prods shared' ty.2 ty.1) types'.
  have full_eq : map (fun p : term * sort => annotation_skeleton p.1) full_types =
      map (fun p : term * sort => annotation_skeleton p.1) full_types'.
  { apply nth_error_ext. intro j. rw !nth_error_map.
    unfold full_types, full_types'. try rw !nth_error_map.
    have at_j := f_equal (fun l => nth_error l j) type_eq.
    rw !nth_error_map in at_j.
    destruct (nth_error types j) as [[tj sj]|], (nth_error types' j) as [[tj' sj']|];
      cbn [option_map fst snd] in at_j |- *; try discriminate; try reflexivity.
    injection at_j as same_j. f_equal. apply close_prods_same_skeleton; assumption. }
  fold (generated_fix_context s full_types) (generated_fix_context s full_types').
  have fix_eq := generated_fix_context_skeleton s _ _ full_eq.
  set lifted := lift_context ninds 0 shared.
  set lifted' := lift_context ninds 0 shared'.
  have lifted_eq : recursive_skeleton_context lifted = recursive_skeleton_context lifted'.
  { unfold lifted, lifted'. now rw !skeleton_lift_context shared_eq. }
  have shared_count : context_assumptions shared = context_assumptions shared'.
  { now rw -(context_assumptions_skeleton shared) -(context_assumptions_skeleton shared') shared_eq. }
  set branches := fun j comp =>
    let* ty := nth_error full_types j in
    let ctx := lift_context ninds #|shared| (P.make_return_context kn u j comp uniform nonuniform (ninds + #|methods|)) in
    let* value := P.make_case kn u mib s j comp uniform nonuniform #|methods|
      lifted (ctx ++ lifted ++ generated_fix_context s full_types) in
    Some {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
      dtype := ty.1; dsort := ty.2; dbody := (P.close_lambdas lifted (P.close_lambdas ctx value)).(P.generated_value);
      rarg := context_assumptions shared + ((mib.(ind_npars) - n) + #|P.context_arguments comp.(ind_indices) 0|) |}.
  set branches' := fun j comp =>
    let* ty := nth_error full_types' j in
    let ctx := lift_context ninds #|shared'| (P.make_return_context kn u j (guard_inductive_skeleton comp) uniform' nonuniform' (ninds + #|methods|)) in
    let* value := P.make_case kn u (guard_block_skeleton mib) s j (guard_inductive_skeleton comp) uniform' nonuniform' #|methods|
      lifted' (ctx ++ lifted' ++ generated_fix_context s full_types') in
    Some {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
      dtype := ty.1; dsort := ty.2; dbody := (P.close_lambdas lifted' (P.close_lambdas ctx value)).(P.generated_value);
      rarg := context_assumptions shared' + ((mib.(ind_npars) - n) + #|P.context_arguments (recursive_skeleton_context comp.(ind_indices)) 0|) |}.
  cbn [guard_inductive_skeleton ind_indices guard_block_skeleton ind_npars].
  rw mapi_map. fold branches branches'.
  destruct (map_option_out (mapi branches mib.(ind_bodies))) as [open_defs|] eqn:defined;
    [|discriminate].
  have branch_walk j comp d :
    nth_error mib.(ind_bodies) j = Some comp -> branches j comp = Some d ->
    exists d', branches' j comp = Some d' /\ skeleton_def d = skeleton_def d'.
  { intros selected. unfold branches, branches'.
    destruct (nth_error full_types j) as [ty|] eqn:found; [|discriminate].
    destruct (return_type_skeleton_at _ _ _ _ full_eq found) as [ty' [found' same_type]].
    rw found'. cbn beta iota zeta.
    set ctx := lift_context ninds #|shared| (P.make_return_context kn u j comp uniform nonuniform (ninds + #|methods|)).
    set ctx' := lift_context ninds #|shared'| (P.make_return_context kn u j (guard_inductive_skeleton comp) uniform' nonuniform'
      (ninds + #|methods|)).
    have returned := make_return_context_skeleton kn u j comp uniform uniform' nonuniform nonuniform'
      (ninds + #|methods|) up_eq nu_eq.
    have local_eq : recursive_skeleton_context ctx = recursive_skeleton_context ctx'.
    { unfold ctx, ctx'. now rw !skeleton_lift_context returned (same_skeleton_context_length _ _ shared_eq). }
    have inner_eq : recursive_skeleton_context (ctx ++ lifted ++ generated_fix_context s full_types) =
      recursive_skeleton_context (ctx' ++ lifted' ++ generated_fix_context s full_types').
    { now rw !recursive_skeleton_context_app local_eq lifted_eq fix_eq. }
    destruct (P.make_case kn u mib s j comp uniform nonuniform #|methods|
      lifted (ctx ++ lifted ++ generated_fix_context s full_types)) as [out|] eqn:case_at; [|discriminate].
    destruct (make_case_skeleton _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ up_eq nu_eq lifted_eq inner_eq case_at)
      as [out' [case_at' same_case]].
    rw case_at'. intros [= <-]. eexists. split; [reflexivity|].
    unfold skeleton_def, map_def_su. cbn [dtype dbody dname dsort rarg P.close_lambdas P.generated_value].
    rw same_type context_arguments_skeleton shared_count. f_equal.
    apply close_lambdas_same_skeleton; [exact lifted_eq|].
    now apply close_lambdas_same_skeleton. }
  destruct (mapi_success_projection branches branches' skeleton_def skeleton_def _ open_defs branch_walk defined)
    as [open_defs' [defined' defs_eq]].
  rw defined'. intros [= <-]. now exists open_defs'.
Qed.

Theorem gen_elim_term_skeleton mib ind u s defs :
  P.gen_elim_term mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
  exists defs', P.gen_elim_term (guard_block_skeleton mib) ind u s = Some (tFix defs' ind.(inductive_ind)) /\
    map skeleton_def defs = map skeleton_def defs'.
Proof.
  unfold P.gen_elim_term. cbn [guard_block_skeleton ind_bodies].
  rw nth_error_map. destruct (nth_error _ _) as [component|]; [|discriminate].
  destruct (P.gen_elim_block mib _ _ _) as [block|] eqn:built; [|discriminate].
  intros [= <-]. destruct (gen_elim_block_skeleton _ _ _ _ _ built) as [canonical [-> same]].
  now exists canonical.
Qed.
End Regeneration.

Module Scoping.
Import PCUICEliminators.

(** Applying a nonrecursive field preserves the available variables in the
    field value and its resulting type. *)
Lemma apply_source_type_scoped p ty s head values args out :
  apply_source_type ty s head values args = Some out ->
  on_free_vars (shiftnP #|values| p) ty ->
  forallb (on_free_vars p) values -> forallb (on_free_vars p) args ->
  on_free_vars p head ->
  on_free_vars p out.(generated_value) /\ on_free_vars p out.(generated_type).
Proof.
  revert ty s head values args out. fix ih 1.
  intros ty s head values args out applied scoped values_free args_free head_free.
  have instantiated := on_free_vars_subst _ _ _ values_free scoped.
  destruct ty; cbn [apply_source_type] in applied; try solve [
    destruct args; [injection applied as <-; exact (conj head_free instantiated)|discriminate applied] ].
  - destruct args as [|arg remaining]; [discriminate applied|].
    cbn [subst0 subst on_free_vars] in instantiated.
    cbn [forallb] in args_free. move/andP: args_free => [arg_free args_free].
    move/andP: instantiated => [domain codomain].
    eapply ih; [exact applied| | |exact args_free|].
    + cbn [on_free_vars] in scoped. move/andP: scoped => [_ codomain_scope].
      rw shiftnP_add in codomain_scope. exact codomain_scope.
    + now rw /= arg_free values_free.
    + cbn [on_free_vars]. now rw head_free arg_free domain codomain.
  - cbn [subst0 subst on_free_vars] in instantiated.
    move/and4P: instantiated => [bound _ _ _].
    eapply ih; [exact applied| | |exact args_free|exact head_free].
    + cbn [on_free_vars] in scoped. move/and4P: scoped => [_ _ body_scope _].
      rw shiftnP_add in body_scope. exact body_scope.
    + now rw /= bound values_free.
Qed.

Lemma apply_telescope_scoped p telescope result s head values args out :
  apply_telescope telescope result s head values args = Some out ->
  on_free_vars (shiftnP #|values| p)
    (it_mkProd_or_LetIn (List.rev telescope) s result) ->
  forallb (on_free_vars p) values -> forallb (on_free_vars p) args ->
  on_free_vars p head ->
  on_free_vars p out.(generated_value) /\ on_free_vars p out.(generated_type).
Proof.
  induction telescope as [|[na [value|] A sd] telescope ih]
    in head, values, args, out |- *; intros applied scoped values_free args_free head_free.
  - destruct args; cbn [apply_telescope] in applied; [|discriminate].
    injection applied as <-. split; [exact head_free|].
    exact (on_free_vars_subst _ _ _ values_free scoped).
  - cbn [apply_telescope] in applied.
    rw /= it_mkProd_or_LetIn_app in scoped.
    cbn [it_mkProd_or_LetIn mkProd_or_LetIn on_free_vars] in scoped.
    move/and4P: scoped => [value_scope _ body_scope _].
    eapply ih; [exact applied| | |exact args_free|exact head_free].
    + rw shiftnP_add in body_scope. exact body_scope.
    + cbn [forallb]. now rw (on_free_vars_subst _ _ _ values_free value_scope) values_free.
  - destruct args as [|arg remaining]; cbn [apply_telescope] in applied; [discriminate|].
    set rest := it_mkProd_or_LetIn (List.rev telescope) s result.
    rw /= it_mkProd_or_LetIn_app in scoped.
    cbn [it_mkProd_or_LetIn mkProd_or_LetIn on_free_vars] in scoped.
    have unshifted := on_free_vars_subst _ _ _ values_free scoped.
    move/andP: scoped => [_ body_scope].
    cbn [forallb] in args_free. move/andP: args_free => [arg_free args_free].
    eapply ih; [exact applied| | |exact args_free|].
    + rw shiftnP_add in body_scope. exact body_scope.
    + now rw /= arg_free values_free.
    + change (is_true (on_free_vars p (tApp na sd (it_sort_of_prod (List.rev telescope) s)
        (subst0 values A) (subst values 1 rest) head arg))).
      change (is_true (on_free_vars p (subst0 values (tProd na sd
        (it_sort_of_prod (List.rev telescope) s) A rest)))) in unshifted.
      move/andP: unshifted => [domain codomain].
      cbn [on_free_vars]. apply/and4P. now constructor.
Qed.

Lemma decompose_prod_decls_scoped p ty s ctx result r :
  decompose_prod_decls ty s = (ctx, result, r) ->
  on_free_vars p ty ->
  on_free_vars p (it_mkProd_or_LetIn ctx r result).
Proof.
  induction ty using term_forall_list_ind in p,s,ctx,result,r |- *; cbn [decompose_prod_decls];
    try solve [intros [= <- <- <-]; exact id].
  - destruct (decompose_prod_decls ty2 sB) as [[remaining codomain] rs] eqn:decomposed.
    intros [= <- <- <-]. cbn [on_free_vars].
    move/andP => [domain codomain_scoped].
    rw it_mkProd_or_LetIn_app.
    change (is_true (on_free_vars p ty1 &&
      on_free_vars (shiftnP 1 p) (it_mkProd_or_LetIn remaining rs codomain))).
    apply/andP. split; [exact domain|].
    exact (IHty2 _ _ _ _ _ decomposed codomain_scoped).
  - destruct (decompose_prod_decls ty3 s) as [[remaining codomain] rs] eqn:decomposed.
    intros [= <- <- <-]. cbn [on_free_vars].
    move/and4P => [bound domain codomain_scoped _].
    rw it_mkProd_or_LetIn_app.
    change (is_true [&& on_free_vars p ty1, on_free_vars p ty2,
      on_free_vars (shiftnP 1 p) (it_mkProd_or_LetIn remaining rs codomain) & true]).
    apply/and4P. constructor; try assumption; [|reflexivity].
    exact (IHty3 _ _ _ _ _ decomposed codomain_scoped).
Qed.

Lemma apply_rel_scoped (p : nat -> bool) Γ position declaration args out :
  nth_error Γ position = Some declaration ->
  p position ->
  on_free_vars p (lift0 (S position) declaration.(decl_type)) ->
  forallb (on_free_vars p) args ->
  apply_rel Γ position args = Some out ->
  on_free_vars p out.(generated_value) /\ on_free_vars p out.(generated_type).
Proof.
  intros found head type args_free. unfold apply_rel. rw found. cbn.
  destruct (decompose_prod_decls (lift0 (S position) declaration.(decl_type))
    declaration.(decl_sort)) as [[ctx result] rs] eqn:decomposition.
  intro generated.
  eapply apply_telescope_scoped; [exact generated| |reflexivity|exact args_free|exact head].
  rw /= List.rev_involutive shiftnP0.
  exact (decompose_prod_decls_scoped _ _ _ _ _ _ decomposition type).
Qed.

Lemma decompose_prod_decls_closed n t s ctx result r :
  P.decompose_prod_decls t s = (ctx, result, r) ->
  closedn n t -> closedn_ctx n ctx × closedn (n + #|ctx|) result.
Proof.
  intros view cl_type. rw closedP_on_free_vars in cl_type.
  have scoped := decompose_prod_decls_scoped _ _ _ _ _ _ view cl_type.
  rw -closedP_on_free_vars closedn_it_mkProd_or_LetIn in scoped.
  now move/andP: scoped => [cl_ctx cl_result].
Qed.

Lemma closed_context_dtype_lookup (Γ : context) n i (d : context_decl) :
  closedn_ctx n Γ -> nth_error Γ i = Some d -> closedn (n + #|Γ|) (lift0 (S i) d.(decl_type)).
Proof.
  intros closed at_i.
  pose proof (Computation.MethodArguments.SourceInstantiation.closed_context_field_type n Γ i d closed at_i)
    as closed_type.
  pose proof (closedn_lift (S i) _ 0 _ closed_type) as lifted.
  unfold lift0.
  replace (n + #|Γ|) with ((#|Γ| - S i + n) + S i) by (pose proof (nth_error_Some_length at_i); lia).
  exact lifted.
Qed.

Local Lemma closed_args_scoped n args :
  forallb (closedn n) args -> forallb (on_free_vars (closedP n xpredT)) args.
Proof.
  induction args as [|arg args ih]; cbn [forallb]; [exact id|].
  move/andP=> [head tail]. apply/andP. split; [now rw -closedP_on_free_vars|now apply ih].
Qed.

Lemma apply_rel_closed Γ position args out :
  closedn_ctx 0 Γ ->
  forallb (closedn #|Γ|) args ->
  P.apply_rel Γ position args = Some out ->
  closedn #|Γ| out.(P.generated_value) × closedn #|Γ| out.(P.generated_type).
Proof.
  intros cl_ctx cl_args applied.
  destruct (nth_error Γ position) as [d|] eqn:found;
    [|unfold P.apply_rel in applied; now rw found in applied].
  pose proof (closed_context_dtype_lookup _ 0 _ _ cl_ctx found) as cl_type.
  cbn [Nat.add] in cl_type. rw closedP_on_free_vars in cl_type.
  have scoped_pos : closedP #|Γ| xpredT position.
  { unfold closedP. now rw (proj2 (Nat.ltb_lt _ _) (nth_error_Some_length found)). }
  destruct (apply_rel_scoped _ _ _ _ _ _ found scoped_pos cl_type (closed_args_scoped _ _ cl_args) applied)
    as [hv ht].
  split; now rw closedP_on_free_vars.
Qed.

Lemma apply_source_rel_closed Γ position args out :
  closedn_ctx 0 Γ ->
  forallb (closedn #|Γ|) args ->
  P.apply_source_rel Γ position args = Some out ->
  closedn #|Γ| out.(P.generated_value) × closedn #|Γ| out.(P.generated_type).
Proof.
  intros cl_ctx cl_args applied. unfold P.apply_source_rel in applied.
  destruct (nth_error Γ position) as [d|] eqn:found; [|discriminate].
  have cl_type := closed_context_dtype_lookup _ 0 _ _ cl_ctx found.
  cbn [Nat.add] in cl_type. rw closedP_on_free_vars in cl_type.
  have scoped_pos : closedP #|Γ| xpredT position.
  { unfold closedP. now rw (proj2 (Nat.ltb_lt _ _) (nth_error_Some_length found)). }
  destruct (apply_source_type_scoped (closedP #|Γ| xpredT) _ _ _ [] _ _ applied
    ltac:(now rw shiftnP0) eq_refl (closed_args_scoped _ _ cl_args) scoped_pos) as [hv ht].
  split; now rw closedP_on_free_vars.
Qed.

Lemma context_arguments_closed_at Γ depth n :
  #|Γ| + depth <= n -> forallb (closedn n) (P.context_arguments Γ depth).
Proof. intro bound. rw context_arguments_extended. apply closedn_to_extended_list_k_up. lia. Qed.

Lemma close_lambdas_value_closed (Γ Δ : context) body :
  closedn_ctx #|Γ| Δ ->
  closedn (#|Γ| + #|Δ|) body.(P.generated_type) ->
  closedn (#|Γ| + #|Δ|) body.(P.generated_value) ->
  closedn #|Γ| (P.close_lambdas Δ body).(P.generated_value).
Proof. exact (closedn_it_mkLambda_or_LetIn Γ Δ _ _ _). Qed.

Lemma make_ind_closed kn u component uniform nonuniform indices extra :
  closedn (#|uniform| + extra + #|nonuniform| + #|indices|)
    (P.make_ind kn u component uniform nonuniform indices extra).
Proof.
  cbn [P.make_ind closedn]. rewrite !forallb_app.
  apply/andP; split; [apply context_arguments_closed_at; lia|].
  apply/andP; split; apply context_arguments_closed_at; lia.
Qed.

Lemma make_return_context_closed kn u component idecl uniform nonuniform extra :
  closedn_ctx #|uniform| nonuniform ->
  closedn_ctx (#|uniform| + #|nonuniform|) (P.get_indices u idecl) ->
  closedn_ctx (#|uniform| + extra) (P.make_return_context kn u component idecl uniform nonuniform extra).
Proof.
  intros cl_nu cl_i.
  unfold P.make_return_context. rw closedn_ctx_cons.
  apply/andP; split.
  - change (closedn_ctx (#|uniform| + extra)
      (lift_context extra 0 nonuniform ,,, lift_context extra #|nonuniform| (P.get_indices u idecl))).
    rw closedn_ctx_app (lift_context_length _ _ _). apply/andP; split.
    + replace (#|uniform| + extra) with (extra + #|uniform|) by lia.
      now apply closedn_ctx_lift.
    + replace (#|uniform| + extra + #|nonuniform|) with (extra + (#|uniform| + #|nonuniform|)) by lia.
      now apply closedn_ctx_lift.
  - change (closedn (#|uniform| + extra + #|lift_context extra #|nonuniform| (P.get_indices u idecl) ++ lift_context extra 0 nonuniform|) (P.make_ind kn u component uniform nonuniform (P.get_indices u idecl) extra)).
    rw length_app !(lift_context_length _ _ _).
    replace (#|uniform| + extra + (#|P.get_indices u idecl| + #|nonuniform|))
      with (#|uniform| + extra + #|nonuniform| + #|P.get_indices u idecl|) by lia.
    apply make_ind_closed.
Qed.

Lemma make_pred_context_closed kn u mib s uniform nonuniform :
  closedn_ctx #|uniform| nonuniform ->
  All (fun idecl => closedn_ctx (#|uniform| + #|nonuniform|) (P.get_indices u idecl)) mib.(ind_bodies) ->
  closedn_ctx #|uniform| (P.make_pred_context kn u mib s uniform nonuniform).
Proof.
  intros cl_nu cl_indices.
  apply closedn_ctx_spec. unfold P.make_pred_context.
  rw List.rev_involutive. apply forall_nth_error_Alli.
  intros i d d_at. rw nth_error_mapi in d_at.
  destruct (nth_error mib.(ind_bodies) i) as [idecl|] eqn:idecl_at; [|discriminate].
  cbn [option_map] in d_at. injection d_at as <-.
  have cl_ix := All_nth_error _ _ _ _ _ cl_indices idecl_at.
  pose proof (make_return_context_closed kn u i idecl uniform nonuniform i cl_nu cl_ix) as closed.
  unfold P.make_type_pred, P.close_prods in *.
  unfold closed_decl, test_decl. cbn [vass decl_body decl_type option_default fst andb].
  rw closedn_it_mkProd_or_LetIn andb_true_r.
  unfold P.make_return_context in closed.
  rw !closedn_ctx_cons in closed |- *.
  exact closed.
Qed.

Lemma make_pred_closed Γ position params indices value result :
  closedn_ctx 0 Γ ->
  forallb (closedn #|Γ|) params -> forallb (closedn #|Γ|) indices ->
  closedn #|Γ| value ->
  P.make_pred Γ position params indices value = Some result ->
  closedn #|Γ| result.(P.generated_value) × closedn #|Γ| result.(P.generated_type).
Proof.
  intros cl_ctx cl_params cl_indices cl_value generated.
  eapply apply_rel_closed; [exact cl_ctx| |exact generated].
  now rw !forallb_app /= cl_params cl_indices cl_value.
Qed.

Lemma make_return_type_closed kn u pos idecl s uniform nonuniform ninds nctors outer ret :
  closedn_ctx 0 outer ->
  #|outer| = #|uniform| + (ninds + nctors) ->
  closedn_ctx #|uniform| nonuniform ->
  closedn_ctx (#|uniform| + #|nonuniform|) (P.get_indices u idecl) ->
  P.make_return_type kn u pos idecl s uniform nonuniform ninds nctors outer = Some ret ->
  closedn #|outer| ret.1.
Proof.
  intros outer_closed outer_size nu_closed indices_closed made.
  set indices := P.get_indices u idecl.
  set ctx := P.make_return_context kn u pos idecl uniform nonuniform (ninds + nctors).
  have ctx_closed := make_return_context_closed kn u pos idecl uniform nonuniform (ninds + nctors) nu_closed indices_closed.
  fold ctx in ctx_closed. rw -outer_size in ctx_closed.
  have local_closed : closedn_ctx 0 (ctx ++ outer).
  { change (closedn_ctx 0 (outer ,,, ctx)). now rw closedn_ctx_app Nat.add_0_l outer_closed ctx_closed. }
  unfold P.make_return_type in made. fold indices ctx in made.
  destruct (P.make_pred (ctx ++ outer) (#|nonuniform| + #|indices| + 1 + nctors + (ninds - S pos))
    (P.context_arguments nonuniform (S #|indices|)) (P.context_arguments indices 1) (tRel 0)) as [result|] eqn:applied;
    [|discriminate].
  cbn beta iota zeta in made. injection made as <-.
  have local_size : #|ctx ++ outer| = S (#|indices| + #|nonuniform|) + #|outer|.
  { unfold ctx. now rw length_app make_return_context_length. }
  have cl_nu : forallb (closedn #|ctx ++ outer|) (P.context_arguments nonuniform (S #|indices|)).
  { apply context_arguments_closed_at. rw local_size. lia. }
  have cl_i : forallb (closedn #|ctx ++ outer|) (P.context_arguments indices 1).
  { apply context_arguments_closed_at. rw local_size. lia. }
  have cl_node : closedn #|ctx ++ outer| (tRel 0).
  { cbn [closedn]. apply Nat.ltb_lt. rw local_size. lia. }
  destruct (make_pred_closed _ _ _ _ _ _ local_closed cl_nu cl_i cl_node applied) as [cl_result _].
  cbn [P.close_prods fst]. rw closedn_it_mkProd_or_LetIn ctx_closed /=.
  now rw (Nat.add_comm #|outer| #|ctx|) -length_app.
Qed.

Lemma make_rec_call_proof_closed kn mib n Γ shared_args offset pos ty sd proof :
  closedn_ctx 0 Γ ->
  forallb (closedn #|Γ|) shared_args ->
  closedn #|Γ| ty ->
  P.make_rec_call_proof kn mib n Γ shared_args offset pos ty sd = Some (Some proof) ->
  closedn #|Γ| proof.
Proof.
  intros cl_ctx cl_shared cl_ty made.
  unfold P.make_rec_call_proof in made.
  destruct (P.decompose_prod_decls ty sd) as [[locals result] r] eqn:view.
  destruct result; try discriminate.
  match type of made with
  | context [if ?test then _ else _] => destruct test eqn:own; [|discriminate]
  end.
  match type of made with
  | context [nth_error ?bodies ?i] => destruct (nth_error bodies i); [|discriminate]
  end.
  destruct (decompose_prod_decls_closed _ _ _ _ _ _ view cl_ty) as [cl_locals cl_result].
  have local_ctx : closedn_ctx 0 (locals ++ Γ).
  { change (closedn_ctx 0 (Γ ,,, locals)). now rw closedn_ctx_app Nat.add_0_l cl_ctx cl_locals. }
  match type of made with
  | context [P.apply_source_rel ?ctx ?i ?args] =>
    destruct (P.apply_source_rel ctx i args) as [value|] eqn:generated_value; [|discriminate]
  end.
  have local_args : forallb (closedn #|locals ++ Γ|) (P.context_arguments locals 0).
  { apply context_arguments_closed_at. rw length_app. lia. }
  destruct (apply_source_rel_closed _ _ _ _ local_ctx local_args generated_value) as [cl_value _].
  match type of made with
  | context [P.apply_rel ?ctx ?i ?args] =>
    destruct (P.apply_rel ctx i args) as [call|] eqn:generated_call; [|discriminate]
  end.
  cbn beta iota zeta in made. injection made as <-.
  have cl_args : forallb (closedn #|locals ++ Γ|) (skipn n args ++ [value.(P.generated_value)]).
  { rw forallb_app /= cl_value !andb_true_r. apply forallb_skipn.
    rw length_app Nat.add_comm. exact cl_result. }
  have cl_all : forallb (closedn #|locals ++ Γ|)
    (map (lift0 #|locals|) shared_args ++ skipn n args ++ [value.(P.generated_value)]).
  { rw forallb_app cl_args andb_true_r. apply forallb_forall. intros t present.
    apply in_map_iff in present as [arg [<- found]].
    rw length_app Nat.add_comm. apply closedn_lift.
    exact ((proj1 (forallb_forall _ _) cl_shared) arg found). }
  destruct (apply_rel_closed _ _ _ _ local_ctx cl_all generated_call) as [cl_body cl_ret].
  apply close_lambdas_value_closed; [exact cl_locals| |]; now rw Nat.add_comm -length_app.
Qed.

Lemma compute_args_fix_closed kn mib n Γ shared_args offset fields values :
  closedn_ctx 0 Γ ->
  forallb (closedn #|Γ|) shared_args ->
  All (fun (entry : nat * context_decl) => nth_error Γ entry.1 = Some entry.2) fields ->
  P.compute_args_fix kn mib n Γ shared_args offset fields = Some values ->
  forallb (closedn #|Γ|) values.
Proof.
  intros cl_ctx cl_shared fields_at. induction fields_at as [|[pos d] fields found fields_at ih] in values |- *;
    cbn [P.compute_args_fix fst snd].
  - intros [= <-]. reflexivity.
  - destruct (P.compute_args_fix kn mib n Γ shared_args offset fields) as [rest|] eqn:rest_at; [|discriminate].
    cbn [fst snd] in found. specialize (ih rest eq_refl).
    destruct d.(decl_body); [intros [= <-]; exact ih|].
    destruct (P.make_rec_call_proof kn mib n Γ shared_args offset pos (lift0 (S pos) d.(decl_type)) d.(decl_sort))
      as [[ih_arg|]|] eqn:made; [| |discriminate].
    all: intros [= <-]; cbn [forallb closedn]; rw (proj2 (Nat.ltb_lt _ _) (nth_error_Some_length found)) ih.
    + now rw (make_rec_call_proof_closed _ _ _ _ _ _ _ _ _ _ cl_ctx cl_shared
        (closed_context_dtype_lookup _ 0 _ _ cl_ctx found) made).
    + reflexivity.
Qed.

Local Lemma closedn_lambda_telescope n ctx C s t :
  closedn_ctx n ctx -> closedn (n + #|ctx|) C -> closedn (n + #|ctx|) t ->
  closedn n (it_mkLambda_or_LetIn ctx C s t).
Proof.
  pose proof (closedn_it_mkLambda_or_LetIn
    (repeat (vass (mkBindAnn nAnon Relevant) Sort.type0 (tSort Sort.type0)) n) ctx C s t) as close.
  now rw repeat_length in close.
Qed.

Lemma make_rec_call_hyp_closed kn mib s n Γ offset pos ty sd hyp :
  closedn_ctx 0 Γ ->
  closedn #|Γ| ty ->
  P.make_rec_call_hyp kn mib s n Γ offset pos ty sd = Some (Some hyp) ->
  closedn #|Γ| hyp.1.
Proof.
  intros cl_ctx cl_ty made.
  unfold P.make_rec_call_hyp in made.
  destruct (P.decompose_prod_decls ty sd) as [[locals result] r] eqn:view.
  destruct result; try discriminate.
  match type of made with
  | context [if ?test then _ else _] => destruct test eqn:own; [|discriminate]
  end.
  match type of made with
  | context [nth_error ?bodies ?i] => destruct (nth_error bodies i); [|discriminate]
  end.
  destruct (decompose_prod_decls_closed _ _ _ _ _ _ view cl_ty) as [cl_locals cl_result].
  have local_ctx : closedn_ctx 0 (locals ++ Γ).
  { change (closedn_ctx 0 (Γ ,,, locals)). now rw closedn_ctx_app Nat.add_0_l cl_ctx cl_locals. }
  match type of made with
  | context [P.apply_source_rel ?ctx ?i ?args] =>
    destruct (P.apply_source_rel ctx i args) as [value|] eqn:generated_value; [|discriminate]
  end.
  have local_args : forallb (closedn #|locals ++ Γ|) (P.context_arguments locals 0).
  { apply context_arguments_closed_at. rw length_app. lia. }
  destruct (apply_source_rel_closed _ _ _ _ local_ctx local_args generated_value) as [cl_value _].
  match type of made with
  | context [P.make_pred ?ctx ?i ?params ?indices ?value] =>
    destruct (P.make_pred ctx i params indices value) as [call|] eqn:generated_call;
      [|discriminate]
  end.
  cbn beta iota zeta in made. injection made as <-.
  have cl_args : forallb (closedn #|locals ++ Γ|) args.
  { rw length_app Nat.add_comm. exact cl_result. }
  have cl_initial : forallb (closedn #|locals ++ Γ|) (firstn mib.(ind_npars) args).
  { apply forallb_Forall, Forall_firstn, forallb_Forall. exact cl_args. }
  destruct (make_pred_closed _ _ _ _ _ _ local_ctx
    (forallb_skipn _ _ _ cl_initial) (forallb_skipn _ _ _ cl_args)
    cl_value generated_call) as [cl_body _].
  cbn [P.close_prods fst]. now rw closedn_it_mkProd_or_LetIn cl_locals /= Nat.add_comm -length_app.
Qed.

Lemma relocate_fields_closed positions ctx_depth base t :
  closedn (base + #|positions|) t ->
  Forall (fun i => i < ctx_depth) positions ->
  closedn (base + ctx_depth) (P.relocate_fields positions ctx_depth t).
Proof.
  intros cl_t bound. unfold P.relocate_fields.
  apply closedn_subst0.
  - apply forallb_Forall. apply Forall_map.
    eapply Forall_impl; [exact bound|]. intros i inside. change (i < ctx_depth) in inside. cbn [closedn]. apply Nat.ltb_lt. lia.
  - rw length_map. replace (base + ctx_depth + #|positions|) with (base + #|positions| + ctx_depth) by lia.
    now apply closedn_lift.
Qed.

Lemma make_args_and_rec_calls_closed kn mib s nuniform offset base args
    ctx positions fields vars :
  closedn_ctx 0 base -> closedn_ctx #|base| ctx ->
  Alli (fun n d => closed_decl n d) (#|base| + #|positions|) args ->
  Forall (fun i => i < #|ctx|) positions ->
  P.make_args_and_rec_calls kn mib s nuniform offset base args ctx positions = Some (fields, vars) ->
  closedn_ctx #|base| fields × Forall (fun i => i < #|fields|) vars × #|vars| = #|positions| + #|args|.
Proof.
  induction args as [|d args ih] in ctx,positions,fields,vars |- *.
  - intros _ cl_ctx _ positions_valid [= <- <-].
    split; [exact cl_ctx|]. split; [exact positions_valid|now rw Nat.add_0_r].
  - intros cl_base cl_ctx cl_args positions_valid made.
    inversion cl_args as [|a as' decl_closed rest_closed]; subst.
    rw make_args_and_rec_calls_cons in made. cbn zeta in made.
    set (arg := map_decl (P.relocate_fields positions #|ctx|) d) in *.
    have cl_arg : closed_decl (#|base| + #|ctx|) arg.
    { destruct d as [na [value|] A sd]; unfold arg,closed_decl,test_decl in *; cbn in *.
      - destruct (andb_prop _ _ decl_closed) as [cl_v cl_A]. apply/andP; split; now apply relocate_fields_closed.
      - now apply relocate_fields_closed. }
    have next_ctx : closedn_ctx #|base| (arg :: ctx) by now rw closedn_ctx_cons cl_ctx cl_arg.
    have next_positions : Forall (fun i => i < #|arg :: ctx|) (0 :: map S positions).
    { constructor; [cbn [length]; lia|]. apply Forall_map, (Forall_impl positions_valid).
      cbn [length]. lia. }
    assert (step : forall extra positions',
      closedn_ctx #|base| extra ->
      #|positions'| = S #|positions| ->
      Forall (fun i => i < #|extra|) positions' ->
      P.make_args_and_rec_calls kn mib s nuniform offset base args extra positions' = Some (fields, vars) ->
      closedn_ctx #|base| fields × Forall (fun i => i < #|fields|) vars × #|vars| = #|positions| + #|d :: args|).
    { intros extra positions' cl_extra count positions'_valid generated.
      have cl_rest : Alli (fun n d => closed_decl n d) (#|base| + #|positions'|) args.
      { now rw count Nat.add_succ_r. }
      destruct (ih _ _ _ _ cl_base cl_extra cl_rest positions'_valid generated) as [cl_fields [bound length_vars]].
      split; [exact cl_fields|]. split; [exact bound|]. cbn [length]. lia. }
    destruct arg.(decl_body) eqn:body_at.
    + refine (step (arg :: ctx) (0 :: map S positions) next_ctx _ next_positions made); cbn [length]; now rw length_map.
    + destruct (P.make_rec_call_hyp kn mib s nuniform (arg :: ctx ++ base)
        (offset + S #|ctx|) 0 (lift0 1 arg.(decl_type)) arg.(decl_sort)) as [[hyp|]|] eqn:made_hyp;
        [|refine (step (arg :: ctx) (0 :: map S positions) next_ctx _ next_positions made); cbn [length]; now rw length_map|discriminate].
      have cl_hyp_context : closedn_ctx 0 (arg :: ctx ++ base).
      { change (closedn_ctx 0 (base ,,, (arg :: ctx))). now rw closedn_ctx_app Nat.add_0_l cl_base next_ctx. }
      have cl_hyp_ty : closedn #|arg :: ctx ++ base| (lift0 1 arg.(decl_type)).
      { apply (closed_context_dtype_lookup (arg :: ctx ++ base) 0 0 arg cl_hyp_context eq_refl). }
      have cl_hyp := make_rec_call_hyp_closed _ _ _ _ _ _ _ _ _ _ cl_hyp_context cl_hyp_ty made_hyp.
      refine (step (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 :: arg :: ctx)
        (map S (0 :: map S positions)) _ _ _ made).
      * rw closedn_ctx_cons next_ctx. change (closedn (#|base| + #|arg :: ctx|) hyp.1).
        now rw (Nat.add_comm #|base| #|arg :: ctx|) -length_app.
      * rw length_map. cbn [length]. now rw length_map.
      * apply Forall_map, (Forall_impl next_positions). cbn [length]. lia.
Qed.

Lemma make_type_ctor_closed kn u mib s i j ctor uniform nonuniform previous outer ty :
  let raw := (P.get_args u ctor).1 in
  let indices := (P.get_args u ctor).2 in
  let extra := #|mib.(ind_bodies)| + previous in
  closedn_ctx 0 outer -> #|outer| = #|uniform| + extra ->
  closedn_ctx #|uniform| nonuniform ->
  closedn_ctx (#|uniform| + #|nonuniform|) raw ->
  forallb (closedn (#|uniform| + #|nonuniform| + #|raw|)) indices ->
  P.make_type_ctor kn u mib s i j ctor uniform nonuniform previous outer = Some ty ->
  closedn #|outer| ty.1.
Proof.
  intros raw indices extra cl_outer outer_size cl_nonuniform cl_raw cl_indices made.
  set nonuniform' := lift_context extra 0 nonuniform.
  set base := nonuniform' ++ outer.
  set fields' := lift_context extra #|nonuniform| raw.
  have cl_nu : closedn_ctx #|outer| nonuniform'.
  { unfold nonuniform'. rw outer_size Nat.add_comm. now apply closedn_ctx_lift. }
  have cl_base : closedn_ctx 0 base.
  { change (closedn_ctx 0 (outer ,,, nonuniform')). now rw closedn_ctx_app Nat.add_0_l cl_outer cl_nu. }
  have base_size : #|base| = #|uniform| + extra + #|nonuniform|.
  { unfold base, nonuniform'. rw length_app (lift_context_length _ _ _) outer_size. lia. }
  have cl_fields' : closedn_ctx #|base| fields'.
  { unfold fields'. rw base_size. replace (#|uniform| + extra + #|nonuniform|)
      with (extra + (#|uniform| + #|nonuniform|)) by lia. now apply closedn_ctx_lift. }
  unfold P.make_type_ctor in made. cbn [P.get_args fst snd] in made. fold raw indices extra nonuniform' base fields' in made.
  match type of made with
  | context [P.make_args_and_rec_calls ?kn ?mib ?s ?n ?ofs ?base ?args ?ctx ?start_positions] =>
    destruct (P.make_args_and_rec_calls kn mib s n ofs base args ctx start_positions) as [[fields positions]|]
      eqn:fields_made; [|discriminate]
  end.
  have cl_fields_list := (fst (closedn_ctx_spec _ _) cl_fields').
  destruct (make_args_and_rec_calls_closed _ _ _ _ _ _ _ [] [] _ _ cl_base eq_refl
    ltac:(cbn [length]; rw Nat.add_0_r; exact cl_fields_list) (Forall_nil _) fields_made) as [cl_fields [bounded positions_count]].
  cbn [length] in positions_count. rw List.length_rev (lift_context_length _ _ _) in positions_count.
  set depth := #|fields|.
  set params := P.context_arguments uniform (depth + #|nonuniform| + extra) ++ P.context_arguments nonuniform depth.
  set values := List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end) (combine raw positions)).
  set node := tConstruct (mkInd kn i) j u (params ++ values).
  set result_indices := map (fun t => P.relocate_fields positions depth (lift extra (#|raw| + #|nonuniform|) t)) indices.
  fold depth params values node result_indices in made.
  match type of made with
  | context [P.make_pred ?ctx ?pos ?args ?indices ?value] =>
    destruct (P.make_pred ctx pos args indices value) as [result|] eqn:pred_made; [|discriminate]
  end.
  cbn beta iota zeta in made. injection made as <-.
  have cl_local : closedn_ctx 0 (fields ++ base).
  { change (closedn_ctx 0 (base ,,, fields)). now rw closedn_ctx_app Nat.add_0_l cl_base cl_fields. }
  have local_size : #|fields ++ base| = #|base| + depth.
  { rw length_app. unfold depth. lia. }
  have cl_nonuniform_args : forallb (closedn #|fields ++ base|) (P.context_arguments nonuniform depth).
  { apply context_arguments_closed_at. rw local_size base_size. lia. }
  have cl_result_indices : forallb (closedn #|fields ++ base|) result_indices.
  { unfold result_indices. rw local_size. apply forallb_Forall, Forall_map.
    eapply Forall_impl; [apply forallb_Forall; exact cl_indices|].
    intros term cl_term. apply relocate_fields_closed; [|exact bounded].
    rw positions_count base_size Nat.add_0_l.
    replace (#|uniform| + extra + #|nonuniform| + #|raw|)
      with (#|uniform| + #|nonuniform| + #|raw| + extra) by lia.
    exact (closedn_lift extra (#|uniform| + #|nonuniform| + #|raw|) (#|raw| + #|nonuniform|) term cl_term). }
  have cl_node : closedn #|fields ++ base| node.
  { unfold node, params. cbn [closedn]. rw !forallb_app cl_nonuniform_args andb_true_r.
    apply/andP; split.
    - apply context_arguments_closed_at. rw local_size base_size. lia.
    - unfold values. rw forallb_rev. apply forallb_Forall, Forall_flat_map.
      apply Forall_forall. intros [d pos] found. cbn.
      destruct d.(decl_body); [constructor|]. constructor; [|constructor].
      cbn [closedn]. apply Nat.ltb_lt.
      have position_in := in_combine_r _ _ _ _ found.
      apply Forall_forall with (x := pos) in bounded; [|exact position_in].
      rw local_size. unfold depth. lia. }
  destruct (make_pred_closed _ _ _ _ _ _ cl_local cl_nonuniform_args cl_result_indices cl_node pred_made)
    as [cl_result _].
  cbn [P.close_prods fst]. rw closedn_it_mkProd_or_LetIn length_app.
  change (closedn_ctx #|outer| (nonuniform' ,,, fields) &&
    closedn (#|outer| + (#|fields| + #|nonuniform'|)) result.(P.generated_value) = true).
  rw closedn_ctx_app cl_nu /=.
  replace (#|outer| + #|nonuniform'|) with #|base| by (unfold base; rw length_app; lia).
  rw cl_fields.
  replace (#|outer| + (#|fields| + #|nonuniform'|)) with (#|base| + depth)
    by (unfold base, depth; rw length_app; lia).
  rw -local_size. exact cl_result.
Qed.

Lemma make_ctor_context_closed kn u mib s uniform nonuniform preds constructors previous ctx methods :
  #|preds| = #|mib.(ind_bodies)| ->
  #|ctx| = previous ->
  closedn_ctx 0 (ctx ++ preds ++ uniform) ->
  closedn_ctx #|uniform| nonuniform ->
  All (fun (entry : nat * nat * constructor_body) =>
    closedn_ctx (#|uniform| + #|nonuniform|) (P.get_args u entry.2).1 ×
    forallb (closedn (#|uniform| + #|nonuniform| + #|(P.get_args u entry.2).1|)) (P.get_args u entry.2).2)
    constructors ->
  P.make_ctor_context kn u mib s uniform nonuniform preds constructors previous ctx = Some methods ->
  closedn_ctx 0 (methods ++ preds ++ uniform) × #|methods| = previous + #|constructors|.
Proof.
  intros preds_count ctx_count cl_ctx cl_nu cl_ctors.
  induction cl_ctors as [|[[i j] ctor] constructors [cl_raw cl_indices] cl_remaining ih] in previous, ctx, ctx_count, cl_ctx |- *.
  - intros [= <-]. split; [exact cl_ctx|now rw Nat.add_0_r].
  - cbn [P.make_ctor_context].
    destruct (P.make_type_ctor kn u mib s i j ctor uniform nonuniform previous
      (ctx ++ preds ++ uniform)) as [ty|] eqn:made; [|discriminate].
    intro next.
    have outer_size : #|ctx ++ preds ++ uniform| = #|uniform| + (#|mib.(ind_bodies)| + previous).
    { rw !length_app preds_count ctx_count. lia. }
    have cl_ty := make_type_ctor_closed kn u mib s i j ctor uniform nonuniform previous _ _
      cl_ctx outer_size cl_nu cl_raw cl_indices made.
    set (declaration := vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1) in *.
    have cl_next : closedn_ctx 0 ((declaration :: ctx) ++ preds ++ uniform).
    { change (closedn_ctx 0 (declaration :: (ctx ++ preds ++ uniform))).
      now rw closedn_ctx_cons Nat.add_0_l cl_ctx. }
    destruct (ih (S previous) (declaration :: ctx)
      ltac:(now cbn [length]; rw ctx_count) cl_next next) as [cl_methods count].
    split; [exact cl_methods|]. cbn [length]. lia.
Qed.
Lemma make_case_closed kn u mib s i idecl uniform nonuniform nctors shared Γ out :
  let indices := P.get_indices u idecl in
  let extra := #|mib.(ind_bodies)| + nctors in
  let nparams := context_assumptions (nonuniform ++ uniform) in
  closedn_ctx 0 Γ ->
  #|uniform| + extra + #|nonuniform| + #|indices| + 1 <= #|Γ| ->
  #|shared| + #|nonuniform| + #|indices| + 1 <= #|Γ| ->
  closedn_ctx (#|uniform| + #|nonuniform|) indices ->
  closedn_ctx nparams (ind_predicate_context (mkInd kn i) mib idecl) ->
  All (fun ctor =>
    closedn_ctx (#|uniform| + #|nonuniform|) (P.get_args u ctor).1 ×
    closedn_ctx nparams (cstr_branch_context (mkInd kn i) mib ctor)) idecl.(ind_ctors) ->
  P.make_case kn u mib s i idecl uniform nonuniform nctors shared Γ = Some out ->
  closedn #|Γ| out.(P.generated_value) × closedn #|Γ| out.(P.generated_type).
Proof.
  intros indices extra nparams cl_ctx ctx_count shared_bound cl_indices cl_pred_cache cl_ctors made.
  set nindices := #|indices|.
  set local_depth := #|nonuniform| + nindices + 1.
  set params := P.context_arguments uniform (extra + local_depth) ++
    P.context_arguments nonuniform (S nindices).
  set pred_indices := lift_context (S nindices) 0 (lift_context extra #|nonuniform| indices).
  set pred_ctx := vass (mkBindAnn nAnon idecl.(ind_relevance)) (subst_instance_sort u idecl.(ind_sort))
    (tInd (mkInd kn i) u (map (lift0 nindices) params ++ P.context_arguments pred_indices 0)) :: pred_indices.
  unfold P.make_case in made.
  fold indices extra nindices local_depth params pred_indices pred_ctx in made.
  match type of made with
  | context [P.make_pred (pred_ctx ++ Γ) ?pos ?nups ?indices ?value] =>
    destruct (P.make_pred (pred_ctx ++ Γ) pos nups indices value) as [presult|] eqn:predicate_made;
      [|discriminate]
  end.
  match type of made with
  | context [map_option_out (mapi ?build idecl.(ind_ctors))] =>
    destruct (map_option_out (mapi build idecl.(ind_ctors))) as [branches|] eqn:branches_made;
      [|discriminate]
  end.
  match type of made with
  | context [P.make_pred Γ ?pos ?nups ?indices ?value] =>
    destruct (P.make_pred Γ pos nups indices value) as [result|] eqn:result_made;
      [|discriminate]
  end.
  cbn beta iota zeta in made. injection made as <-.
  have cl_params : forallb (closedn #|Γ|) params.
  { unfold params. rw forallb_app. apply/andP; split; apply context_arguments_closed_at.
    all: unfold local_depth,nindices; lia. }
  have params_count : #|params| = nparams.
  { unfold params, nparams. rw length_app !context_arguments_length context_assumptions_app. lia. }
  have cl_pred_indices : closedn_ctx #|Γ| pred_indices.
  { unfold pred_indices. eapply closedn_ctx_upwards; [|exact ctx_count].
    replace (#|uniform| + extra + #|nonuniform| + #|indices| + 1)
      with (S nindices + (extra + (#|uniform| + #|nonuniform|))) by (unfold nindices; lia).
    now apply closedn_ctx_lift, closedn_ctx_lift. }
  have pred_indices_count : #|pred_indices| = nindices.
  { unfold pred_indices. now rw !(lift_context_length _ _ _). }
  have cl_pred_ctx : closedn_ctx #|Γ| pred_ctx.
  { unfold pred_ctx. rw closedn_ctx_cons cl_pred_indices.
    change (is_true (forallb (closedn (#|Γ| + #|pred_indices|))
      (map (lift0 nindices) params ++ P.context_arguments pred_indices 0))).
    rw forallb_app. apply/andP; split.
    - rw pred_indices_count. apply forallb_forall. intros t member.
      apply in_map_iff in member as [arg [<- found]].
      apply closedn_lift. exact ((proj1 (forallb_forall _ _) cl_params) arg found).
    - apply context_arguments_closed_at. lia. }
  have cl_pred_local : closedn_ctx 0 (pred_ctx ++ Γ).
  { change (closedn_ctx 0 (Γ ,,, pred_ctx)). now rw closedn_ctx_app Nat.add_0_l cl_ctx cl_pred_ctx. }
  have pred_ctx_count : #|pred_ctx ++ Γ| = S nindices + #|Γ|.
  { unfold pred_ctx. rw length_app /= pred_indices_count. reflexivity. }
  have cl_pred_params : forallb (closedn #|pred_ctx ++ Γ|)
    (P.context_arguments nonuniform (S nindices + S nindices)).
  { apply context_arguments_closed_at. rw pred_ctx_count. unfold nindices. lia. }
  have cl_pred_args : forallb (closedn #|pred_ctx ++ Γ|) (P.context_arguments indices 1).
  { apply context_arguments_closed_at. rw pred_ctx_count. unfold nindices. lia. }
  have cl_pred_value : closedn #|pred_ctx ++ Γ| (tRel 0).
  { cbn [closedn]. apply Nat.ltb_lt. rw pred_ctx_count. lia. }
  have pred_result := (make_pred_closed _ _ _ _ _ _ cl_pred_local
    cl_pred_params cl_pred_args cl_pred_value predicate_made).1.
  have cl_indices_args : forallb (closedn #|Γ|) (P.context_arguments indices 1).
  { apply context_arguments_closed_at. lia. }
  have cl_scrutinee : closedn #|Γ| (tRel 0).
  { cbn [closedn]. apply Nat.ltb_lt. lia. }
  have cl_result_params : forallb (closedn #|Γ|) (P.context_arguments nonuniform (S nindices)).
  { apply context_arguments_closed_at. unfold nindices. lia. }
  split; [|exact (make_pred_closed _ _ _ _ _ _
    cl_ctx cl_result_params cl_indices_args cl_scrutinee result_made).1].
  change (is_true
    ((true && forallb (closedn #|Γ|) params &&
        forallb (closedn #|Γ|) (P.context_arguments indices 1) &&
        closedn_ctx #|params| (ind_predicate_context (mkInd kn i) mib idecl) &&
        closedn (#|ind_predicate_context (mkInd kn i) mib idecl| + #|Γ|) presult.(P.generated_value))
      && closedn #|Γ| (tRel 0) &&
      forallb (fun br => closedn_ctx #|params| br.(bcontext) &&
        closedn (#|br.(bcontext)| + #|Γ|) br.(bbody)) branches)).
  have depth_matches : #|ind_predicate_context (mkInd kn i) mib idecl| + #|Γ| =
      #|pred_ctx ++ Γ|.
  { rw ind_predicate_context_length pred_ctx_count. unfold nindices, indices, P.get_indices.
    now rw subst_instance_length. }
  rw cl_params cl_indices_args params_count cl_pred_cache cl_scrutinee depth_matches pred_result.
  cbn [andb].
  apply All_forallb, forall_nth_error_All. intros j br selected.
  destruct (nth_map_option_out _ _ _ _ _ branches_made selected) as [ctor [ctor_at generated]].
  destruct (All_nth_error _ _ _ _ _ cl_ctors ctor_at) as [cl_raw cl_cache].
  set fields := lift_context (S nindices) 0 (lift_context extra #|nonuniform| (P.get_args u ctor).1).
  cbn beta iota zeta in generated. fold fields in generated.
  match type of generated with
  | context [P.compute_args_fix ?kn ?mib ?n ?ctx ?sh ?ofs ?entries] =>
    destruct (P.compute_args_fix kn mib n ctx sh ofs entries) as [values|] eqn:values_made;
      [|discriminate]
  end.
  match type of generated with
  | context [P.apply_rel ?ctx ?pos ?args] =>
    destruct (P.apply_rel ctx pos args) as [method|] eqn:method_made;
      [|discriminate]
  end.
  cbn beta iota zeta in generated. injection generated as <-.
  have cl_fields : closedn_ctx #|Γ| fields.
  { unfold fields. eapply closedn_ctx_upwards; [|exact ctx_count].
    replace (#|uniform| + extra + #|nonuniform| + #|indices| + 1)
      with (S nindices + (extra + (#|uniform| + #|nonuniform|))) by (unfold nindices; lia).
    now apply closedn_ctx_lift, closedn_ctx_lift. }
  have cl_branch : closedn_ctx 0 (fields ++ Γ).
  { change (closedn_ctx 0 (Γ ,,, fields)). now rw closedn_ctx_app Nat.add_0_l cl_ctx cl_fields. }
  have fields_at : All (fun (entry : nat * context_decl) =>
      nth_error (fields ++ Γ) entry.1 = Some entry.2)
      (List.rev (mapi (fun pos d => (pos,d)) fields)).
  { apply All_rev, forall_nth_error_All. intros pos [q d] entry.
    rw nth_error_mapi in entry.
    destruct (nth_error fields pos) as [decl|] eqn:found; [|discriminate].
    cbn [option_map] in entry. injection entry as <- <-.
    apply nth_error_app_left. exact found. }
  have cl_shared : forallb (closedn #|fields ++ Γ|) (P.context_arguments shared (#|fields| + local_depth)).
  { apply context_arguments_closed_at. rw length_app. unfold local_depth,nindices. lia. }
  have cl_values := compute_args_fix_closed _ _ _ _ _ _ _ _ cl_branch cl_shared fields_at values_made.
  change (is_true (closedn_ctx nparams (cstr_branch_context (mkInd kn i) mib ctor) &&
    closedn (#|cstr_branch_context (mkInd kn i) mib ctor| + #|Γ|) method.(P.generated_value))).
  rw cl_cache. cbn [andb].
  have cl_args : forallb (closedn #|fields ++ Γ|)
    (P.context_arguments nonuniform (#|fields| + S nindices) ++ values).
  { rw forallb_app cl_values andb_true_r. apply context_arguments_closed_at.
    rw length_app. unfold nindices. lia. }
  destruct (apply_rel_closed _ _ _ _ cl_branch cl_args method_made) as [cl_method _].
  rw cstr_branch_context_length.
  assert (same_size : #|fields| = #|ctor.(cstr_args)|).
  { unfold fields. rw !(lift_context_length _ _ _). apply subst_instance_length. }
  now rw -same_size -length_app.
Qed.
Section GeneratedClosed.
Context {cf : checker_flags} {gc : GuardChecker}.
Local Existing Instance syntactic_positivity_criterion.

Lemma direct_eliminator_layout_scoped (Σ : global_env_ext) mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body) :
  let outer := body_outer ind.(inductive_mind) u mib s
    (layout_uniform _ _ _ _ _ _ layout) (layout_nonuniform _ _ _ _ _ _ layout) (layout_ctors _ _ _ _ _ _ layout) in
  let defs := layout_defs _ _ _ _ _ _ layout in
  wf Σ ->
  declared_minductive Σ ind.(inductive_mind) mib ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
  closedn_ctx 0 outer ×
  All (fun d => closedn 0 d.(dtype) × closedn #|defs| d.(dbody)) defs.
Proof.
  cbn zeta.
  intros wfΣ declared formed.
  destruct layout as [ic ic_at uniform nonuniform divided methods methods_made types types_made defs defs_made result
      result_at result_made type_shape body_shape].
  cbn [layout_uniform layout_nonuniform layout_ctors layout_defs].
  set (kn := ind.(inductive_mind)) in *.
  set nparams := context_assumptions (nonuniform ++ uniform).
  have partition := get_params_sep_partition _ _ _ _ _ divided.
  have params_count : #|mib.(ind_params)| = #|uniform| + #|nonuniform|.
  { apply (f_equal (@length context_decl)) in partition. rw subst_instance_length length_app in partition. lia. }
  have nparams_eq : nparams = mib.(ind_npars).
  { unfold nparams. rw -partition context_assumptions_subst_instance. exact (onNpars formed). }
  have cl_block := declared_minductive_closed (Σ:=Σ.1) (wfΣ := wfΣ) declared.
  move/andP: cl_block => [cl_params _].
  have cl_u_nu : closedn_ctx 0 (nonuniform ++ uniform).
  { rw -partition closedn_subst_instance_context. exact cl_params. }
  change (closedn_ctx 0 (uniform ,,, nonuniform) = true) in cl_u_nu.
  rw closedn_ctx_app Nat.add_0_l in cl_u_nu.
  move/andP: cl_u_nu => [cl_uniform cl_nonuniform].
  have cl_idecl_indices : forall i idecl, nth_error mib.(ind_bodies) i = Some idecl ->
      closedn_ctx (#|uniform| + #|nonuniform|) (P.get_indices u idecl).
  { intros i idecl at_i.
    have cl_idecl := declared_inductive_closed (Σ:=Σ.1) (wfΣ := wfΣ) (mind := mkInd kn i) (conj declared at_i).
    unfold closed_inductive_body in cl_idecl. repeat rewrite andb_and in cl_idecl.
    destruct cl_idecl as [[[_ cl_indices] _] _].
    unfold P.get_indices. now rw closedn_subst_instance_context -params_count. }
  set (preds := P.make_pred_context kn u mib s uniform nonuniform) in *.
  have preds_count : #|preds| = #|mib.(ind_bodies)| by unfold preds; rw make_pred_context_length.
  have cl_preds : closedn_ctx #|uniform| preds.
  { apply make_pred_context_closed; [exact cl_nonuniform|].
    now apply forall_nth_error_All. }
  have cl_motive_ctx : closedn_ctx 0 ([] ++ preds ++ uniform).
  { change (closedn_ctx 0 (uniform ,,, preds)). now rw closedn_ctx_app Nat.add_0_l cl_uniform cl_preds. }
  have cl_ctors : All (fun (entry : nat * nat * constructor_body) =>
    closedn_ctx (#|uniform| + #|nonuniform|) (P.get_args u entry.2).1 ×
    forallb (closedn (#|uniform| + #|nonuniform| + #|(P.get_args u entry.2).1|)) (P.get_args u entry.2).2)
    (P.constructors mib).
  { apply forall_nth_error_All. intros j [[i c] ctor] ctor_at.
    destruct (constructors_member mib i c ctor (nth_error_In _ _ ctor_at)) as [idecl [idecl_at ctor_at']].
    have ctor_decl : declared_constructor Σ.1 (mkInd kn i, c) mib idecl ctor.
    { exact (conj (conj declared idecl_at) ctor_at'). }
    split.
    - cbn [snd P.get_args fst]. rw closedn_subst_instance_context -params_count.
      exact (declared_constructor_closed_args (wfΣ := wfΣ) ctor_decl).
    - cbn [snd P.get_args fst]. rw -params_count subst_instance_length.
      pose proof (declared_constructor_closed_indices (wfΣ := wfΣ) ctor_decl) as cl_indices.
      rw forallb_map. erewrite forallb_ext; [exact cl_indices|].
      intro t. apply closedn_subst_instance. }
  destruct (make_ctor_context_closed kn u mib s uniform nonuniform preds _ 0 [] methods
    preds_count eq_refl cl_motive_ctx cl_nonuniform cl_ctors methods_made) as [cl_outer methods_count].
  set (outer := GenerationLayout.body_outer kn u mib s uniform nonuniform methods) in *.
  fold outer in cl_outer.
  have outer_size : #|outer| = #|uniform| + (#|mib.(ind_bodies)| + #|methods|).
  { unfold outer, GenerationLayout.body_outer. fold preds.
    rw !length_app preds_count. lia. }
  have type_count := GenerationLayout.return_types_length _ _ _ _ _ _ _ _ types_made.
  have def_count := GenerationLayout.definitions_length _ _ _ _ _ _ _ _ _ defs_made.
  have cl_types : All (fun ty => closedn #|outer| ty.1) types.
  { apply forall_nth_error_All. intros i ret ret_at.
    unfold GenerationLayout.body_return_types in types_made.
    destruct (nth_map_option_out _ _ _ _ _ types_made ret_at) as [idecl [idecl_at generated]].
    exact (make_return_type_closed _ _ _ _ _ _ _ _ _ _ _ cl_outer outer_size cl_nonuniform
      (cl_idecl_indices _ _ idecl_at) generated). }
  set full_types := map (fun ty => P.close_prods outer ty.2 ty.1) types.
  have cl_full_types : All (fun ty => closedn 0 ty.1) full_types.
  { unfold full_types. apply All_map. eapply All_impl; [exact cl_types|].
    intros [t r] cl_t. cbn [P.close_prods fst snd] in *. now rw closedn_it_mkProd_or_LetIn cl_outer. }
  set functions := generated_fix_context s full_types.
  have functions_count : #|functions| = #|mib.(ind_bodies)|.
  { unfold functions, generated_fix_context, full_types. now rw List.length_rev mapi_length length_map. }
  have cl_functions : closedn_ctx 0 functions.
  { apply closedn_ctx_spec. unfold functions, generated_fix_context. rw List.rev_involutive.
    apply forall_nth_error_Alli. intros i d d_at. rw nth_error_mapi in d_at.
    destruct (nth_error full_types i) as [ret|] eqn:found; [|discriminate].
    cbn [option_map] in d_at. injection d_at as <-.
    exact (closedn_lift i 0 0 _ (All_nth_error _ _ _ _ _ cl_full_types found)). }
  set shared := lift_context #|mib.(ind_bodies)| 0 outer.
  have cl_shared : closedn_ctx #|functions| shared.
  { rw functions_count. unfold shared. have lifted := closedn_ctx_lift #|mib.(ind_bodies)| 0 0 _ cl_outer. now rw Nat.add_0_r in lifted. }
  have cl_base : closedn_ctx 0 (shared ++ functions).
  { change (closedn_ctx 0 (functions ,,, shared)). now rw closedn_ctx_app Nat.add_0_l cl_functions cl_shared. }
  have shared_size : #|shared| = #|outer| by apply lift_context_length.
  split; [exact cl_outer|].
  apply forall_nth_error_All. intros i d def_at.
  unfold GenerationLayout.body_definitions in defs_made.
  fold outer shared full_types in defs_made.
  destruct (nth_map_option_out _ _ _ _ _ defs_made def_at) as [idecl [idecl_at made]].
  cbn beta zeta in made. fold outer shared full_types functions in made.
  destruct (nth_error full_types i) as [ret|] eqn:ret_at; [|discriminate].
  set ctx := body_component_context kn u mib s uniform nonuniform methods i idecl in made.
  destruct (P.make_case kn u mib s i idecl uniform nonuniform #|methods| shared
    (ctx ++ shared ++ functions)) as [out|] eqn:out_made; [|discriminate].
  injection made as <-. split; [exact (All_nth_error _ _ _ _ _ cl_full_types ret_at)|].
  have indices_closed := cl_idecl_indices _ _ idecl_at.
  have cl_ctx : closedn_ctx #|shared ++ functions| ctx.
  { unfold ctx, body_component_context. rw length_app shared_size functions_count Nat.add_comm.
    apply closedn_ctx_lift. rw outer_size. now apply make_return_context_closed. }
  have cl_local : closedn_ctx 0 (ctx ++ shared ++ functions).
  { change (closedn_ctx 0 ((shared ++ functions) ,,, ctx)). now rw closedn_ctx_app Nat.add_0_l cl_base cl_ctx. }
    have cl_case_pred : closedn_ctx nparams (ind_predicate_context (mkInd kn i) mib idecl).
    { unfold nparams. rw -partition context_assumptions_subst_instance.
      eapply closed_ind_predicate_context; [exact (conj declared idecl_at)|].
      exact (declared_minductive_closed (Σ:=Σ.1) (wfΣ := wfΣ) declared). }
    have cl_case_ctors : All (fun ctor =>
      closedn_ctx (#|uniform| + #|nonuniform|) (P.get_args u ctor).1 ×
      closedn_ctx nparams (cstr_branch_context (mkInd kn i) mib ctor)) idecl.(ind_ctors).
    { apply forall_nth_error_All. intros c ctor ctor_at.
      have ctor_decl : declared_constructor Σ.1 (mkInd kn i, c) mib idecl ctor.
      { exact (conj (conj declared idecl_at) ctor_at). }
      split.
      - cbn [P.get_args fst]. rw closedn_subst_instance_context -params_count.
        exact (declared_constructor_closed_args (wfΣ := wfΣ) ctor_decl).
      - rw nparams_eq. exact (closed_cstr_branch_context_npars (Σ := Σ) (wfΣ := wfΣ) ctor_decl). }
  have local_size : #|ctx ++ shared ++ functions| =
    #|ctx| + #|outer| + #|mib.(ind_bodies)|.
  { rw (length_app ctx (shared ++ functions)) (length_app shared functions) shared_size functions_count. lia. }
  destruct (make_case_closed kn u mib s i idecl uniform nonuniform #|methods| shared
    (ctx ++ shared ++ functions) out cl_local) as [cl_value cl_type].
  - rw local_size outer_size. unfold ctx, body_component_context. rw lift_context_length make_return_context_length. lia.
  - rw local_size shared_size. unfold ctx, body_component_context. rw lift_context_length make_return_context_length. lia.
  - exact indices_closed.
  - exact cl_case_pred.
  - exact cl_case_ctors.
  - exact out_made.
  - change (closedn #|defs| (P.close_lambdas shared (P.close_lambdas ctx out)).(P.generated_value)).
    change (closedn #|defs| (it_mkLambda_or_LetIn shared
      (it_type_of_lambda_or_LetIn ctx (out.(P.generated_type),out.(P.generated_sort))).1
      (it_type_of_lambda_or_LetIn ctx (out.(P.generated_type),out.(P.generated_sort))).2
      (it_mkLambda_or_LetIn ctx out.(P.generated_type) out.(P.generated_sort) out.(P.generated_value)))).
    rw -it_mkLambda_or_LetIn_app. replace (#|defs|) with (#|functions|) by lia.
    apply (closedn_lambda_telescope _ (ctx ++ shared)).
    + change (closedn_ctx #|functions| (shared ,,, ctx)). rw closedn_ctx_app cl_shared.
      now rw Nat.add_comm -length_app.
    + replace (#|functions| + #|ctx ++ shared|) with #|ctx ++ shared ++ functions| by (rw !length_app; lia).
      exact cl_type.
    + replace (#|functions| + #|ctx ++ shared|) with #|ctx ++ shared ++ functions| by (rw !length_app; lia).
      exact cl_value.
Qed.
End GeneratedClosed.

Lemma erased_context_closed n ctx : closedn_ctx n (erased_context ctx).
Proof.
  induction ctx as [|d ctx ih]; [reflexivity|].
  cbn [erased_context map]. rw closedn_ctx_cons ih. reflexivity.
Qed.

Lemma annotation_skeleton_closed n t :
  closedn n t -> closedn n (annotation_skeleton t).
Proof.
  induction t using term_forall_list_ind in n |- *; cbn [closedn annotation_skeleton];
    try solve [intros cl; exact cl|intros _; reflexivity].
  all: try solve [rw !andb_and; intuition eauto].
  all: try solve [rw forallb_map; intros cl; apply All_forallb; apply forallb_All in cl; solve_all].
  - destruct X as [parameters [indices [ctx result]]].
    set p' := {| puinst := p.(puinst); psort := Sort.type0;
      pparams := map annotation_skeleton p.(pparams);
      pindices := map annotation_skeleton p.(pindices);
      pcontext := erased_context p.(pcontext);
      preturn := annotation_skeleton p.(preturn) |}.
    set brs' := map (fun b => {| bcontext := erased_context b.(bcontext);
      bbody := annotation_skeleton b.(bbody) |}) l.
    change (test_predicate_k (fun _ => true) closedn n p && closedn n t && test_branches_k p closedn n l ->
      test_predicate_k (fun _ => true) closedn n p' && closedn n (annotation_skeleton t) &&
      test_branches_k p' closedn n brs').
    move/andP => [/andP [cp ct] cb].
    apply/andP. split.
    + apply/andP. split; [|exact (IHt _ ct)].
      unfold test_predicate_k in cp |- *.
      move/andP: cp => [/andP [/andP [/andP [_ cl_params] cl_indices] _] cl_result].
      cbn [p' pcontext pparams pindices preturn]. rw erased_context_closed length_map.
      apply/andP. split; [|exact (result _ cl_result)].
      apply/andP. split; [|reflexivity].
      apply/andP. split.
      * apply All_forallb. apply forallb_All in cl_params.
        unfold p'. cbn [pparams]. solve_all.
      * apply All_forallb. apply forallb_All in cl_indices.
        unfold p'. cbn [pindices]. solve_all.
    + unfold test_branches_k in cb |- *. apply forallb_All in cb.
      unfold brs'. apply All_forallb. solve_all.
      unfold test_branch_k in *. cbn [p' pparams bcontext bbody] in *.
      rw length_map erased_context_closed /erased_context length_map /=.
      move/andP: b => [_ cl_body]. eauto.
  - rw length_map ?forallb_map.
    intros cl. apply All_forallb. apply forallb_All in cl. solve_all.
    unfold test_def, map_def_su in *. cbn [dtype dbody] in *.
    match goal with H : is_true (_ && _) |- _ => move/andP: H => [cl_type cl_body] end.
    apply/andP; split; eauto.
  - rw length_map ?forallb_map.
    intros cl. apply All_forallb. apply forallb_All in cl. solve_all.
    unfold test_def, map_def_su in *. cbn [dtype dbody] in *.
    match goal with H : is_true (_ && _) |- _ => move/andP: H => [cl_type cl_body] end.
    apply/andP; split; eauto.
  - intro cl. apply primProp_test_prim, primProp_map.
    eapply tPrimProp_impl.
    + exact (tPrimProp_prod X (@test_prim_primProp term (closedn n) p cl)).
    + intros child [ih closed]. exact (ih n closed).
Qed.

End Scoping.

Import Regeneration Scoping.

Section Acceptance.
Context {cf : checker_flags}.
Local Existing Instance elim_guard_checker.
Local Existing Instance syntactic_positivity_criterion.

Local Lemma result_sort_close_prods ctx s ty :
  eliminator_result_sort (P.close_prods ctx s ty).1 (P.close_prods ctx s ty).2 =
  eliminator_result_sort ty s.
Proof.
  unfold P.close_prods. cbn [fst snd].
  induction ctx as [|decl ctx ih] using rev_ind; [reflexivity|].
  rw it_mkProd_or_LetIn_app it_sort_of_prod_app.
  destruct decl as [na [value|] A sort]; exact ih.
Qed.

Local Lemma match_sort_close_lambdas ctx ty sd body :
  match_result_sort (it_mkLambda_or_LetIn ctx ty sd body) =
  match_result_sort body.
Proof.
  induction ctx as [|decl ctx ih] using rev_ind; [reflexivity|].
  rw it_mkLambda_or_LetIn_app.
  destruct decl as [na [value|] A sort]; exact ih.
Qed.

Local Lemma make_return_type_result_sort kn u i component s uniform nonuniform ninds nctors outer ret :
  P.make_return_type kn u i component s uniform nonuniform ninds nctors outer = Some ret ->
  eliminator_result_sort ret.1 ret.2 = Some s.
Proof.
  unfold P.make_return_type.
  match goal with
  | |- context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [out|] eqn:applied
  end; [|discriminate].
  injection 1 as <-. rw result_sort_close_prods.
  have app := make_pred_isApp _ _ _ _ _ _ applied.
  destruct out as [value ty sort]; cbn in app |- *.
  now destruct value.
Qed.

Local Lemma make_case_match_sort kn u mib s i component uniform nonuniform nctors shared Γ out :
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  match_result_sort out.(P.generated_value) = Some s.
Proof.
  unfold P.make_case.
  repeat match goal with
  | |- context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [?|]; [|discriminate]
  | |- context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [?|]; [|discriminate]
  end.
  now injection 1 as <-.
Qed.

Local Lemma generated_block_result_sorts kn u mib s uniform nonuniform ctors types defs :
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  forallb (check_result_sorts s) defs.
Proof.
  intros returned generated.
  destruct (sequence_options_spec _ _ returned) as [_ return_at].
  destruct (sequence_options_spec _ _ generated) as [_ def_at].
  apply forallb_forall. intros def member.
  apply In_nth_error in member. destruct member as [i found].
  specialize (return_at i). specialize (def_at i).
  rw found nth_error_mapi in def_at.
  destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:component_at;
    [|discriminate def_at].
  cbn [option_map] in def_at.
  rw nth_error_map in def_at.
  destruct (nth_error types i) as [ret|] eqn:return_type; [|discriminate def_at].
  rw nth_error_mapi component_at in return_at. cbn [option_map] in return_at.
  injection return_at as return_at.
  cbn [option_map] in def_at.
  match type of def_at with
  | context [P.make_case ?kn ?u ?mib ?s ?i ?component ?uniform ?nonuniform ?nctors ?shared ?ctx] =>
    destruct (P.make_case kn u mib s i component uniform nonuniform nctors shared ctx)
      as [out|] eqn:made; [|discriminate def_at]
  end.
  injection def_at as <-.
  unfold check_result_sorts. cbn [dtype dsort dbody].
  rw result_sort_close_prods (make_return_type_result_sort _ _ _ _ _ _ _ _ _ _ _ return_at)
    !match_sort_close_lambdas (make_case_match_sort _ _ _ _ _ _ _ _ _ _ _ _ made).
  now rw Bool.eqb_reflx.
Qed.

Local Lemma generated_block_model_view defs :
  forallb2 check_component_model_view defs defs = true.
Proof.
  induction defs as [|def defs ih]; [reflexivity|].
  cbn [forallb2]. rw ih Bool.andb_true_r.
  unfold check_component_model_view.
  destruct (eliminator_body_model_view def.(dbody)) as [lets branches].
  have self ts : forallb2 eqb_term ts ts = true.
  { induction ts as [|t ts ih']; [reflexivity|].
    cbn [forallb2]. rw ih' Bool.andb_true_r.
    exact (introP (eqb_term_spec _ _) eq_refl). }
  rw !self !Bool.andb_true_r.
  exact (introP (eqb_term_spec _ _) eq_refl).
Qed.

Lemma generated_eliminator_passes_guard (Σ : global_env_ext) mib ind u s defs :
  wf Σ ->
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
  indices_without_lets mib = true ->
  P.gen_elim_term mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
  check_fix Σ [] defs.
Proof.
  intros wfΣ lookup formed completed parameter_lets index_lets generated.
  set kn := ind.(inductive_mind).
  have declared : declared_minductive Σ kn mib.
  { now apply declared_minductive_from_gen. }
  have focus_bound : ind.(inductive_ind) < #|mib.(ind_bodies)|.
  { unfold P.gen_elim_term in generated.
    destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [idecl|] eqn:chosen; [|discriminate].
    exact (nth_error_Some_length chosen). }
  destruct (Generation.eliminator_type_generation_success_with_lets Σ mib ind u s wfΣ declared formed focus_bound)
    as [ty type_generated].
  have layout := gen_elim_body_layout _ _ _ _ _ _ type_generated generated.
  have target : defs = layout_defs _ _ _ _ _ _ layout.
  { pose proof (layout_body _ _ _ _ _ _ layout) as same. now injection same. }
  destruct (direct_eliminator_layout_scoped Σ mib ind u s ty _ layout wfΣ declared formed)
    as [cl_outer cl_defs].
  have closed : closedn 0 (tFix defs 0).
  { cbn [closedn]. apply All_forallb. rw target.
    eapply All_impl; [exact cl_defs|]. intros d [cl_ty cl_body]. unfold test_def. now rw Nat.add_0_r cl_ty cl_body. }
  destruct (gen_elim_term_skeleton _ _ _ _ _ generated)
    as [canonical [canonical_at same_shape]].
  have rebuilt := gen_elim_term_block _ _ _ _ _ canonical_at.
  have raw := gen_elim_term_block _ _ _ _ _ generated.
  rw target in raw.
  have recovered := direct_eliminator_recovered_layout Σ.1 mib ind u s ty _ layout canonical
    lookup (onNpars formed) completed rebuilt raw.
  cbn zeta in recovered. rw -target in recovered.
  destruct recovered as [recovered [sorts model]].
  unfold check_fix, check_eliminator_shape, check_eliminator_layout.
  apply/andP; split.
  - apply/andP; split.
    + apply/andP; split.
      * change (closedn 0 (annotation_skeleton (tFix defs 0))).
        exact (annotation_skeleton_closed _ _ closed).
      * rw recovered. apply (introP (eqb_term_spec _ _)). cbn [annotation_skeleton].
        now rw same_shape.
    + rw sorts target.
      eapply generated_block_result_sorts;
        [exact (layout_returns _ _ _ _ _ _ layout)|
         exact (layout_definitions _ _ _ _ _ _ layout)].
  - unfold check_model_layout. rw model. apply generated_block_model_view.
Qed.

Global Instance elim_guard_accepts_eliminators :
  GuardAcceptsEliminators syntactic_positivity_checker P.gen_elim_term.
Proof.
  constructor.
  - reflexivity.
  - exact generated_eliminator_passes_guard.
Qed.
End Acceptance.
