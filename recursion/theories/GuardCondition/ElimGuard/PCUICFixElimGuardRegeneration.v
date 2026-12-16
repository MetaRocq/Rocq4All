(* Distributed under the terms of the MIT license. *)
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
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators
  Require Import PCUICEliminators PCUICUniformParameters PCUICEliminatorsCorrect.
Import BodyTyping GenerationLayout.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require Import PCUICFixElimGuard
  PCUICFixElimGuardUniverses.
Import PCUICEnvironment OptionMonadNotation.
Module P := PCUICEliminators.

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

Lemma parameter_reference_skeleton refs t :
  PCUICUniformParameters.parameter_reference refs (annotation_skeleton t) = PCUICUniformParameters.parameter_reference refs t.
Proof. destruct t; reflexivity. Qed.
Lemma uniform_prefix_skeleton refs next remaining args :
  PCUICUniformParameters.uniform_prefix refs next remaining (map annotation_skeleton args) =
  PCUICUniformParameters.uniform_prefix refs next remaining args.
Proof.
  induction args as [|a args IH] in next, remaining |- *; destruct remaining; cbn; auto.
  rw parameter_reference_skeleton. destruct (PCUICUniformParameters.parameter_reference refs a); [|reflexivity].
  destruct (Nat.eqb n next); cbn; [now rw IH|reflexivity].
Qed.
Lemma uniform_field_skeleton kn ninds npars refs ty :
 PCUICUniformParameters.uniform_field kn ninds npars refs (annotation_skeleton ty) =
 PCUICUniformParameters.uniform_field kn ninds npars refs ty.
Proof.
 induction ty in refs |- *; cbn [PCUICUniformParameters.uniform_field annotation_skeleton]; try reflexivity; auto.
 destruct (_ && _); [apply uniform_prefix_skeleton|reflexivity].
Qed.
Lemma parameter_references_skeleton params next refs :
 PCUICUniformParameters.parameter_references (recursive_skeleton_context params) next refs =
 PCUICUniformParameters.parameter_references params next refs.
Proof.
 induction params as [|[na [b|] A s] params IH] in next, refs |- *;
 unfold recursive_skeleton_context, map_context_su in *; cbn; auto.
Qed.
Lemma uniform_fields_skeleton kn ninds npars refs fields :
 PCUICUniformParameters.uniform_fields kn ninds npars refs (recursive_skeleton_context fields) =
 PCUICUniformParameters.uniform_fields kn ninds npars refs fields.
Proof.
 induction fields as [|[na [b|] A s] fields IH] in refs |- *;
 unfold recursive_skeleton_context, map_context_su in *; cbn; auto.
 rw uniform_field_skeleton IH. reflexivity.
Qed.
Lemma count_uniform_parameters_skeleton kn mib :
 PCUICUniformParameters.count_uniform_parameters kn (guard_block_skeleton mib) = PCUICUniformParameters.count_uniform_parameters kn mib.
Proof.
 unfold PCUICUniformParameters.count_uniform_parameters. cbn [guard_block_skeleton].
 assert (params : PCUICUniformParameters.parameter_references
     (List.rev (recursive_skeleton_context (ind_params mib))) 0 [] =
     PCUICUniformParameters.parameter_references (List.rev (ind_params mib)) 0 []).
 { unfold recursive_skeleton_context, map_context_su.
   rw -map_rev. apply parameter_references_skeleton. }
 rw params length_map.
 set (refs := PCUICUniformParameters.parameter_references (List.rev (ind_params mib)) 0 []).
 assert (ctors : forall ctors initial,
  fold_left (fun count ctor => Nat.min count
    (PCUICUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) (map guard_constructor_skeleton ctors) initial =
  fold_left (fun count ctor => Nat.min count
    (PCUICUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) ctors initial).
 { intros ctors. induction ctors as [|ctor ctors IC]; intros initial; cbn; [reflexivity|].
   rw IC. f_equal. f_equal.
   unfold recursive_skeleton_context, map_context_su. rw -map_rev.
   apply uniform_fields_skeleton. }
 assert (bodies : forall bodies initial,
  fold_left (fun count ind => fold_left (fun count ctor => Nat.min count
    (PCUICUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) (ind_ctors ind) count)
    (map guard_inductive_skeleton bodies) initial =
  fold_left (fun count ind => fold_left (fun count ctor => Nat.min count
    (PCUICUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) (ind_ctors ind) count) bodies initial).
 { intros bodies. induction bodies as [|body bodies IB]; intros initial; cbn; [reflexivity|].
   rw ctors. apply IB. }
 apply bodies.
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
