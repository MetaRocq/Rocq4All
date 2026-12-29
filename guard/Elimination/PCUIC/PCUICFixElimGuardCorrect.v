(* Distributed under the terms of the MIT license. *)
From Stdlib Require ssreflect ssrbool ssrfun Lia.
From MetaRocq.Utils Require utils MROption.
From MetaRocq.Common Require BasicAst Universes config.
From MetaRocq.PCUIC Require PCUICAnnotatedTerm PCUICRecursionSyntax PCUICContextSubst PCUICAst
  PCUICAstUtils PCUICCases PCUICUnivSubst PCUICUnivSubstitutionConv PCUICAnnotationSkeleton
  PCUICAnnotationSkeletonLemmas PCUICSigmaCalculus PCUICInstConv PCUICGuardSpecification PCUICTyping
  PCUICWeakeningEnv PCUICInduction PCUICNamelessDef PCUICReflect PCUICEquality PCUICOnFreeVars
  PCUICClosed PCUICRenameConv PCUICClosedTyp PCUICLiftSubst PCUICOnOne PCUICAnnotatedSpine
  PCUICBranchInstantiation.
From MetaRocq.PCUIC.SyntacticPositivity Require PCUICSyntacticPositivityEliminators
  PCUICSyntacticPositivityUniformParameters PCUICSyntacticPositivityEliminatorsCorrect
  PCUICEliminatorsSpecification PCUICSyntacticPositivity PCUICSyntacticPositivityCorrect
  PCUICSyntacticPositivityUniformParametersLemmas.
From Equations.Prop Require DepElim.
From MetaRocq.PCUIC.ElimGuard Require PCUICFixElimGuard.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver PCUICOnFreeVarsConv.

(** Universe substitution, guard stability and acceptance of generated eliminators. *)

(** * Universe substitution for generated eliminators *)
Module PCUICFixElimGuardUniverses.
(** Universe substitution commutes with the eliminator builder. Case
    declaration contexts stay fixed on both sides. *)
Import ssreflect ssrbool.
Import utils MROption.
Import BasicAst Universes.
Import PCUICAnnotatedTerm PCUICRecursionSyntax PCUICContextSubst.
Import PCUICAst PCUICAstUtils PCUICCases PCUICUnivSubst PCUICUnivSubstitutionConv
  PCUICAnnotationSkeleton PCUICAnnotationSkeletonLemmas PCUICSigmaCalculus PCUICInstConv.
Import PCUICGuardSpecification.
Import PCUICSyntacticPositivityEliminators PCUICSyntacticPositivityUniformParameters.
Import PCUICEnvironment OptionMonadNotation.
Import RecursionSyntax.
Import PCUICAnnotatedTerm.
Local Open Scope type_scope.

Section UniverseSubstitution.
Context (v : Instance.t).

Local Abbreviation SU := (subst_instance v).

Definition subst_data (d : annotated_term) : annotated_term :=
  {| annotated_value := SU d.(annotated_value);
     annotated_type := SU d.(annotated_type);
     annotated_sort := SU d.(annotated_sort) |}.

Definition subst_type_sort (p : term * sort) : term * sort :=
  (SU p.1, SU p.2).

Local Lemma map_option_out_subst {A B} (f : A -> B) (args : list (option A)) :
  map_option_out (map (option_map f) args) = option_map (map f) (map_option_out args).
Proof.
  induction args as [|[a|] args ih]; cbn; auto.
  rw ih. now destruct (map_option_out args).
Qed.

Local Lemma su_context_map (ctx : context) : SU ctx = map (SU : context_decl -> context_decl) ctx.
Proof. reflexivity. Qed.

Local Lemma su_terms_map (args : list term) : SU args = map (SU : term -> term) args.
Proof. reflexivity. Qed.

Local Lemma su_decl_map f (d : context_decl) :
  (forall t, f (SU t) = SU (f t)) -> map_decl f (SU d) = SU (map_decl f d).
Proof.
  intros commutes. destruct d as [na [body|] ty sA].
  - change ({| decl_name := na; decl_body := Some (f (SU body)); decl_type := f (SU ty);
              decl_sort := SU sA |} =
            {| decl_name := na; decl_body := Some (SU (f body)); decl_type := SU (f ty);
              decl_sort := SU sA |}).
    now rw !commutes.
  - change ({| decl_name := na; decl_body := None; decl_type := f (SU ty); decl_sort := SU sA |} =
            {| decl_name := na; decl_body := None; decl_type := SU (f ty); decl_sort := SU sA |}).
    now rw commutes.
Qed.

Local Lemma su_context_app (ctx ctx' : context) : SU (ctx ++ ctx') = SU ctx ++ SU ctx'.
Proof. apply subst_instance_app. Qed.

Local Lemma su_context_rev (ctx : context) : SU (List.rev ctx) = List.rev (SU ctx).
Proof. apply map_rev. Qed.

Local Lemma su_context_length (ctx : context) : #|SU ctx| = #|ctx|.
Proof. apply length_map. Qed.

Local Lemma su_terms_app (args args' : list term) : SU (args ++ args') = SU args ++ SU args'.
Proof. apply map_app. Qed.

Local Lemma su_terms_rev (args : list term) : SU (List.rev args) = List.rev (SU args).
Proof. apply map_rev. Qed.

Local Lemma su_context_nth (ctx : context) i :
  nth_error (SU ctx) i = option_map SU (nth_error ctx i).
Proof. apply nth_error_map. Qed.

Lemma su_context_arguments ctx offset :
  SU (context_arguments ctx offset) = context_arguments (SU ctx) offset.
Proof.
  rw !context_arguments_mapi. rw su_terms_rev; f_equal.
  unfold mapi. generalize 0 as i.
  induction ctx as [|[na [value|] ty sA] ctx ih]; intros i; cbn; now rw ?ih.
Qed.

Lemma su_context_arguments_rel ctx offset : SU (context_arguments ctx offset) = context_arguments ctx offset.
Proof.
  rw !context_arguments_mapi. rw su_terms_rev; f_equal.
  unfold mapi. generalize 0 as i.
  induction ctx as [|[na [value|] ty sA] ctx ih]; intros i; cbn; now rw ?ih.
Qed.

Corollary context_arguments_subst_instance ctx offset :
  context_arguments (SU ctx) offset = context_arguments ctx offset.
Proof. rw -su_context_arguments su_context_arguments_rel //. Qed.

Lemma close_prods_subst_instance ctx s t :
  close_prods (SU ctx) (SU s) (SU t) = subst_type_sort (close_prods ctx s t).
Proof.
  unfold close_prods, subst_type_sort. cbn [fst snd].
  now rw subst_instance_it_mkProd_or_LetIn subst_instance_it_sort_of_prod.
Qed.

Lemma decompose_prod_decls_subst_instance t s :
  decompose_prod_decls (SU t) (SU s) =
  let '(ctx, head, r) := decompose_prod_decls t s in (SU ctx, SU head, SU r).
Proof.
  induction t in s |- *; cbn; try reflexivity; try apply IHt.
  - rw IHt2. lazymatch goal with |- context [decompose_prod_decls t2 ?r] =>
      destruct (decompose_prod_decls t2 r) as [[ctx head] out] end.
    now rw su_context_app.
  - rw IHt3. destruct (decompose_prod_decls t3 s) as [[ctx head] r].
    now rw su_context_app.
Qed.

Local Lemma make_context_subst_instance ctx args values :
  make_context_subst (SU ctx) (SU args) (SU values) =
  option_map SU (make_context_subst ctx args values).
Proof.
  induction ctx as [|[na [value|] ty sA] ctx ih] in args, values |- *;
    destruct args as [|arg args]; cbn [make_context_subst
      subst_instance subst_instance_list subst_instance_context map_context_su map map_decl_su
      decl_body decl_type decl_sort decl_name option_map]; try reflexivity.
  - rw -(subst_instance_subst v _ _ _). exact (ih [] (subst0 values value :: values)).
  - rw -(subst_instance_subst v _ _ _). exact (ih (arg :: args) (subst0 values value :: values)).
  - exact (ih args (arg :: values)).
Qed.

Lemma apply_telescope_subst_instance ctx result s f values args :
  apply_telescope (SU ctx) (SU result) (SU s) (SU f) (SU values) (SU args) =
  option_map subst_data (apply_telescope ctx result s f values args).
Proof.
  unfold apply_telescope.
  rw make_context_subst_instance.
  destruct (make_context_subst ctx args values) as [sub|]; [|reflexivity].
  cbn [option_map obind subst_data annotated_value annotated_type annotated_sort].
  rw -subst_instance_app_spine_tel -subst_instance_subst -subst_instance_mkApps.
  reflexivity.
Qed.

Lemma apply_source_type_subst_instance ty s f values args :
  apply_source_type (SU ty) (SU s) (SU f) (SU values) (SU args) =
  option_map subst_data (apply_source_type ty s f values args).
Proof.
  induction ty in s, f, values, args |- *;
    destruct args as [|arg args]; cbn [apply_source_type subst_instance
      subst_instance_constr subst_instance_list map option_map subst_data];
    try reflexivity; try apply IHty.
  all: try solve [unfold subst_data; cbn [annotated_type annotated_value annotated_sort];
    now rw subst_instance_subst].
  - exact (IHty s0 f values []).
  - exact (IHty s0 f values (arg :: args)).
  - rw -!(subst_instance_subst v _ _ _).
    exact (IHty2 sB (tApp na sA sB (subst0 values ty1) (subst values 1 ty2) f arg)
      (arg :: values) args).
  - rw -!(subst_instance_subst v _ _ _).
    exact (IHty3 s f (subst0 values ty1 :: values) []).
  - rw -!(subst_instance_subst v _ _ _).
    exact (IHty3 s f (subst0 values ty1 :: values) (arg :: args)).
Qed.

Lemma apply_rel_subst_instance ctx position args :
  apply_rel (SU ctx) position (SU args) = option_map subst_data (apply_rel ctx position args).
Proof.
  unfold apply_rel. rw su_context_nth.
  destruct (nth_error ctx position) as [[na body ty sA]|]; cbn; [|reflexivity].
  change ((let '(tel, result, r) := decompose_prod_decls (lift0 (S position) (SU ty)) (SU sA) in
    apply_telescope (List.rev tel) result r (tRel position) [] (SU args)) =
    option_map subst_data (let '(tel, result, r) := decompose_prod_decls (lift0 (S position) ty) sA in
    apply_telescope (List.rev tel) result r (tRel position) [] args)).
  rw -subst_instance_lift decompose_prod_decls_subst_instance.
  destruct (decompose_prod_decls (lift0 (S position) ty) sA) as [[tel result] r].
  rw -su_context_rev. exact (apply_telescope_subst_instance _ _ _ (tRel position) [] _).
Qed.

Lemma apply_source_rel_subst_instance ctx position args :
  apply_source_rel (SU ctx) position (SU args) =
  option_map subst_data (apply_source_rel ctx position args).
Proof.
  unfold apply_source_rel. rw su_context_nth.
  destruct (nth_error ctx position) as [[na body ty sA]|]; cbn; [|reflexivity].
  change (apply_source_type (lift0 (S position) (SU ty)) (SU sA)
    (tRel position) [] (SU args) = option_map subst_data
    (apply_source_type (lift0 (S position) ty) sA (tRel position) [] args)).
  rw -subst_instance_lift. exact (apply_source_type_subst_instance _ _ (tRel position) [] _).
Qed.

Lemma split_parameter_prefix_subst_instance n ctx :
  split_parameter_prefix n (SU ctx) =
  let '(p, r) := split_parameter_prefix n ctx in (SU p, SU r).
Proof.
  induction ctx as [|[na [value|] ty s] ctx ih] in n |- *;
    destruct n; cbn; try reflexivity.
  - rw ih. now destruct (split_parameter_prefix (S n) ctx).
  - rw ih. now destruct (split_parameter_prefix n ctx).
Qed.

Lemma get_params_sep_uniform_length n mib :
  #|(get_params_sep n mib v).1| =
  #|(split_parameter_prefix n (List.rev mib.(ind_params))).1|.
Proof.
  unfold get_params_sep.
  rw -su_context_rev split_parameter_prefix_subst_instance.
  destruct (split_parameter_prefix n (List.rev mib.(ind_params))) as [uniform nonuniform].
  cbn beta iota zeta.
  now rw List.length_rev su_context_length.
Qed.

Lemma get_params_sep_subst_instance n mib u :
  get_params_sep n mib (SU u) =
    let '(uniform, nonuniform) := get_params_sep n mib u in (SU uniform, SU nonuniform).
Proof.
  unfold get_params_sep.
  rw -subst_instance_two_context -su_context_rev split_parameter_prefix_subst_instance.
  destruct (split_parameter_prefix n (List.rev (subst_instance u mib.(ind_params)))).
  now rw !su_context_rev.
Qed.

Lemma get_args_subst_instance u ctor :
  get_args (SU u) ctor =
  let '(args, indices) := get_args u ctor in (SU args, SU indices).
Proof.
  unfold get_args. rw -subst_instance_two_context. f_equal.
  change (map (subst_instance (SU u)) ctor.(cstr_indices) = map SU (map (subst_instance u) ctor.(cstr_indices))).
  rw map_map. apply map_ext. intro t. symmetry. apply subst_instance_two.
Qed.

Lemma get_indices_subst_instance u idecl :
  get_indices (SU u) idecl = SU (get_indices u idecl).
Proof. unfold get_indices. symmetry. apply subst_instance_two_context. Qed.

Lemma make_ind_subst_instance kn u i uniform nonuniform indices extra :
  make_ind kn (SU u) i (SU uniform) (SU nonuniform) (SU indices) extra =
  SU (make_ind kn u i uniform nonuniform indices extra).
Proof.
  unfold make_ind. cbn [subst_instance subst_instance_constr]. f_equal.
  repeat rw context_arguments_subst_instance.
  repeat rw su_context_length.
  lazymatch goal with |- ?terms = map _ ?terms => change (terms = SU terms) end.
  now rw !su_terms_app !su_context_arguments_rel.
Qed.

Lemma make_pred_subst_instance ctx position params indices value :
  make_pred (SU ctx) position (SU params) (SU indices) (SU value) =
  option_map subst_data (make_pred ctx position params indices value).
Proof.
  unfold make_pred. change [SU value] with (SU [value]).
  rw -!su_terms_app. apply apply_rel_subst_instance.
Qed.

Lemma make_type_pred_subst_instance kn u i idecl s uniform nonuniform extra :
  make_type_pred kn (SU u) i idecl (SU s) (SU uniform) (SU nonuniform) extra =
  subst_type_sort (make_type_pred kn u i idecl s uniform nonuniform extra).
Proof.
  unfold make_type_pred.
  rw get_indices_subst_instance su_context_length make_ind_subst_instance.
  rw -subst_instance_univ_two -subst_instance_lift_context -subst_instance_lift_context.
  rw -su_context_app -subst_instance_univ_super.
  lazymatch goal with |- _ = subst_type_sort (close_prods ?ctx ?r ?t) =>
    exact (close_prods_subst_instance ctx r t) end.
Qed.

Lemma make_pred_context_subst_instance kn u mib s uniform nonuniform :
  make_pred_context kn (SU u) mib (SU s) (SU uniform) (SU nonuniform) =
  SU (make_pred_context kn u mib s uniform nonuniform).
Proof.
  unfold make_pred_context. rw su_context_rev. f_equal.
  rw [RHS]su_context_map map_mapi. apply mapi_ext. intros i idecl.
  rw make_type_pred_subst_instance. reflexivity.
Qed.

Lemma make_rec_call_hyp_subst_instance kn mib s nuniform ctx pred_offset pos arg_type arg_sort :
  make_rec_call_hyp kn mib (SU s) nuniform (SU ctx) pred_offset pos (SU arg_type) (SU arg_sort) =
  option_map (option_map subst_type_sort)
    (make_rec_call_hyp kn mib s nuniform ctx pred_offset pos arg_type arg_sort).
Proof.
  unfold make_rec_call_hyp.
  rw decompose_prod_decls_subst_instance.
  destruct (decompose_prod_decls arg_type arg_sort) as [[locals head] s_head].
  destruct head; cbn [subst_instance subst_instance_constr]; try reflexivity.
  destruct (eqb kn ind.(inductive_mind)); [|reflexivity].
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [|reflexivity].
  rw su_context_length -su_context_app -su_context_arguments apply_source_rel_subst_instance.
  destruct (apply_source_rel (locals ++ ctx) (pos + #|locals|) (context_arguments locals 0))
    as [value|]; cbn [option_map annotated_value]; [|reflexivity].
  rw !List.firstn_map.
  rw -!(map_skipn SU).
  fold (SU (skipn nuniform (firstn mib.(ind_npars) args))).
  fold (SU (skipn mib.(ind_npars) args)).
  rw make_pred_subst_instance.
  destruct (make_pred _ _ _ _ _) as [hyp|];
    cbn [option_map annotated_value]; [|reflexivity].
  now rw close_prods_subst_instance.
Qed.

Lemma relocate_fields_subst_instance positions depth t :
  relocate_fields positions depth (SU t) = SU (relocate_fields positions depth t).
Proof.
  unfold relocate_fields. rw subst_instance_subst subst_instance_lift. f_equal.
  change (map tRel positions = map SU (map tRel positions)).
  rw map_map. reflexivity.
Qed.

Local Definition subst_decl_pair (d : context_decl * context_decl) :
  context_decl * context_decl := (SU d.1, SU d.2).
Local Definition subst_context_refs (d : context * list nat) :
  context * list nat := (SU d.1, d.2).

Lemma interleave_induction_hypotheses_subst_instance build build' s depth args ctx refs :
  (forall cur original arg, build' (SU cur) (SU original) (SU arg) =
      option_map (option_map subst_type_sort) (build cur original arg)) ->
  interleave_induction_hypotheses build' (SU s) depth (map subst_decl_pair args) (SU ctx) refs =
  option_map subst_context_refs (interleave_induction_hypotheses build s depth args ctx refs).
Proof.
  intros builds. induction args as [|[original arg] args ih] in ctx, refs |- *;
    cbn [interleave_induction_hypotheses map fst snd subst_decl_pair].
  1: reflexivity.
  rw su_context_length.
  have relocates : forall d, map_decl (relocate_fields refs (#|ctx| - depth)) (SU d) =
    SU (map_decl (relocate_fields refs (#|ctx| - depth)) d).
  { intro d. apply su_decl_map. apply relocate_fields_subst_instance. }
  rw relocates builds.
  destruct (build ctx original (map_decl (relocate_fields refs (#|ctx| - depth)) arg))
    as [[hyp|]|]; cbn [option_map]; try reflexivity.
  - rw relevance_subst_eq.
    exact (ih (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 ::
      map_decl (relocate_fields refs (#|ctx| - depth)) arg :: ctx) (map S (0 :: map S refs))).
  - exact (ih (map_decl (relocate_fields refs (#|ctx| - depth)) arg :: ctx) (0 :: map S refs)).
Qed.

Lemma make_args_and_rec_calls_subst_instance kn mib s nuniform pred_offset base args ctx refs :
  make_args_and_rec_calls kn mib (SU s) nuniform pred_offset (SU base) (SU args) (SU ctx) refs =
  option_map subst_context_refs (make_args_and_rec_calls kn mib s nuniform pred_offset base args ctx refs).
Proof.
  unfold make_args_and_rec_calls.
  rw su_context_map map_map.
  have pair_map : map (fun d : context_decl => (SU d, SU d)) args =
    map subst_decl_pair (map (fun d => (d,d)) args).
  { symmetry. exact (List.map_map (fun d : context_decl => (d,d)) subst_decl_pair args). }
  rw pair_map.
  apply interleave_induction_hypotheses_subst_instance.
  intros cur original [na [value|] ty sA]; [reflexivity|].
  cbn [decl_body decl_type decl_sort].
  rw su_context_length -su_context_app -subst_instance_context_cons -subst_instance_lift.
  apply make_rec_call_hyp_subst_instance.
Qed.

Lemma make_type_ctor_subst_instance kn u mib s i j ctor uniform nonuniform previous outer :
  make_type_ctor kn (SU u) mib (SU s) i j ctor (SU uniform) (SU nonuniform) previous (SU outer) =
  option_map subst_type_sort (make_type_ctor kn u mib s i j ctor uniform nonuniform previous outer).
Proof.
  unfold make_type_ctor.
  rw get_args_subst_instance.
  destruct (get_args u ctor) as [args indices]. cbn [fst snd].
  rw !su_context_length -!subst_instance_lift_context -su_context_rev -su_context_app
    context_arguments_subst_instance.
  rw (make_args_and_rec_calls_subst_instance _ _ _ _ _ _ _ [] []).
  destruct (make_args_and_rec_calls _ _ _ _ _ _ _ [] []) as [[fields positions]|] eqn:made;
    cbn [option_map subst_context_refs fst snd]; [|reflexivity].
  rw !su_context_length.
  repeat rw context_arguments_subst_instance.
  have values : forall (ds : context) ns,
    List.rev (flat_map (fun di => match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
      (combine (SU ds) ns)) =
    SU (List.rev (flat_map (fun di => match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
      (combine ds ns))).
  { intros ds ns. rw su_terms_rev. f_equal.
    induction ds as [|[na [value|] ty sA] ds ih] in ns |- *; destruct ns; cbn; now rw ?ih. }
  rw values.
  set extra := (#|mib.(ind_bodies)| + previous)%nat.
  set offset := (#|fields| + #|nonuniform| + extra)%nat.
  set relocated := List.rev (flat_map _ (combine args positions)).
  have constructor_arguments :
    (context_arguments uniform offset ++ context_arguments nonuniform #|fields|) ++ SU relocated =
    SU ((context_arguments uniform offset ++ context_arguments nonuniform #|fields|) ++ relocated).
  { now rw !su_terms_app !su_context_arguments_rel. }
  rw constructor_arguments.
  lazymatch goal with
  | |- context [tConstruct ?ind ?ctor (SU ?u) (SU ?args)] =>
    change (tConstruct ind ctor (SU u) (SU args)) with (SU (tConstruct ind ctor u args))
  end.
  have indices_commute :
    map (fun t => relocate_fields positions #|fields| (lift extra (#|args| + #|nonuniform|) t)) (SU indices) =
    SU (map (fun t => relocate_fields positions #|fields| (lift extra (#|args| + #|nonuniform|) t)) indices).
  { rw !su_terms_map !map_map. apply map_ext. intro t.
    now rw -subst_instance_lift relocate_fields_subst_instance. }
  rw indices_commute -su_context_app.
  rw -{1}(su_context_arguments_rel nonuniform #|fields|).
  rw (make_pred_subst_instance _ _ _ _ _).
  destruct (make_pred _ _ _ _ _) as [result|]; cbn [option_map subst_data annotated_value]; [|reflexivity].
  rw -su_context_app close_prods_subst_instance. reflexivity.
Qed.

Lemma make_ctor_context_subst_instance kn u mib s uniform nonuniform preds cs previous ctx :
  make_ctor_context kn (SU u) mib (SU s) (SU uniform) (SU nonuniform) (SU preds) cs previous (SU ctx) =
  option_map SU (make_ctor_context kn u mib s uniform nonuniform preds cs previous ctx).
Proof.
  induction cs as [|[[i j] ctor] cs ih] in previous, ctx |- *;
    cbn [make_ctor_context]; [reflexivity|].
  rw -!su_context_app make_type_ctor_subst_instance.
  destruct (make_type_ctor _ _ _ _ _ _ _ _ _ _ _) as [ty|]; cbn [option_map]; [|reflexivity].
  rw relevance_subst_eq.
  exact (ih (S previous) (vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s))
      ty.2 ty.1 :: ctx)).
Qed.

Lemma make_return_context_subst_instance kn u i idecl uniform nonuniform extra :
  make_return_context kn (SU u) i idecl (SU uniform) (SU nonuniform) extra =
  SU (make_return_context kn u i idecl uniform nonuniform extra).
Proof.
  unfold make_return_context.
  rw get_indices_subst_instance su_context_length make_ind_subst_instance.
  rw -subst_instance_univ_two -!subst_instance_lift_context -su_context_app. reflexivity.
Qed.

Lemma make_return_type_subst_instance kn u i idecl s uniform nonuniform ninds nctors outer :
  make_return_type kn (SU u) i idecl (SU s) (SU uniform) (SU nonuniform) ninds nctors (SU outer) =
  option_map subst_type_sort (make_return_type kn u i idecl s uniform nonuniform ninds nctors outer).
Proof.
  unfold make_return_type.
  rw make_return_context_subst_instance get_indices_subst_instance !su_context_length
    -!su_context_arguments -su_context_app.
  rw (make_pred_subst_instance _ _ _ _ (tRel 0)).
  destruct (make_pred _ _ _ _ _) as [result|]; cbn [option_map subst_data annotated_value]; [|reflexivity].
  now rw close_prods_subst_instance.
Qed.

Lemma close_lambdas_value_subst_instance ctx d :
  (close_lambdas (SU ctx) (subst_data d)).(annotated_value) = SU (close_lambdas ctx d).(annotated_value).
Proof. apply eq_sym, subst_instance_it_mkLambda_or_LetIn. Qed.

Lemma make_rec_call_proof_subst_instance kn mib nuniform ctx shared_args fix_offset pos arg_type arg_sort :
  make_rec_call_proof kn mib nuniform (SU ctx) (SU shared_args) fix_offset pos (SU arg_type) (SU arg_sort) =
  option_map (option_map SU) (make_rec_call_proof kn mib nuniform ctx shared_args fix_offset pos arg_type arg_sort).
Proof.
  unfold make_rec_call_proof.
  rw decompose_prod_decls_subst_instance.
  destruct (decompose_prod_decls arg_type arg_sort) as [[locals head] s_head].
  destruct head; cbn [subst_instance subst_instance_constr]; try reflexivity.
  destruct (eqb kn ind.(inductive_mind)); [|reflexivity].
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [|reflexivity].
  rw su_context_length -su_context_app -su_context_arguments apply_source_rel_subst_instance.
  destruct (apply_source_rel (locals ++ ctx) (pos + #|locals|) (context_arguments locals 0))
    as [value|]; cbn [option_map annotated_value]; [|reflexivity].
  rw -(map_skipn SU).
  fold (SU (skipn nuniform args)).
  change [annotated_value (subst_data value)] with (SU [annotated_value value]).
  rw -su_terms_app.
  have lifted_args : map (lift0 #|locals|) (SU shared_args) =
      SU (map (lift0 #|locals|) shared_args).
  { rw !su_terms_map !map_map. apply map_ext. intro t. symmetry. apply subst_instance_lift. }
  rw lifted_args -su_terms_app apply_rel_subst_instance.
  destruct (apply_rel _ _ _) as [call|]; cbn [option_map]; [|reflexivity].
  now rw close_lambdas_value_subst_instance.
Qed.

Local Definition subst_arg_with_index (arg : nat * context_decl) : nat * context_decl :=
  (arg.1, SU arg.2).

Local Lemma su_indexed_context ctx :
  List.rev (mapi (fun i a => (i, a)) (SU ctx)) =
  map subst_arg_with_index (List.rev (mapi (fun i a => (i, a)) ctx)).
Proof. now rw map_rev su_context_map mapi_map map_mapi. Qed.

Local Lemma su_lifted_context_arguments ctx offset n :
  SU (map (lift0 n) (context_arguments ctx offset)) =
  map (lift0 n) (context_arguments ctx offset).
Proof.
  rw su_terms_map map_map.
  transitivity (map (fun arg => lift0 n (SU arg)) (context_arguments ctx offset)).
  - apply map_ext. intro t. apply subst_instance_lift.
  - now rw -map_map -su_terms_map su_context_arguments_rel.
Qed.

Lemma compute_args_fix_subst_instance kn mib nuniform ctx shared_args fix_offset args :
  compute_args_fix kn mib nuniform (SU ctx) (SU shared_args) fix_offset (map subst_arg_with_index args) =
  option_map SU (compute_args_fix kn mib nuniform ctx shared_args fix_offset args).
Proof.
  induction args as [|[i [na [value|] ty s]] args ih]; cbn [map compute_args_fix
    fst snd subst_arg_with_index]; [reflexivity| |].
  all: rw ih.
  all: destruct (compute_args_fix kn mib nuniform ctx shared_args fix_offset args) as [remaining|];
    cbn [option_map subst_instance subst_instance_decl map_decl_su decl_name decl_body decl_type decl_sort];
    try reflexivity.
  rw -subst_instance_lift.
  rw make_rec_call_proof_subst_instance.
  destruct (make_rec_call_proof kn mib nuniform ctx shared_args fix_offset i (lift0 (S i) ty) s)
    as [[rec|]|]; reflexivity.
Qed.

Lemma make_case_subst_instance kn u mib s i idecl uniform nonuniform nctors shared ctx :
  make_case kn (SU u) mib (SU s) i idecl (SU uniform) (SU nonuniform) nctors (SU shared) (SU ctx) =
  option_map subst_data (make_case kn u mib s i idecl uniform nonuniform nctors shared ctx).
Proof.
  unfold make_case at 1 2.
  rw get_indices_subst_instance !su_context_length -!(subst_instance_lift_context v _ _ _).
  rw !context_arguments_subst_instance.
  set indices := get_indices u idecl.
  set ninds := #|mib.(ind_bodies)|.
  set extra := (ninds + nctors)%nat.
  set local_depth := (#|nonuniform| + #|indices| + 1)%nat.
  set params := context_arguments uniform (extra + local_depth) ++
    context_arguments nonuniform (S #|indices|).
  set pred_indices := lift_context (S #|indices|) 0 (lift_context extra #|nonuniform| indices).
  set nup := #|context_arguments uniform 0|.
  set previous := fold_left _ _ _.
  have map_lifted_params :
    SU (map (lift0 #|indices|) params) = map (lift0 #|indices|) params.
  { unfold params. repeat rw map_app. repeat rw su_terms_app.
    now rw !su_lifted_context_arguments. }
  rw -{1}map_lifted_params.
  rw -{1}(su_context_arguments_rel pred_indices 0).
  rw -su_terms_app -subst_instance_univ_two.
  set pred_decl := vass (mkBindAnn nAnon idecl.(ind_relevance))
    (subst_instance_sort u idecl.(ind_sort))
    (tInd (mkInd kn i) u (map (lift0 #|indices|) params ++ context_arguments pred_indices 0)).
  change (vass (mkBindAnn nAnon idecl.(ind_relevance))
    (subst_instance_sort v (subst_instance_sort u idecl.(ind_sort)))
    (tInd (mkInd kn i) (SU u) (SU (map (lift0 #|indices|) params ++ context_arguments pred_indices 0)))) with (SU pred_decl).
  rw -subst_instance_context_cons -su_context_app.
  rw -{1}(su_context_arguments_rel nonuniform (S #|indices| + S #|indices|)).
  rw -{1}(su_context_arguments_rel indices 1).
  rw (make_pred_subst_instance _ _ _ _ (tRel 0)).
  destruct (make_pred _ _ _ _ _) as [predicate_result|]; cbn [option_map]; [|reflexivity].
  (* Assembling a branch commutes on its body. The declaration-local context
     is fixed and both sides retain it verbatim. *)
  have map_branches :
    forall (j : nat) (ctor : constructor_body),
      let args := (get_args u ctor).1 in
      let args := lift_context (S #|indices|) 0 (lift_context extra #|nonuniform| args) in
      (let* values := compute_args_fix kn mib nup (SU args ++ SU ctx)
        (context_arguments shared (#|args| + local_depth)) (#|args| + local_depth + #|shared|) (map subst_arg_with_index (List.rev (mapi (fun k a => (k,a)) args))) in
      let* result := apply_rel (SU args ++ SU ctx)
        (#|args| + local_depth + (nctors - S (previous + j)))
        (context_arguments nonuniform (#|args| + S #|indices|) ++ values) in
      Some {| bcontext := cstr_branch_context (mkInd kn i) mib ctor; bbody := result.(annotated_value) |})
      =
      option_map (fun br => {| bcontext := br.(bcontext); bbody := SU br.(bbody) |})
        (let* values := compute_args_fix kn mib nup (args ++ ctx)
          (context_arguments shared (#|args| + local_depth)) (#|args| + local_depth + #|shared|) (List.rev (mapi (fun k a => (k,a)) args)) in
        let* result := apply_rel (args ++ ctx)
          (#|args| + local_depth + (nctors - S (previous + j)))
          (context_arguments nonuniform (#|args| + S #|indices|) ++ values) in
        Some {| bcontext := cstr_branch_context (mkInd kn i) mib ctor; bbody := result.(annotated_value) |}).
  { intros j ctor raw_args args. rw -su_context_app -{1}(su_context_arguments_rel shared (#|args| + local_depth)) compute_args_fix_subst_instance.
    destruct (compute_args_fix kn mib nup (args ++ ctx) (context_arguments shared (#|args| + local_depth)) (#|args| + local_depth + #|shared|)
      (List.rev (mapi (fun k a => (k,a)) args))) as [values|]; cbn [option_map]; [|reflexivity].
    rw -{1}(su_context_arguments_rel nonuniform (#|args| + S #|indices|)) -su_terms_app.
    rw apply_rel_subst_instance.
    now destruct (apply_rel (args ++ ctx)
      (#|args| + local_depth + (nctors - S (previous + j)))
      (context_arguments nonuniform (#|args| + S #|indices|) ++ values)). }
  set branch_transfer := fun br : branch term => {| bcontext := br.(bcontext); bbody := SU br.(bbody) |}.
  (* Align the two lists of options before sequencing them. *)
  have branch_options :
    mapi (fun j ctor =>
      let args := (get_args (SU u) ctor).1 in
      let args := lift_context (S #|indices|) 0 (lift_context extra #|nonuniform| args) in
      let* values := compute_args_fix kn mib nup (args ++ SU ctx)
        (context_arguments (SU shared) (#|args| + local_depth)) (#|args| + local_depth + #|shared|) (List.rev (mapi (fun k a => (k,a)) args)) in
      let* result := apply_rel (args ++ SU ctx)
        (#|args| + local_depth + (nctors - S (previous + j)))
        (context_arguments (SU nonuniform) (#|args| + S #|indices|) ++ values) in
      Some {| bcontext := cstr_branch_context (mkInd kn i) mib ctor; bbody := result.(annotated_value) |})
      idecl.(ind_ctors) =
    map (option_map branch_transfer)
      (mapi (fun j ctor =>
        let args := (get_args u ctor).1 in
        let args := lift_context (S #|indices|) 0 (lift_context extra #|nonuniform| args) in
        let* values := compute_args_fix kn mib nup (args ++ ctx)
          (context_arguments shared (#|args| + local_depth)) (#|args| + local_depth + #|shared|) (List.rev (mapi (fun k a => (k,a)) args)) in
        let* result := apply_rel (args ++ ctx)
          (#|args| + local_depth + (nctors - S (previous + j)))
          (context_arguments nonuniform (#|args| + S #|indices|) ++ values) in
        Some {| bcontext := cstr_branch_context (mkInd kn i) mib ctor; bbody := result.(annotated_value) |})
        idecl.(ind_ctors)).
  { rw map_mapi. apply mapi_ext. intros j ctor. rw get_args_subst_instance.
    destruct (get_args u ctor) as [args args_indices] eqn:args_at.
    cbn [fst]. rw -!(subst_instance_lift_context v _ _ _) !su_context_length.
    rw su_indexed_context !context_arguments_subst_instance.
    specialize (map_branches j ctor). now rw args_at in map_branches. }
  rw branch_options map_option_out_subst.
  destruct (map_option_out (mapi _ _)) as [branches|]; cbn [option_map]; [|reflexivity].
  rw -{1}(su_context_arguments_rel nonuniform (S #|indices|)).
  rw -{1}(su_context_arguments_rel indices 1).
  rw (make_pred_subst_instance _ _ _ _ (tRel 0)).
  destruct (make_pred _ _ _ _ _) as [result|]; cbn [option_map]; [|reflexivity].
  unfold subst_data, branch_transfer. cbn [annotated_type annotated_sort annotated_value].
  f_equal. f_equal.
  cbn [subst_instance subst_instance_constr map_predicate map_branch].
  rw relevance_subst_eq.
  f_equal.
  - unfold map_predicate. cbn [pparams pindices psort puinst pcontext preturn].
    change (map SU params) with (SU params).
    change (map SU (context_arguments indices 1)) with (SU (context_arguments indices 1)).
    have params_fixed : SU params = params.
    { unfold params. now rw su_terms_app !su_context_arguments_rel. }
    now rw params_fixed su_context_arguments_rel.
Qed.

Lemma gen_elim_block_subst_instance mib kn u s :
  gen_elim_block mib kn (SU u) (SU s) =
  option_map (fun defs => subst_instance_mfix defs v) (gen_elim_block mib kn u s).
Proof.
  rw !gen_elim_block_equation. unfold make_shared_context, make_body_context.
  rw get_params_sep_subst_instance.
  set nuniform := count_uniform_parameters kn mib.
  destruct (get_params_sep nuniform mib u) as [uniform nonuniform].
  rw make_pred_context_subst_instance.
  set preds := make_pred_context kn u mib s uniform nonuniform.
  change (make_ctor_context kn (SU u) mib (SU s) (SU uniform) (SU nonuniform) (SU preds)
    (constructors mib) 0 []) with (make_ctor_context kn (SU u) mib (SU s) (SU uniform) (SU nonuniform) (SU preds)
    (constructors mib) 0 (SU ([] : context))).
  rw make_ctor_context_subst_instance.
  destruct (make_ctor_context kn u mib s uniform nonuniform preds (constructors mib) 0 []) as [ctors|];
    cbn [option_map]; [|reflexivity].
  rw !su_context_length -!su_context_app.
  set ninds := #|mib.(ind_bodies)|.
  set nctors := #|ctors|.
  set outer := ctors ++ preds ++ uniform.
  have types_agree :
    map_option_out (mapi (fun i body =>
      make_return_type kn (SU u) i body (SU s) (SU uniform) (SU nonuniform) ninds nctors (SU outer)) mib.(ind_bodies)) =
    option_map (map subst_type_sort) (map_option_out (mapi (fun i body =>
      make_return_type kn u i body s uniform nonuniform ninds nctors outer) mib.(ind_bodies))).
  { rw -map_option_out_subst map_mapi. f_equal.
    apply mapi_ext. intros i body. apply make_return_type_subst_instance. }
  rw types_agree. clear types_agree.
  destruct (map_option_out (mapi _ _)) as [types|]; cbn [option_map]; [|reflexivity].
  have full_types_agree : map (fun ty => close_prods (SU outer) ty.2 ty.1) (map subst_type_sort types) =
    map subst_type_sort (map (fun ty => close_prods outer ty.2 ty.1) types).
  { rw !map_map. apply map_ext. intros [ty r]. apply close_prods_subst_instance. }
  rw full_types_agree.
  set full_types := map (fun ty => close_prods outer ty.2 ty.1) types.
  set shared := lift_context ninds 0 outer.
  rw -subst_instance_lift_context.
  set fix_ctx := List.rev (mapi (fun i ty => vass
    (mkBindAnn (nNamed "F") (relevance_of_sort s)) ty.2 (lift0 i ty.1)) full_types).
  have computed_fix_ctx : List.rev (mapi (fun i ty => vass (mkBindAnn (nNamed "F") (relevance_of_sort (SU s)))
    ty.2 (lift0 i ty.1)) (map subst_type_sort full_types)) = SU fix_ctx.
  { unfold fix_ctx. rw su_context_rev mapi_map su_context_map map_mapi.
    f_equal. apply mapi_ext. intro i. intros [ty r].
    cbn [subst_type_sort fst snd]. rw relevance_subst_eq.
    now rw -subst_instance_lift. }
  rw computed_fix_ctx.
  set source_def := fun i idecl =>
    let* ty := nth_error full_types i in
    let ctx := lift_context ninds #|outer| (make_return_context kn u i idecl uniform nonuniform (ninds + nctors)) in
    let* value := make_case kn u mib s i idecl uniform nonuniform nctors shared (ctx ++ shared ++ fix_ctx) in
    Some {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
      dtype := ty.1; dsort := ty.2;
      dbody := (close_lambdas shared (close_lambdas ctx value)).(annotated_value);
      rarg := context_assumptions outer + ((mib.(ind_npars) - nuniform) + #|context_arguments idecl.(ind_indices) 0|) |}.
  rw context_assumptions_subst_instance su_context_length.
  set target_def := fun i idecl =>
    let* ty := nth_error (map subst_type_sort full_types) i in
    let ctx := lift_context ninds #|outer| (make_return_context kn (SU u) i idecl (SU uniform) (SU nonuniform) (ninds + nctors)) in
    let* value := make_case kn (SU u) mib (SU s) i idecl (SU uniform) (SU nonuniform) nctors (SU shared)
      (ctx ++ SU shared ++ SU fix_ctx) in
    Some {| dname := mkBindAnn (nNamed "F") (relevance_of_sort (SU s));
      dtype := ty.1; dsort := ty.2;
      dbody := (close_lambdas (SU shared) (close_lambdas ctx value)).(annotated_value);
      rarg := context_assumptions outer + ((mib.(ind_npars) - nuniform) + #|context_arguments idecl.(ind_indices) 0|) |}.
  have definitions_agree :
    map_option_out (mapi target_def mib.(ind_bodies)) =
    option_map (map (map_def_su SU SU SU)) (map_option_out (mapi source_def mib.(ind_bodies))).
  { rw -map_option_out_subst map_mapi. f_equal.
    apply mapi_ext. intros i idecl. unfold target_def, source_def.
    rw nth_error_map make_return_context_subst_instance -subst_instance_lift_context -!su_context_app.
    destruct (nth_error full_types i) as [[ty r]|]; cbn [option_map]; [|reflexivity].
    rw make_case_subst_instance.
    destruct (make_case _ _ _ _ _ _ _ _ _ _ _) as [value|]; cbn [option_map]; [|reflexivity].
    cbn [map_def_su subst_type_sort fst snd dname dtype dsort dbody rarg].
    rw relevance_subst_eq. f_equal.
    cbn [close_lambdas annotated_value annotated_type annotated_sort subst_data].
    rw -!it_mkLambda_or_LetIn_app. unfold map_def_su. cbn [dname dtype dbody dsort rarg].
    now rw subst_instance_it_mkLambda_or_LetIn su_context_app. }
  exact definitions_agree.
Qed.

End UniverseSubstitution.
End PCUICFixElimGuardUniverses.

(** * Stability of the guard under PCUIC operations *)
Import ssreflect ssrbool ssrfun Lia.
Import DepElim.
Import utils MROption.
Import BasicAst Universes config.
Import PCUICAnnotatedTerm PCUICRecursionSyntax.
Import PCUICAst PCUICTyping PCUICAnnotationSkeleton PCUICAstUtils PCUICWeakeningEnv
  PCUICAnnotationSkeletonLemmas PCUICInstConv PCUICSigmaCalculus PCUICInduction PCUICNamelessDef
  PCUICReflect PCUICEquality PCUICOnFreeVars PCUICUnivSubst PCUICClosed.
Import PCUICGuardSpecification.
Import PCUICUnivSubstitutionConv.
Import PCUICSyntacticPositivityEliminators PCUICSyntacticPositivityUniformParameters.
Import PCUICFixElimGuard.
Import PCUICFixElimGuardUniverses.
Import PCUICEnvironment OptionMonadNotation.
Import RecursionSyntax.
Import PCUICAnnotatedTerm.

Lemma compare_model_views_refl :
  forall t, eqb_term t t = true.
Proof. intros t. exact (introP (eqb_term_spec _ _) eq_refl). Qed.

Lemma check_component_model_view_refl d :
  check_component_model_view d d = true.
Proof.
  unfold check_component_model_view.
  destruct (eliminator_body_model_view d.(dbody)).
  now rw compare_model_views_refl !(forallb2_refl _ _ compare_model_views_refl).
Qed.

(** Erasure preserves the data used by the guard to recover a generated block. *)
Local Lemma map_All2_eq {A C} (P : A -> Type) (R : A -> A -> Type) (f : A -> C) l l' :
  All P l -> All2 R l l' -> (forall x y, P x -> R x y -> f x = f y) -> map f l = map f l'.
Proof.
  intros a r h; induction r in a |- *; depelim a; cbn; f_equal; eauto.
Qed.

Local Lemma cmp_universe_instance_eq u u' :
  cmp_universe_instance eq u u' -> u = u'.
Proof. apply Forall2_eq. Qed.

Local Lemma anonymize_eq (na na' : aname) :
  eq_binder_annot na na' -> anonymize na = anonymize na'.
Proof. rw /eq_binder_annot /anonymize /map_binder_annot => e. now rw e. Qed.

(** The full nameless syntax retains all stored type annotations. *)
Local Lemma nl_exact_context Γ Δ :
  eq_context_upto_names Γ Δ ->
  map (map_decl_anon nl) Γ = map (map_decl_anon nl) Δ.
Proof.
  induction 1 as [|d d' Γ Δ e _ IH]; cbn; [done|].
  f_equal; [|done].
  destruct e as [na na' s T e|na na' s b T e];
    rw /map_decl_anon /=; now rw (anonymize_eq _ _ e).
Qed.

Lemma nl_upto_names_gen t : forall  napp t',
  eq_term_upto_univ_napp empty_global_env eq eq  napp t t' ->
  nl t = nl t'.
Proof.
  induction t using term_forall_list_ind; intros  napp t' e; depelim e; cbn in *; subst;
    try reflexivity.
  - (* Evar *)
    f_equal. eapply map_All2_eq; tea. cbn. eauto.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - (* Const *)
    f_equal. now apply cmp_universe_instance_eq.
  - (* Ind *)
    f_equal.
    + (* at the empty environment the variance is [AllEqual] *) now apply cmp_universe_instance_eq.
    + eapply map_All2_eq; tea. cbn. eauto.
  - (* Construct *)
    f_equal.
    + (* at the empty environment the variance is [AllEqual] *) now apply cmp_universe_instance_eq.
    + eapply map_All2_eq; tea. cbn. eauto.
  - (* Case *)
    destruct X as [Xpars [Xidx [Xctx Xret]]].
    destruct e as [hpars [hidx [[hsort] [[hinst] [hctx hret]]]]].
    rw /nl_predicate /=. f_equal.
    + f_equal.
      * eapply map_All2_eq; tea. cbn. eauto.
      * eapply map_All2_eq; tea. cbn. eauto.
      * exact hsort.
      * now apply cmp_universe_instance_eq.
      * now apply nl_exact_context.
      * eauto.
    + eauto.
    + eapply map_All2_eq; tea.
      intros x y [hcx hbx] [hcxy hbxy]. rw /nl_branch /=.
      f_equal; eauto using nl_exact_context.
  - (* Proj *)
    f_equal; eauto.
    + now apply cmp_universe_instance_eq.
    + eapply map_All2_eq; tea. cbn. eauto.
  - (* Fix *)
    f_equal. eapply map_All2_eq; tea.
    intros x y [hty hbo] (hty' & hbo' & [hr] & [hn] & [hs]).
    rw /map_def_anon /=. f_equal; eauto using anonymize_eq.
  - (* CoFix *)
    f_equal. eapply map_All2_eq; tea.
    intros x y [hty hbo] (hty' & hbo' & [hr] & [hn] & [hs]).
    rw /map_def_anon /=. f_equal; eauto using anonymize_eq.
  - (* Prim *)
    depelim o; cbn in *; try reflexivity.
    destruct X as [Xty [Xdef Xval]].
    rw /mapu_array_model /=. do 2 f_equal.
    destruct a as [u ty def val], a' as [u' ty' def' val']; cbn in *; subst.
    rw (Xty _ _ e1) (Xdef _ _ e0)
      (map_All2_eq _ _ (fun x => nl x) val val' Xval a0) //.
    cbn. eauto.
  - f_equal; eauto.
  - f_equal; eauto.
  - (* string literal *)
    f_equal; eauto.
Qed.

Local Lemma nl_erased_context Γ Δ :
  eq_context_upto_names Γ Δ ->
  map (map_decl_anon nl) (erased_context Γ) = map (map_decl_anon nl) (erased_context Δ).
Proof.
  induction 1 as [|d d' Γ Δ e _ IH]; cbn; [done|].
  f_equal; [|done].
  destruct e as [na na' s T e|na na' s b T e];
    rw /map_decl_anon /=; now rw (anonymize_eq _ _ e).
Qed.

Lemma nl_skeleton_upto_names_gen t : forall  napp t',
  eq_term_upto_univ_napp empty_global_env eq eq  napp t t' ->
  nl (annotation_skeleton t) = nl (annotation_skeleton t').
Proof.
  induction t using term_forall_list_ind; intros  napp t' e; depelim e; cbn in *; subst;
    try reflexivity.
  - (* Evar *)
    f_equal. rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto.
  - (* Const *)
    f_equal. now apply cmp_universe_instance_eq.
  - (* Ind *)
    f_equal.
    + (* at the empty environment the variance is [AllEqual] *) now apply cmp_universe_instance_eq.
    + rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
  - (* Construct *)
    f_equal.
    + (* at the empty environment the variance is [AllEqual] *) now apply cmp_universe_instance_eq.
    + rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
  - (* Case *)
    destruct X as [Xpars [Xidx [Xctx Xret]]].
    destruct e as [hpars [hidx [[hsort] [[hinst] [hctx hret]]]]].
    rw /nl_predicate /=. f_equal.
    + f_equal.
      * rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
      * rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
      * now apply cmp_universe_instance_eq.
      * now apply nl_erased_context.
      * eauto.
    + eauto.
    + rw !map_map. eapply map_All2_eq; tea.
      intros x y [hcx hbx] [hcxy hbxy]. rw /nl_branch /=.
      f_equal; eauto using nl_erased_context.
  - (* Proj *)
    f_equal; eauto.
  - (* Fix *)
    f_equal. rw !map_map. eapply map_All2_eq; tea.
    intros x y [hty hbo] (hty' & hbo' & [hr] & [hn] & [hs]).
    rw /map_def_anon /map_def_su /=. f_equal; eauto using anonymize_eq.
  - (* CoFix *)
    f_equal. rw !map_map. eapply map_All2_eq; tea.
    intros x y [hty hbo] (hty' & hbo' & [hr] & [hn] & [hs]).
    rw /map_def_anon /map_def_su /=. f_equal; eauto using anonymize_eq.
  - (* Prim *)
    depelim o; cbn in *; try reflexivity.
    destruct X as [Xty [Xdef Xval]].
    rw /mapu_array_model /=. do 2 f_equal. rw /id !map_map.
    destruct a as [u ty def val], a' as [u' ty' def' val']; cbn in *; subst.
    rw (Xty _ _ e1) (Xdef _ _ e0)
      (map_All2_eq _ _ (fun x => nl (annotation_skeleton x)) val val' Xval a0) //.
    cbn. eauto.
  - (* Up: the skeleton erases the lift *)
    eauto.
  - (* arity lift: the skeleton erases it too *)
    eauto.
  - (* string literal *)
    f_equal; eauto.
Qed.

Lemma nl_skeleton_upto_names t t' :
  upto_names t t' -> nl (annotation_skeleton t) = nl (annotation_skeleton t').
Proof. apply nl_skeleton_upto_names_gen. Qed.

Lemma nl_subst_instance u t : nl (subst_instance u t) = subst_instance u (nl t).
Proof.
  unfold subst_instance; cbn.
  induction t using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate /=; f_equal; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch /=. f_equal. solve_all.
  - f_equal. rw !map_map. solve_all.
    rw /map_def_anon /map_def_su /=. f_equal; solve_all.
  - f_equal. rw !map_map. solve_all.
    rw /map_def_anon /map_def_su /=. f_equal; solve_all.
Qed.

(** ** Separating the checks for stability proofs

    The executable guard generates one reference. These projections let
    each proof transport only the observations relevant to its operation. *)
Definition expected_eliminator_layout (Σ : global_env) (defs : mfixpoint)
    : option mfixpoint :=
  match recover_eliminator_header Σ defs with
  | Some (mib, kn, u, s) => gen_elim_block mib kn u s
  | None => None
  end.

(** Compare the entire block to the expected syntax modulo binder names
    and annotations. Conversion plays no role in the comparison. *)
Definition check_eliminator_layout (Σ : global_env) (defs : mfixpoint) : bool :=
  match expected_eliminator_layout Σ defs with
  | Some canonical =>
    eqb_term (nl (tFix defs 0)) (nl (annotation_skeleton (tFix canonical 0)))
  | None => false
  end.

(** Recover and compare only the retained syntax. *)
Definition check_eliminator_shape (Σ : global_env) (defs : mfixpoint) : bool :=
  let shape := map skeleton_def defs in
  closedn 0 (tFix shape 0) && check_eliminator_layout Σ shape.

(** Use the same completed header as the shape check. *)
Definition check_block_result_sorts (Σ : global_env) (defs : mfixpoint) : bool :=
  match recover_eliminator_header Σ (map skeleton_def defs) with
  | Some (_, _, _, s) => forallb (check_result_sorts s) defs
  | None => false
  end.

(** Compare each component with the annotated generation of its block. *)
Definition check_model_layout (Σ : global_env_ext) (defs : mfixpoint) : bool :=
  match expected_eliminator_layout Σ.1 (map skeleton_def defs) with
  | Some canonical =>
    forallb2 check_component_model_view defs canonical
  | None => false
  end.

(** The three observations characterize acceptance. *)
Lemma check_fix_specification Σ Γ defs :
  check_fix Σ Γ defs =
  ((check_eliminator_shape Σ.1 defs && check_block_result_sorts Σ.1 defs) &&
   check_model_layout Σ defs).
Proof.
  unfold check_fix, check_eliminator_shape, check_eliminator_layout,
    check_model_layout, expected_eliminator_layout, check_block_result_sorts.
  destruct (closedn _ _); [|reflexivity].
  destruct (recover_eliminator_header _ _) as [[[[mib kn] u] target]|]; [|reflexivity].
  now destruct (gen_elim_block mib kn u target).
Qed.

(** A passing block is the canonical generated block up to the exact
    annotation and binder-name erasure used by the comparison. *)
Lemma check_fix_generated_layout_with_model (Σ : global_env_ext) Γ defs :
  check_fix Σ Γ defs ->
  ∑ kn mib u, ∑ s : sort, ∑ generated,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) ×
    gen_elim_block mib kn u s = Some generated ×
    nl (annotation_skeleton (tFix defs 0)) =
    nl (annotation_skeleton (tFix generated 0)) ×
    forallb (check_result_sorts s) defs ×
    forallb2 check_component_model_view defs generated.
Proof.
  unfold check_fix.
  set (shape := map skeleton_def defs).
  destruct (closedn 0 (tFix shape 0)); cbn [andb]; [|discriminate].
  destruct (recover_eliminator_header Σ.1 shape) as [[[[mib kn] u] s]|] eqn:header;
    [|discriminate].
  destruct (gen_elim_block mib kn u s) as [raw|] eqn:built; [|discriminate].
  move/andP => [/andP [shape_ok sorts] model_ok].
  have found : lookup_env Σ.1 kn = Some (InductiveDecl mib).
  { unfold recover_eliminator_header in header.
    destruct shape as [|def rest]; [discriminate header|].
    destruct (get_structural_domain def.(rarg) def.(dtype)) as [domain|];
      [|discriminate header].
    destruct domain; cbn beta iota zeta in header; try discriminate header.
    match type of header with
    | context [lookup_env Σ.1 ?owner] =>
      destruct (lookup_env Σ.1 owner) as [[constant|block]|] eqn:lookup; try discriminate
    end.
    destruct (nth_error (ind_bodies (guard_block_skeleton block)) 0) as [component|];
      [destruct component.(ind_kelim)|]; try discriminate.
    repeat match type of header with
    | context [let '(_, _) := ?pair in _] => destruct pair
    end.
    match type of header with
    | context [recover_eliminator_sort ?width def] =>
      destruct (recover_eliminator_sort width def)
    end; inversion header; subst; exact lookup. }
  exists kn, mib, u, s, raw.
  split; [exact found|]. split; [exact built|]. split; [|exact (sorts, model_ok)].
  apply eqb_eq. exact shape_ok.
Qed.

Lemma check_fix_generated_layout_with_sorts (Σ : global_env_ext) Γ defs :
  check_fix Σ Γ defs ->
  ∑ kn mib u, ∑ s : sort, ∑ generated,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) ×
    gen_elim_block mib kn u s = Some generated ×
    nl (annotation_skeleton (tFix defs 0)) =
    nl (annotation_skeleton (tFix generated 0)) ×
    forallb (check_result_sorts s) defs.
Proof.
  intros accepted.
  destruct (check_fix_generated_layout_with_model Σ Γ defs accepted)
    as (kn & mib & u & s & generated & declared & produced & shape & sorts & _).
  now exists kn, mib, u, s, generated.
Qed.

Lemma check_fix_generated_layout (Σ : global_env_ext) Γ defs :
  check_fix Σ Γ defs ->
  ∑ kn mib u, ∑ s : sort, ∑ generated,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) ×
    gen_elim_block mib kn u s = Some generated ×
    nl (annotation_skeleton (tFix defs 0)) =
    nl (annotation_skeleton (tFix generated 0)).
Proof.
  intros accepted.
  destruct (check_fix_generated_layout_with_sorts Σ Γ defs accepted)
    as (kn & mib & u & s & generated & declared & produced & shape & _).
  now exists kn, mib, u, s, generated.
Qed.

Lemma check_fix_extends (Σ Σ' : global_env_ext) Γ defs :
  lookup_agree Σ.1 Σ'.1 ->
  check_fix Σ Γ defs -> check_fix Σ' Γ defs.
Proof.
  intros [_ lookup _ _].
  unfold check_fix.
  set shape := map skeleton_def defs.
  have header : forall recovered, recover_eliminator_header Σ.1 shape = Some recovered ->
    recover_eliminator_header Σ'.1 shape = Some recovered.
  { intro recovered. unfold recover_eliminator_header. destruct shape as [|def rest]; [discriminate|].
    destruct (get_structural_domain def.(rarg) def.(dtype)) as [domain|]; [|discriminate].
    destruct domain; try discriminate.
    match goal with
    | |- context [lookup_env Σ.1 ?kn] =>
        destruct (lookup_env Σ.1 kn) as [decl|] eqn:found; [|discriminate]
    end.
    now rw (lookup _ _ found). }
  destruct (closedn 0 (tFix shape 0)); cbn [andb]; [|done].
  destruct (recover_eliminator_header Σ.1 shape) as [[[[mib kn] u] s]|] eqn:recovered; [|done].
  rw (header _ eq_refl).
  destruct (gen_elim_block mib kn u s) as [canonical|]; [|done].
  exact (fun h => h).
Qed.

Lemma check_fix_context Σ Γ Γ' defs :
  check_fix Σ Γ defs = check_fix Σ Γ' defs.
Proof. reflexivity. Qed.

#[export] Instance elim_guard_obligations_correct {cf : checker_flags} :
  @GuardObligationsCorrect cf elim_guard_checker.
Proof.
  constructor; try unfold GuardObligationsLookup; intros; try reflexivity; cbn;
    PCUICGuardObligations.constant_depth_laws.
Qed.

(** Unfinished arities cannot supply an eliminator layout. *)
Lemma check_fix_remove_arities (Σ : global_env_ext) kn md Γ defs :
  check_fix (arities_env Σ kn md) Γ defs -> check_fix Σ Γ defs.
Proof.
  unfold check_fix, recover_eliminator_header.
  destruct defs as [|def defs]; [done|].
  cbn [map].
  destruct (closedn 0 (tFix (skeleton_def def :: map skeleton_def defs) 0)); [|done].
  destruct (get_structural_domain (skeleton_def def).(rarg) (skeleton_def def).(dtype))
    as [domain|]; [|done].
  destruct domain; try done.
  unfold arities_env, lookup_env, add_global_decl; cbn.
  match goal with
  | |- context [eq_kername ?block kn] => destruct (eq_kername block kn); [|done]
  end.
  cbn [arities_decl guard_block_skeleton ind_bodies].
  destruct md.(ind_bodies); done.
Qed.

Lemma check_fix_complete (Σ : global_env_ext) kn md Γ defs :
  declared_minductive Σ kn md ->
  check_fix (arities_env Σ kn md) Γ defs -> check_fix Σ Γ defs.
Proof. intros _. apply check_fix_remove_arities. Qed.

(** All retained local references are bound by the eliminator's own telescope. *)
Lemma check_eliminator_shape_inst Σ defs σ :
  check_eliminator_shape Σ defs ->
  check_eliminator_shape Σ (inst_mfix defs σ).
Proof.
  unfold check_eliminator_shape.
  move/andP => [closed accepted].
  have unchanged := inst_closed0 (fun i => annotation_skeleton (σ i)) _ closed.
  change (tFix (inst_mfix (map skeleton_def defs)
    (fun i => annotation_skeleton (σ i))) 0 = tFix (map skeleton_def defs) 0) in unchanged.
  injection unchanged as unchanged.
  now rw skeleton_inst_mfix unchanged closed.
Qed.

Lemma structural_domain_nl rarg t :
  get_structural_domain rarg (nl t) = option_map nl (get_structural_domain rarg t).
Proof.
  induction t in rarg |- *; cbn; try reflexivity; try apply IHt; try apply IHt2.
  - destruct rarg; cbn; auto.
  - apply IHt3.
Qed.

Lemma decompose_prod_decls_nl ty s :
  decompose_prod_decls (nl ty) s =
    let '(ctx, head, r) := decompose_prod_decls ty s in (nlctx ctx, nl head, r).
Proof.
  induction ty in s |- *; cbn; try reflexivity; try apply IHty; try apply IHty2.
  - rw IHty2.
    match goal with
    | |- context [decompose_prod_decls ty2 ?sort] =>
      destruct (decompose_prod_decls ty2 sort) as [[ctx head] r]
    end.
    unfold nlctx. now rw map_app.
  - rw IHty3. destruct (decompose_prod_decls ty3 s) as [[ctx head] r].
    unfold nlctx. now rw map_app.
Qed.

Lemma eliminator_sort_nl n def :
  recover_eliminator_sort n (map_def_anon nl nl def) = recover_eliminator_sort n def.
Proof.
  unfold recover_eliminator_sort. cbn. rw decompose_prod_decls_nl.
  destruct (decompose_prod_decls (dtype def) (dsort def)) as [[ctx head] r].
  unfold nlctx. rw -map_rev nth_error_map.
  destruct (nth_error (List.rev ctx) n) as [motive|]; [|reflexivity].
  cbn. rw decompose_prod_decls_nl.
  destruct (decompose_prod_decls (decl_type motive) (decl_sort motive))
    as [[motive_ctx result] result_sort].
  destruct result; reflexivity.
Qed.

Local Lemma header_nl Σ defs :
  recover_eliminator_header Σ (nl_mfix defs) = recover_eliminator_header Σ defs.
Proof.
  unfold nl_mfix, recover_eliminator_header.
  destruct defs as [|def rest]; [reflexivity|].
  cbn [map map_def_anon rarg dtype].
  rw structural_domain_nl.
  destruct (get_structural_domain (rarg def) (dtype def)) as [domain|]; [|reflexivity].
  destruct domain; cbn [option_map nl]; try reflexivity.
  match goal with
  | |- context [lookup_env Σ ?kn] => destruct (lookup_env Σ kn) as [[cb|mib]|];
      try reflexivity
  end.
  destruct (nth_error (ind_bodies (guard_block_skeleton mib)) 0) as [idecl|];
    [|reflexivity].
  destruct (ind_kelim idecl); [|reflexivity].
  now rw eliminator_sort_nl.
Qed.

Lemma expected_eliminator_layout_nl Σ defs :
  expected_eliminator_layout Σ (nl_mfix defs) = expected_eliminator_layout Σ defs.
Proof. unfold expected_eliminator_layout. now rw header_nl. Qed.

Local Lemma test_context_k_nl (f : nat -> term -> bool) n Γ :
  onctx (fun t => forall k, f k (nl t) = f k t) Γ ->
  test_context_k f n (map (map_decl_anon nl) Γ) = test_context_k f n Γ.
Proof.
  induction 1 as [|d Γ [hb ht] _ IH]; cbn; [reflexivity|].
  rw length_map IH /test_decl /map_decl_anon /=. f_equal. f_equal; [|apply ht].
  destruct (decl_body d); cbn in *; [apply hb|reflexivity].
Qed.

Local Lemma forallb_map_All {A B} (f : B -> bool) (g : A -> B) (h : A -> bool) l :
  All (fun x => f (g x) = h x) l -> forallb f (map g l) = forallb h l.
Proof. induction 1; cbn; congruence. Qed.

Lemma closedn_nl k t : closedn k (nl t) = closedn k t.
Proof.
  induction t in k |- * using term_forall_list_ind; cbn; try congruence.
  all: try solve [rw ?forallb_map; solve_all; f_equal; solve_all].
  - destruct X as (Xpar & Xind & Xctx & Xret).
    rw /test_predicate_k /nl_predicate /= !length_map.
    rw (test_context_k_nl _ _ _ Xctx) Xret IHt.
    rw (forallb_map_All _ _ (closedn k) (pparams p)); [solve_all|].
    rw (forallb_map_All _ _ (closedn k) (pindices p)); [solve_all|].
    f_equal. apply forallb_map_All. solve_all.
    rw /test_branch_k /nl_branch /= length_map (test_context_k_nl _ _ _ a) b //.
    rw length_map //.
  - rw length_map. apply forallb_map_All. solve_all.
    rw /test_def /map_def_anon /=. f_equal; auto.
  - rw length_map. apply forallb_map_All. solve_all.
    rw /test_def /map_def_anon /=. f_equal; auto.
Qed.

Lemma check_eliminator_shape_upto_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_eliminator_shape Σ defs = check_eliminator_shape Σ defs'.
Proof.
  intros same.
  have named := nl_skeleton_upto_names _ _ same.
  have closed := f_equal (closedn 0) named.
  rw !closedn_nl in closed.
  injection named as named.
  change (nl_mfix (map skeleton_def defs) = nl_mfix (map skeleton_def defs')) in named.
  change (closedn 0 (tFix (map skeleton_def defs) 0) =
    closedn 0 (tFix (map skeleton_def defs') 0)) in closed.
  unfold check_eliminator_shape, check_eliminator_layout.
  rw closed -(expected_eliminator_layout_nl Σ (map skeleton_def defs))
    -(expected_eliminator_layout_nl Σ (map skeleton_def defs')) named.
  destruct (expected_eliminator_layout Σ (nl_mfix (map skeleton_def defs'))) as [generated|]; [|reflexivity].
  change (closedn 0 (tFix (map skeleton_def defs') 0) &&
      eqb_term (tFix (nl_mfix (map skeleton_def defs)) 0)
        (nl (annotation_skeleton (tFix generated 0))) =
    closedn 0 (tFix (map skeleton_def defs') 0) &&
      eqb_term (tFix (nl_mfix (map skeleton_def defs')) 0)
        (nl (annotation_skeleton (tFix generated 0)))).
  now rw named.
Qed.

Lemma eliminator_result_sort_inst ty σ s result :
  eliminator_result_sort ty s = Some result ->
  eliminator_result_sort (inst σ ty) s = Some result.
Proof.
  induction ty in σ, s |- *; cbn; try discriminate; auto.
Qed.

Lemma match_result_sort_inst body σ result :
  match_result_sort body = Some result ->
  match_result_sort (inst σ body) = Some result.
Proof.
  induction body in σ |- *; cbn; try discriminate; auto.
Qed.

Lemma check_result_sorts_inst s def σ σ' :
  check_result_sorts s def ->
  check_result_sorts s (map_def (inst σ) (inst σ') def).
Proof.
  unfold check_result_sorts. cbn [map_def map_def_su dtype dsort dbody].
  destruct (eliminator_result_sort _ _) as [result|] eqn:declared; [|done].
  destruct (match_result_sort _) as [result'|] eqn:body; [|done].
  now rw (eliminator_result_sort_inst _ σ _ _ declared)
    (match_result_sort_inst _ σ' _ body).
Qed.

Lemma check_block_result_sorts_map Σ defs defs' :
  (forall s, forallb (check_result_sorts s) defs ->
    forallb (check_result_sorts s) defs') ->
  map skeleton_def defs' = map skeleton_def defs ->
  check_block_result_sorts Σ defs ->
  check_block_result_sorts Σ defs'.
Proof.
  intros tests same. unfold check_block_result_sorts. rw same.
  destruct (recover_eliminator_header _ _) as [[[[? ?] ?] ?]|]; [apply tests|done].
Qed.

Lemma check_eliminator_shape_and_sorts_inst Σ defs σ :
  check_eliminator_shape Σ defs && check_block_result_sorts Σ defs ->
  check_eliminator_shape Σ (inst_mfix defs σ) &&
    check_block_result_sorts Σ (inst_mfix defs σ).
Proof.
  move/andP => [shape sorts]. apply/andP. split.
  - exact (check_eliminator_shape_inst Σ defs σ shape).
  - move: shape. unfold check_eliminator_shape. move/andP => [closed _].
    have unchanged := inst_closed0 (fun i => annotation_skeleton (σ i)) _ closed.
    change (tFix (inst_mfix (map skeleton_def defs)
      (fun i => annotation_skeleton (σ i))) 0 = tFix (map skeleton_def defs) 0) in unchanged.
    injection unchanged as unchanged.
    have same : map skeleton_def (inst_mfix defs σ) = map skeleton_def defs.
    { now rw skeleton_inst_mfix unchanged. }
    eapply check_block_result_sorts_map; [|exact same|exact sorts].
    intros s. unfold inst_mfix. rw forallb_map.
    intros hall. apply forallb_forall. intros def member.
    apply check_result_sorts_inst.
    exact (proj1 (forallb_forall _ _) hall def member).
Qed.

Local Lemma result_sort_upto_names ty (pb : conv_pb) napp ty' s :
  eq_term_upto_univ_napp empty_global_env eq eq napp ty ty' ->
  eliminator_result_sort ty s = eliminator_result_sort ty' s.
Proof.
  induction ty in pb, napp, ty', s |- *; intros eqty; depelim eqty;
    cbn in *; subst; eauto.
Qed.

Local Lemma match_sort_upto_names body (pb : conv_pb) napp body' :
  eq_term_upto_univ_napp empty_global_env eq eq napp body body' ->
  match_result_sort body = match_result_sort body'.
Proof.
  induction body in pb, napp, body' |- *; intros eqbody; depelim eqbody;
    cbn in *; subst; eauto.
  destruct e as [_ [_ [[same] _]]]. now rw same.
Qed.

Local Lemma check_block_result_sorts_upto_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_block_result_sorts Σ defs = check_block_result_sorts Σ defs'.
Proof.
  intros named.
  have metadata := nl_skeleton_upto_names _ _ named.
  injection metadata as metadata.
  change (nl_mfix (map skeleton_def defs) = nl_mfix (map skeleton_def defs')) in metadata.
  have tests : forall s, forallb (check_result_sorts s) defs =
    forallb (check_result_sorts s) defs'.
  { depelim named. intros s.
    match goal with
    | [ H : eq_mfixpoint _ _ _ _ |- _ ] =>
      unfold eq_mfixpoint in H;
      clear metadata;
      induction H as [|d d' ds ds' agreement _ IH]
    end; [reflexivity|].
    destruct agreement as [type [body [_ [_ [declared_sort]]]]].
    change (check_result_sorts s d && forallb (check_result_sorts s) ds =
      check_result_sorts s d' && forallb (check_result_sorts s) ds').
    rw IH. f_equal. unfold check_result_sorts.
    rw declared_sort.
    rw (match_sort_upto_names _ Conv _ _ body).
    now rw (result_sort_upto_names _ Conv _ _ _ type). }
  unfold check_block_result_sorts.
  rw -(header_nl Σ (map skeleton_def defs)) -(header_nl Σ (map skeleton_def defs')) metadata.
  destruct (recover_eliminator_header _ _) as [[[[? ?] ?] ?]|]; [apply tests|reflexivity].
Qed.

Lemma check_eliminator_shape_and_sorts_upto_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  (check_eliminator_shape Σ defs && check_block_result_sorts Σ defs) =
  (check_eliminator_shape Σ defs' && check_block_result_sorts Σ defs').
Proof.
  intros named.
  rw (check_eliminator_shape_upto_names _ _ _ _ named).
  f_equal. apply (check_block_result_sorts_upto_names _ _ _ _ named).
Qed.

Lemma model_sort_view_rename f t :
  model_sort_view (rename f t) = rename f (model_sort_view t).
Proof.
  induction t in f |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_shift,
      map_branch_shift, map_branches, map_branch in *;
    cbn in *; autorewrite with map;
    try solve [f_equal; solve_all]; try reflexivity.
  - destruct X as [params [indices [ctx result]]].
    f_equal; solve_all; rw ?length_map; eauto.
    f_equal; solve_all.
Qed.

Lemma model_sort_view_lift n k t :
  model_sort_view (lift n k t) = lift n k (model_sort_view t).
Proof. now rw !lift_rename model_sort_view_rename. Qed.

Lemma model_sort_view_upto_names t : forall (pb : conv_pb) napp t',
  eq_term_upto_univ_napp empty_global_env eq eq napp t t' ->
  model_sort_view t = model_sort_view t'.
Proof.
  induction t using term_forall_list_ind; intros pb napp t' named;
    depelim named; cbn in *; subst; try reflexivity;
    try solve [eapply IHt; eassumption | eapply IHt2; eassumption].
  - f_equal; eauto.
  - f_equal; eauto.
  - f_equal; eauto.
  - f_equal; eauto.
  - f_equal. now apply cmp_universe_instance_eq.
  - f_equal; [now apply cmp_universe_instance_eq|].
    eapply map_All2_eq; tea. eauto.
  - f_equal; [now apply cmp_universe_instance_eq|].
    eapply map_All2_eq; tea. eauto.
  - destruct X as [Xpars [Xidx [Xctx Xret]]].
    destruct e as [hpars [hidx [[hsort] [[hinst] [hctx hret]]]]].
    unfold map_branches. cbn. rw hsort (cmp_universe_instance_eq _ _ hinst). f_equal.
    + f_equal; eapply map_All2_eq; tea; eauto.
    + eauto.
    + eapply map_All2_eq; tea. intros b b' [hcx hbx] [hcxy hbxy].
      unfold map_branch. cbn. f_equal; [|eauto].
      have constant (Γ Δ : context) (d : context_decl) :
        #|Γ| = #|Δ| -> map (fun _ => d) Γ = map (fun _ => d) Δ.
      { induction Γ as [|entry Γ ih] in Δ |- *; destruct Δ as [|entry' Δ];
          cbn; try discriminate; [reflexivity|].
        injection 1 as len. now rw (ih Δ len). }
      exact (constant _ _ _ (All2_length hcxy)).
  - f_equal; eauto.
  - f_equal. eapply map_All2_eq; tea.
    intros d d' [ih_ty ih_body] [ty [body _]]. cbn.
    f_equal; eauto.
  - f_equal; eauto.
Qed.

(** The binder prefix read by the model is a projection of the model view. *)
Fixpoint projected_eliminator_prefix (body : term) : list term :=
  match body with
  | tLambda na s sb A T tail =>
      tLambda na s sb A T (tSort sProp) :: projected_eliminator_prefix tail
  | tLetIn na s value A tail cache =>
      tLetIn na s value A (tSort sProp) cache :: projected_eliminator_prefix tail
  | _ => []
  end.

Lemma eliminator_prefix_model_view_of_projected body :
  eliminator_prefix_model_view body =
  projected_eliminator_prefix (model_sort_view body).
Proof.
  induction body; cbn; try reflexivity; try assumption.
  - now rw IHbody3.
  - now rw IHbody3.
Qed.

Local Lemma eliminator_prefix_model_view_upto_names t t' :
  eq_term_upto_univ_napp empty_global_env eq eq 0 t t' ->
  eliminator_prefix_model_view t = eliminator_prefix_model_view t'.
Proof.
  intros named. rw !eliminator_prefix_model_view_of_projected.
  now rw (model_sort_view_upto_names _ Conv _ _ named).
Qed.

Local Lemma eliminator_body_model_view_upto_names t : forall (pb : conv_pb) napp t',
  eq_term_upto_univ_napp empty_global_env eq eq napp t t' ->
  eliminator_body_model_view t = eliminator_body_model_view t'.
Proof.
  induction t using term_forall_list_ind; intros pb napp t' named;
    depelim named; cbn in *; subst; try reflexivity;
    try solve [match goal with
    | H : forall _ _ _, _ -> eliminator_body_model_view _ = _ |- _ =>
      eapply (H Conv); eassumption
    end].
  - match goal with
    | H : eq_term_upto_univ_napp _ _ _ _ _ _ |- _ =>
      progress rw (model_sort_view_upto_names _ Conv _ _ H)
    end.
    match goal with
    | ih : forall _ _ _, _ -> eliminator_body_model_view _ = _ |- _ =>
      progress rw (ih Conv _ _ ltac:(eassumption))
    end.
    reflexivity.
  - f_equal. eapply map_All2_eq; tea.
    intros b b' _ [ctx body]. now apply (model_sort_view_upto_names _ Conv _ _ body).
Qed.

Local Lemma expected_model_eliminator_upto_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  expected_eliminator_layout Σ (map skeleton_def defs) = expected_eliminator_layout Σ (map skeleton_def defs').
Proof.
  intros named.
  have metadata := nl_skeleton_upto_names _ _ named.
  injection metadata as metadata.
  change (nl_mfix (map skeleton_def defs) = nl_mfix (map skeleton_def defs')) in metadata.
  now rw -(expected_eliminator_layout_nl Σ (map skeleton_def defs))
    -(expected_eliminator_layout_nl Σ (map skeleton_def defs')) metadata.
Qed.

Lemma check_fix_upto_names Σ Γ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_fix Σ Γ defs = check_fix Σ Γ defs'.
Proof.
  intros named. rewrite !check_fix_specification.
  rw (check_eliminator_shape_and_sorts_upto_names _ _ _ _ named).
  unfold check_model_layout. rw (expected_model_eliminator_upto_names _ _ _ _ named).
  destruct (expected_eliminator_layout Σ.1 (map skeleton_def defs')) as [canonical|]; [|reflexivity].
  f_equal. depelim named.
  match goal with
  | H : eq_mfixpoint _ _ _ _ |- _ =>
    unfold eq_mfixpoint in H;
    induction H as [|d d' ds ds' agreement _ ih] in canonical |- *
  end; destruct canonical as [|c cs]; try reflexivity.
  destruct agreement as [type [body _]].
  cbn [forallb2]. rw ih.
  unfold check_component_model_view.
  now rw (model_sort_view_upto_names _ Conv _ _ type)
    (eliminator_body_model_view_upto_names _ Conv _ _ body)
    (eliminator_prefix_model_view_upto_names _ _ body).
Qed.

(** Every preservation law is vacuous for the rejecting CoFix checker. *)
Lemma elim_cofix_guard_correct {cf : checker_flags} :
  @GuardFixCofixCorrect cf elim_guard_checker CoFix (fun _ _ _ => False).
Proof. constructor; intros; assumption. Qed.

Lemma structural_domain_subst_instance v ty : forall rarg,
  get_structural_domain rarg (subst_instance v ty) =
  option_map (subst_instance v) (get_structural_domain rarg ty).
Proof.
  induction ty; intros rarg; cbn; try reflexivity; try apply IHty; try apply IHty2.
  - destruct rarg; [reflexivity|auto].
  - auto.
Qed.

Local Lemma motive_at_subst_instance v (Γ : context) n :
  nth_error (List.rev (subst_instance v Γ)) n =
  option_map (subst_instance v) (nth_error (List.rev Γ) n).
Proof.
  change (subst_instance v Γ) with (map (subst_instance v) Γ).
  now rw -map_rev nth_error_map.
Qed.

Lemma eliminator_sort_subst_instance v n (def : BasicAst.def sort term) :
  recover_eliminator_sort n (map_def_su (subst_instance v) (subst_instance v) (subst_instance v) def) =
  option_map (subst_instance v) (recover_eliminator_sort n def).
Proof.
  unfold recover_eliminator_sort.
  cbn [map_def_su dtype dsort].
  rw decompose_prod_decls_subst_instance.
  destruct (decompose_prod_decls def.(dtype) def.(dsort)) as [[ctx head] result_sort].
  cbn zeta. rw motive_at_subst_instance.
  destruct (nth_error (List.rev ctx) n) as [motive|]; [|reflexivity].
  cbn [option_map].
  change ((subst_instance v motive).(decl_type)) with (subst_instance v motive.(decl_type)).
  change ((subst_instance v motive).(decl_sort)) with (subst_instance v motive.(decl_sort)).
  rw decompose_prod_decls_subst_instance.
  destruct (decompose_prod_decls motive.(decl_type) motive.(decl_sort)) as [[params body] s].
  destruct body; reflexivity.
Qed.

(** The inferred universe instance and motive sort are substituted along with
    the block. The lookup stays in the same global declarations. *)
Local Lemma header_subst_instance v Σ defs :
  recover_eliminator_header Σ (subst_instance_mfix defs v) =
  option_map (fun '(mib, kn, u, s) =>
    (mib, kn, subst_instance v u, subst_instance_sort v s)) (recover_eliminator_header Σ defs).
Proof.
  unfold subst_instance_mfix, recover_eliminator_header.
  destruct defs as [|def rest]; [reflexivity|].
  cbn [map map_def_su rarg dtype].
  rw structural_domain_subst_instance.
  destruct (get_structural_domain def.(rarg) def.(dtype)) as [domain|]; [|reflexivity].
  destruct domain; cbv beta iota delta [option_map Universes.subst_instance
    PCUICAst.PCUICTerm.subst_instance_constr PCUICAst.subst_instance_constr]; try reflexivity.
  match goal with
  | |- context [lookup_env Σ ?kn] =>
    destruct (lookup_env Σ kn) as [[cb|mib]|]; try reflexivity
  end.
  destruct (nth_error (ind_bodies (guard_block_skeleton mib)) 0) as [idecl|];
    [|reflexivity].
  destruct (ind_kelim idecl); [|reflexivity].
  rw eliminator_sort_subst_instance.
  now destruct (recover_eliminator_sort _ def).
Qed.

Lemma expected_eliminator_layout_subst_instance v Σ defs :
  expected_eliminator_layout Σ (subst_instance_mfix defs v) =
    option_map (fun block => subst_instance_mfix block v) (expected_eliminator_layout Σ defs).
Proof.
  unfold expected_eliminator_layout. rw header_subst_instance.
  destruct (recover_eliminator_header _ _) as [[[[? ?] ?] ?]|]; [apply gen_elim_block_subst_instance|reflexivity].
Qed.

Lemma check_eliminator_shape_subst_instance v Σ defs :
  check_eliminator_shape Σ defs ->
  check_eliminator_shape Σ (subst_instance_mfix defs v).
Proof.
  unfold check_eliminator_shape, check_eliminator_layout.
  move/andP => [closed accepted]. apply/andP.
  rw skeleton_subst_instance_mfix.
  set block := map skeleton_def defs in closed, accepted |- *.
  split.
  - change (closedn 0 (subst_instance v (tFix block 0)) = true).
    now rw closedn_subst_instance.
  - rw expected_eliminator_layout_subst_instance.
    destruct (expected_eliminator_layout Σ block) as [generated|]; [|discriminate].
    change (is_true (eqb_term (nl (subst_instance v (tFix block 0)))
      (nl (annotation_skeleton (subst_instance v (tFix generated 0)))))).
    rw annotation_skeleton_subst_instance !(nl_subst_instance v).
    apply (introP (eqb_term_spec _ _)). apply f_equal.
    exact (eqb_term_spec _ _ accepted).
Qed.

Local Lemma result_sort_subst_instance v ty s :
  eliminator_result_sort (subst_instance v ty) (subst_instance_sort v s) =
  option_map (subst_instance_sort v) (eliminator_result_sort ty s).
Proof. induction ty in s |- *; cbn; auto. Qed.

Local Lemma match_sort_subst_instance v body :
  match_result_sort (subst_instance v body) =
  option_map (subst_instance_sort v) (match_result_sort body).
Proof. induction body; cbn; auto. Qed.

Local Lemma check_result_sorts_subst_instance v s def :
  check_result_sorts (subst_instance_sort v s)
    (map_def_su (subst_instance v) (subst_instance v) (subst_instance v) def) =
  check_result_sorts s def.
Proof.
  unfold check_result_sorts. cbn [map_def_su dtype dsort dbody].
  rw result_sort_subst_instance match_sort_subst_instance.
  destruct (eliminator_result_sort _ _) as [result|]; [|reflexivity].
  destruct (match_result_sort _) as [match_sort|]; [|reflexivity].
  destruct s, result, match_sort; reflexivity.
Qed.

Local Lemma check_block_result_sorts_subst_instance v Σ defs :
  check_block_result_sorts Σ (subst_instance_mfix defs v) =
  check_block_result_sorts Σ defs.
Proof.
  have tests s : forallb (check_result_sorts (subst_instance_sort v s))
    (subst_instance_mfix defs v) = forallb (check_result_sorts s) defs.
  { unfold subst_instance_mfix. rw forallb_map.
    apply forallb_ext. intros def. apply check_result_sorts_subst_instance. }
  unfold check_block_result_sorts. rw skeleton_subst_instance_mfix header_subst_instance.
  destruct (recover_eliminator_header _ _) as [[[[? ?] ?] ?]|]; [apply tests|reflexivity].
Qed.

Lemma check_eliminator_shape_and_sorts_subst_instance v Σ defs :
  check_eliminator_shape Σ defs && check_block_result_sorts Σ defs ->
  check_eliminator_shape Σ (subst_instance_mfix defs v) &&
    check_block_result_sorts Σ (subst_instance_mfix defs v).
Proof.
  move/andP => [shape sorts]. apply/andP. split.
  - exact (check_eliminator_shape_subst_instance v Σ defs shape).
  - now rw (check_block_result_sorts_subst_instance v Σ defs).
Qed.

(** The generated comparison block uses the declaration in the original
    environment. Its recovered instance and target sort follow substitution. *)
Local Lemma expected_model_eliminator_subst_instance v Σ defs :
  expected_eliminator_layout Σ (map skeleton_def (subst_instance_mfix defs v)) =
  option_map (fun block => subst_instance_mfix block v)
    (expected_eliminator_layout Σ (map skeleton_def defs)).
Proof.
  rw skeleton_subst_instance_mfix.
  apply expected_eliminator_layout_subst_instance.
Qed.

Local Lemma model_sort_view_up k s s' :
  (forall j, model_sort_view (s j) = s' j) ->
  forall i, model_sort_view (up k s i) = up k s' i.
Proof.
  intros agreement i. unfold up. destruct (k <=? i); [now rw model_sort_view_rename agreement|reflexivity].
Qed.

Local Lemma model_sort_view_inst_gen s s' t :
  (forall i, model_sort_view (s i) = s' i) ->
  model_sort_view (inst s t) = inst s' (model_sort_view t).
Proof.
  induction t in s, s' |- * using term_forall_list_ind; intros related; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_shift,
      map_branch_shift, map_branches, map_branch in *;
    cbn in *; autorewrite with map;
    try solve [f_equal; solve_all; eauto using model_sort_view_up];
    try reflexivity.
  - destruct X as [params [indices [ctx result]]].
    f_equal; solve_all; rw ?length_map; eauto using model_sort_view_up.
    f_equal; solve_all; eauto using model_sort_view_up.
    f_equal. eauto using model_sort_view_up.
    all: try solve [match goal with H : forall _ _, _ -> _ |- _ =>
      eapply H; eauto using model_sort_view_up end].
  - rw ?length_map. f_equal; solve_all; eauto using model_sort_view_up.
    all: f_equal; solve_all; eauto using model_sort_view_up.
Qed.

Fixpoint projected_eliminator_body (body : term) : list term * list term :=
  match body with
  | tLambda _ _ _ _ _ tail => projected_eliminator_body tail
  | tLetIn _ _ value _ tail _ =>
      let '(lets, branches) := projected_eliminator_body tail in
      (value :: lets, branches)
  | tCase _ _ _ branches => ([], map bbody branches)
  | _ => ([], [])
  end.

Lemma eliminator_body_model_view_of_projected body :
  eliminator_body_model_view body =
  projected_eliminator_body (model_sort_view body).
Proof.
  induction body; cbn; try reflexivity; try assumption.
  - now rw IHbody3.
  - unfold map_branches. rw map_map. reflexivity.
Qed.

Local Lemma model_sort_view_closed k t :
  closedn k (annotation_skeleton t) -> closedn k (model_sort_view t).
Proof.
  induction t using term_forall_list_ind in k |- *;
    cbn [annotation_skeleton model_sort_view closedn];
    try solve [intros cl; exact cl|intros _; reflexivity].
  all: try solve [rw !andb_and; intuition eauto].
  all: try solve [rw !forallb_map; intros cl;
    apply All_forallb; apply forallb_All in cl; solve_all].
  - destruct X as [params [indices [ctx result]]].
    move/andP => [/andP [cp ct] cb].
    apply/andP. split.
    + apply/andP. split; [|exact (IHt _ ct)].
      unfold test_predicate_k in cp |- *.
      move/andP: cp => [/andP [/andP [/andP [_ cl_params] cl_indices] _] _].
      cbn [pparams pcontext pindices preturn test_context_k].
      rw !Bool.andb_true_r !forallb_map. apply/andP. split.
      * apply All_forallb. rw forallb_map in cl_params. apply forallb_All in cl_params. solve_all.
      * apply All_forallb. rw forallb_map in cl_indices. apply forallb_All in cl_indices. solve_all.
    + unfold test_branches_k in cb |- *. apply forallb_All in cb.
      unfold map_branches, map_branch. apply All_forallb. solve_all.
      unfold test_branch_k in *. cbn [pparams bcontext bbody] in *.
      rw length_map. move/andP: b => [_ cl_body].
      rw /erased_context length_map in cl_body.
      apply/andP. split.
      * generalize #|map model_sort_view (pparams p)| as n.
        match goal with |- context [bcontext ?branch] => generalize (bcontext branch) as Γ end.
        intros Γ n. induction Γ in n |- *; cbn [map test_context_k test_decl
          vass decl_body decl_type option_default closedn]; [reflexivity|].
        now rw Bool.andb_true_r.
      * rw length_map. exact (b0 _ cl_body).
  - rw !length_map ?forallb_map.
    intros cl. apply All_forallb. apply forallb_All in cl. solve_all.
    unfold test_def, map_def_su in *. cbn [dtype dbody] in *.
    match goal with H : is_true (_ && _) |- _ => move/andP: H => [cl_type cl_body] end.
    apply/andP; split; eauto.
  - exact (IHt k).
  - exact (IHt2 k).
  - exact (IHt k).
Qed.

Local Lemma model_sort_view_inst_closed s k t :
  closedn k (annotation_skeleton t) ->
  model_sort_view (inst (up k s) t) = model_sort_view t.
Proof.
  intros closed.
  epose proof (model_sort_view_inst_gen (up k s) _ t
    (model_sort_view_up k s _ (fun _ => eq_refl))) as commute.
  rw commute.
  eapply eq_trans; [eapply inst_ext; apply up_Upn|].
  apply PCUICRenameConv.inst_closed. now apply model_sort_view_closed.
Qed.

Local Lemma model_sort_view_inst_closed0 s t :
  closedn 0 (annotation_skeleton t) ->
  model_sort_view (inst s t) = model_sort_view t.
Proof.
  intros closed. rw (model_sort_view_inst_gen s _ t (fun _ => eq_refl)).
  apply inst_closed0. now apply model_sort_view_closed.
Qed.

Local Lemma check_model_views_inst n s defs canonical :
  forallb (fun d => closedn 0 (annotation_skeleton d.(dtype)) &&
    closedn n (annotation_skeleton d.(dbody))) defs ->
  forallb2 (check_component_model_view)
    (map (map_def (inst s) (inst (up n s))) defs) canonical =
  forallb2 (check_component_model_view) defs canonical.
Proof.
  induction defs as [|d defs ih] in canonical |- *;
    destruct canonical as [|c canonical]; try reflexivity.
  cbn [map forallb forallb2]. move/andP => [/andP [ty body] rest].
  rw (ih _ rest). unfold check_component_model_view.
  cbn [map_def map_def_su dtype dbody].
  rw !eliminator_body_model_view_of_projected !eliminator_prefix_model_view_of_projected.
  now rw (model_sort_view_inst_closed0 _ _ ty) (model_sort_view_inst_closed _ _ _ body).
Qed.

Local Lemma expected_model_eliminator_skeleton_eq Σ defs defs' :
  map skeleton_def defs = map skeleton_def defs' ->
  expected_eliminator_layout Σ (map skeleton_def defs) = expected_eliminator_layout Σ (map skeleton_def defs').
Proof.
  intros same. now rw same.
Qed.

Lemma check_fix_inst Σ Γ Γ' defs σ :
  check_fix Σ Γ defs -> check_fix Σ Γ' (inst_mfix defs σ).
Proof.
  rewrite !check_fix_specification.
  move/andP => [syntax model]. apply/andP. split.
  - exact (check_eliminator_shape_and_sorts_inst _ _ _ syntax).
  - move/andP: syntax => [shape _].
    move/andP: shape => [closed _].
    have unchanged := inst_closed0 (fun i => annotation_skeleton (σ i)) _ closed.
    change (tFix (inst_mfix (map skeleton_def defs)
      (fun i => annotation_skeleton (σ i))) 0 = tFix (map skeleton_def defs) 0) in unchanged.
    injection unchanged as unchanged.
    have same : map skeleton_def (inst_mfix defs σ) = map skeleton_def defs.
    { now rw skeleton_inst_mfix unchanged. }
    unfold check_model_layout in *. rw (expected_model_eliminator_skeleton_eq _ _ _ same).
    destruct (expected_eliminator_layout Σ.1 (map skeleton_def defs)) as [canonical|]; [|done].
    unfold inst_mfix at 1.
    change (forallb (test_def (closedn 0) (closedn (#|map skeleton_def defs| + 0)))
      (map skeleton_def defs) = true) in closed.
    rw length_map Nat.add_0_r forallb_map in closed.
    now rw (check_model_views_inst _ _ _ _ closed).
Qed.

Local Lemma model_sort_flag_subst_instance v s :
  (if Sort.is_propositional (subst_instance_sort v s) then sProp else Sort.type0) =
  subst_instance_sort v (if Sort.is_propositional s then sProp else Sort.type0).
Proof. destruct s; try reflexivity; symmetry; apply subst_instance_sort_type0. Qed.

Local Lemma model_sort_view_subst_instance v t :
  model_sort_view (subst_instance v t) = subst_instance v (model_sort_view t).
Proof.
  induction t using term_forall_list_ind;
    cbn [subst_instance PCUICAst.PCUICTerm.subst_instance_constr
      PCUICAst.subst_instance_constr model_sort_view] in *;
    autorewrite with map;
    try solve [reflexivity];
    try solve [rw model_sort_flag_subst_instance; f_equal; solve_all].
  all: try solve [f_equal; solve_all].
  - destruct X as [params [indices [ctx result]]].
    unfold map_branches, map_predicate, map_branch.
    cbn [pparams pindices pcontext psort puinst preturn bcontext bbody].
    rw model_sort_flag_subst_instance !map_map.
    f_equal; solve_all.
    all: f_equal; solve_all.
  - unfold map_def_su. cbn. f_equal; solve_all.
    all: f_equal; solve_all.
Qed.

Local Definition subst_instance_body_views v (p : list term * list term) :=
  (map (subst_instance v) p.1, map (subst_instance v) p.2).

Local Lemma eliminator_body_model_view_subst_instance v t :
  eliminator_body_model_view (subst_instance v t) =
  subst_instance_body_views v (eliminator_body_model_view t).
Proof.
  rw !eliminator_body_model_view_of_projected model_sort_view_subst_instance.
  generalize (model_sort_view t) as body. intros body.
  induction body; cbn [subst_instance PCUICAst.PCUICTerm.subst_instance_constr
    PCUICAst.subst_instance_constr projected_eliminator_body] in *; try reflexivity.
  - exact IHbody3.
  - rw IHbody3. now destruct (projected_eliminator_body body3).
  - unfold subst_instance_body_views. cbn [fst snd map].
    now rw !map_map.
Qed.

Local Lemma eliminator_prefix_model_view_subst_instance v t :
  eliminator_prefix_model_view (subst_instance v t) =
  map (subst_instance v) (eliminator_prefix_model_view t).
Proof.
  rw !eliminator_prefix_model_view_of_projected model_sort_view_subst_instance.
  generalize (model_sort_view t) as body. intros body.
  induction body; cbn [subst_instance PCUICAst.PCUICTerm.subst_instance_constr
    PCUICAst.subst_instance_constr projected_eliminator_prefix map] in *; try reflexivity.
  - now rw IHbody3.
  - now rw IHbody3.
Qed.

Local Lemma compare_model_views_subst_instance v t t' :
  eqb_term t t' = true ->
  eqb_term (subst_instance v t) (subst_instance v t') = true.
Proof. intro checked. apply (introP (eqb_term_spec _ _)).
  exact (f_equal (subst_instance v) (eqb_term_spec _ _ checked)). Qed.

Local Lemma check_component_model_view_subst_instance v d c :
  check_component_model_view d c ->
  check_component_model_view
    (map_def_su (subst_instance v) (subst_instance v) (subst_instance v) d)
    (map_def_su (subst_instance v) (subst_instance v) (subst_instance v) c).
Proof.
  unfold check_component_model_view; cbn [map_def_su dtype dbody].
  rw !model_sort_view_subst_instance !eliminator_body_model_view_subst_instance
    !eliminator_prefix_model_view_subst_instance.
  destruct (eliminator_body_model_view d.(dbody)) as [dlets dbranches].
  destruct (eliminator_body_model_view c.(dbody)) as [clets cbranches].
  cbn [subst_instance_body_views fst snd].
  move/andP => [/andP [/andP [types lets] branches] prefix].
  have compare := compare_model_views_subst_instance v.
  have lists xs ys : forallb2 (eqb_term) xs ys = true ->
      forallb2 (eqb_term) (map (subst_instance v) xs)
        (map (subst_instance v) ys) = true.
  { intros checked. rw forallb2_map.
    apply All2_forallb2. apply forallb2_All2 in checked.
    eapply All2_impl; [exact checked|]. intros x y [same]. constructor. exact (compare x y same). }
  now rw (compare _ _ types) (lists _ _ lets) (lists _ _ branches) (lists _ _ prefix).
Qed.

Local Lemma check_model_view_block_subst_instance v defs raw :
  forallb2 (check_component_model_view) defs raw ->
  forallb2 (check_component_model_view) (subst_instance_mfix defs v)
    (subst_instance_mfix raw v).
Proof.
  unfold subst_instance_mfix. rw forallb2_map.
  induction defs in raw |- *; destruct raw; try discriminate; try reflexivity.
  cbn [forallb2]. move/andP => [component_ok remaining_ok]. apply/andP; split.
  - exact (check_component_model_view_subst_instance v _ _ component_ok).
  - now apply IHdefs.
Qed.

Lemma check_fix_rename Σ Γ Γ' defs f :
  check_fix Σ Γ defs -> check_fix Σ Γ' (rename_mfix defs f).
Proof.
  have same : rename_mfix defs f = inst_mfix defs (ren f).
  { unfold rename_mfix, inst_mfix. apply map_ext. intro fi.
    unfold map_def. f_equal.
    - apply rename_inst.
    - rw rename_inst. apply inst_ext. intro i. symmetry. apply ren_shiftn. }
  rw same. apply check_fix_inst.
Qed.

Lemma check_fix_subst_instance {cf : checker_flags}
    (Σ : global_env_ext) Γ defs v univs :
  check_fix Σ Γ defs ->
  check_fix (Σ.1, univs) (subst_instance v Γ) (subst_instance_mfix defs v).
Proof.
  rewrite !check_fix_specification.
  move/andP => [syntax model]. apply/andP. split.
  - exact (check_eliminator_shape_and_sorts_subst_instance _ _ _ syntax).
  - change (check_model_layout (Σ.1, univs) (subst_instance_mfix defs v) = true).
    unfold check_model_layout in *. cbn [fst]. rw expected_model_eliminator_subst_instance.
    destruct (expected_eliminator_layout Σ.1 (map skeleton_def defs)) as [canonical|]; [|done].
    now apply check_model_view_block_subst_instance.
Qed.

(** Raising a declared type preserves every observation made by the guard.
    Only the outer universe lift is removed; sort flags inside the telescope
    remain subject to the model-view checks. *)
Local Lemma check_result_sorts_up target upper d :
  check_result_sorts target (up_def upper d) = check_result_sorts target d.
Proof. reflexivity. Qed.

Local Lemma check_component_model_view_up upper d canonical :
  check_component_model_view (up_def upper d) canonical =
  check_component_model_view d canonical.
Proof. reflexivity. Qed.

Lemma check_fix_raise Σ Γ defs raised :
  raised_mfix defs raised -> check_fix Σ Γ defs -> check_fix Σ Γ raised.
Proof.
  intros raising.
  have skeletons := raised_mfix_skeleton defs raised raising.
  have sorts target : forallb (check_result_sorts target) defs =
      forallb (check_result_sorts target) raised.
  { clear skeletons. induction raising as [|d e ds es head tail IH]; cbn [forallb]; [reflexivity|].
    destruct head as [-> | [upper ->]];
      now rw ?check_result_sorts_up ?check_component_model_view_up -IH. }
  have models canonical :
      forallb2 check_component_model_view defs canonical =
      forallb2 check_component_model_view raised canonical.
  { clear skeletons sorts. induction raising as [|d e ds es head tail IH] in canonical |- *; destruct canonical; cbn [forallb2]; try reflexivity.
    destruct head as [-> | [upper ->]];
      now rw ?check_result_sorts_up ?check_component_model_view_up -IH. }
  unfold check_fix. rw -skeletons.
  destruct (recover_eliminator_header Σ.1 (map skeleton_def defs)) as [[[[mib kn] u] target]|];
    [|exact (fun h => h)].
  destruct (gen_elim_block mib kn u target) as [canonical|]; [|exact (fun h => h)].
  rw -(sorts target) -(models canonical). exact (fun h => h).
Qed.

(** The guard laws preserve the syntax and sort flags read by the model. *)
Lemma elim_guard_checker_correct {cf : checker_flags} :
  @GuardCheckerCorrect cf elim_guard_checker.
Proof.
  constructor.
  - constructor.
    + exact check_fix_raise.
    + intros Σ Γ defs defs' focus names accepted.
      change (check_fix Σ Γ defs' = true).
      now rw -(check_fix_upto_names Σ Γ defs defs' focus names).
    + intros Σ Σ' Γ defs agree accepted.
      exact (check_fix_extends Σ Σ' Γ defs agree accepted).
    + exact check_fix_complete.
    + intros flags Σ Γ Γ' defs _ accepted.
      change (check_fix Σ Γ' defs = true).
      now rw -(check_fix_context Σ Γ Γ' defs).
    + intros flags Σ Γ defs u univs _ accepted.
      exact (@check_fix_subst_instance flags Σ Γ defs u univs accepted).
    + intros flags pc Σ wfΣ Γ Δ defs σ _ accepted.
      exact (check_fix_inst Σ Δ Γ defs σ accepted).
    + intros flags pc P Σ wfΣ Γ Δ defs f _ accepted.
      exact (check_fix_rename Σ Γ Δ defs f accepted).
  - exact elim_cofix_guard_correct.
  - exact elim_guard_obligations_correct.
Qed.

(** * Reading the uniform prefix from erased syntax *)
Module PCUICFixElimGuardRegeneration.
Import ssreflect ssrbool Lia.
Import utils MROption.
Import BasicAst Universes config.
Import PCUICAnnotatedTerm PCUICRecursionSyntax.
Import PCUICAst PCUICTyping PCUICAnnotationSkeleton PCUICAstUtils PCUICWeakeningEnv
  PCUICAnnotationSkeletonLemmas PCUICInstConv PCUICSigmaCalculus PCUICInduction PCUICNamelessDef
  PCUICReflect PCUICEquality PCUICOnFreeVars PCUICUnivSubst PCUICClosed PCUICClosedTyp PCUICCases
  PCUICLiftSubst PCUICUnivSubstitutionConv PCUICOnOne PCUICAnnotatedSpine PCUICContextSubst
  PCUICBranchInstantiation.
Import PCUICConstructorObserver PCUICOnFreeVarsConv.
Import PCUICSyntacticPositivityEliminators PCUICSyntacticPositivityUniformParameters
  PCUICSyntacticPositivityEliminatorsCorrect.
Import BodyTyping GenerationLayout.
Import PCUICFixElimGuard.
Import PCUICFixElimGuardUniverses.
Import PCUICEnvironment OptionMonadNotation.
Import RecursionSyntax.
Import PCUICAnnotatedTerm.
Module P := PCUICSyntacticPositivityEliminators.

Lemma structural_domain_skeleton rarg ty :
  get_structural_domain rarg (annotation_skeleton ty) =
    option_map annotation_skeleton (get_structural_domain rarg ty).
Proof.
  induction ty in rarg |- *; cbn; try reflexivity; try apply IHty; try apply IHty2.
  - destruct rarg; cbn; auto.
  - apply IHty3.
Qed.

Lemma parameter_reference_skeleton refs t :
  PCUICSyntacticPositivityUniformParameters.parameter_reference refs (annotation_skeleton t) = PCUICSyntacticPositivityUniformParameters.parameter_reference refs t.
Proof. induction t; cbn; try reflexivity; assumption. Qed.

Lemma uniform_prefix_skeleton refs next remaining args :
  PCUICSyntacticPositivityUniformParameters.uniform_prefix refs next remaining (map annotation_skeleton args) =
  PCUICSyntacticPositivityUniformParameters.uniform_prefix refs next remaining args.
Proof.
  induction args as [|a args IH] in next, remaining |- *; destruct remaining; cbn; auto.
  rw parameter_reference_skeleton. destruct (PCUICSyntacticPositivityUniformParameters.parameter_reference refs a); [|reflexivity].
  destruct (Nat.eqb n next); cbn; [now rw IH|reflexivity].
Qed.

Lemma uniform_field_skeleton kn ninds npars refs ty :
  PCUICSyntacticPositivityUniformParameters.uniform_field kn ninds npars refs (annotation_skeleton ty) =
  PCUICSyntacticPositivityUniformParameters.uniform_field kn ninds npars refs ty.
Proof.
  induction ty in refs |- *; cbn [PCUICSyntacticPositivityUniformParameters.uniform_field annotation_skeleton]; try reflexivity; auto.
  destruct (_ && _); [apply uniform_prefix_skeleton|reflexivity].
Qed.

Lemma parameter_references_skeleton params next refs :
  PCUICSyntacticPositivityUniformParameters.parameter_references (recursive_skeleton_context params) next refs =
  PCUICSyntacticPositivityUniformParameters.parameter_references params next refs.
Proof.
  induction params as [|[na [b|] A s] params IH] in next, refs |- *;
  unfold recursive_skeleton_context, map_context_su in *; cbn; auto.
Qed.

Lemma uniform_fields_skeleton kn ninds npars refs fields :
  PCUICSyntacticPositivityUniformParameters.uniform_fields kn ninds npars refs (recursive_skeleton_context fields) =
  PCUICSyntacticPositivityUniformParameters.uniform_fields kn ninds npars refs fields.
Proof.
  induction fields as [|[na [b|] A s] fields IH] in refs |- *;
  unfold recursive_skeleton_context, map_context_su in *; cbn; auto.
  rw uniform_field_skeleton IH. reflexivity.
Qed.

Lemma count_uniform_parameters_skeleton kn mib :
  PCUICSyntacticPositivityUniformParameters.count_uniform_parameters kn (guard_block_skeleton mib) = PCUICSyntacticPositivityUniformParameters.count_uniform_parameters kn mib.
Proof.
  unfold PCUICSyntacticPositivityUniformParameters.count_uniform_parameters. cbn [guard_block_skeleton].
  assert (params : PCUICSyntacticPositivityUniformParameters.parameter_references
     (List.rev (recursive_skeleton_context (ind_params mib))) 0 [] =
     PCUICSyntacticPositivityUniformParameters.parameter_references (List.rev (ind_params mib)) 0 []).
  { unfold recursive_skeleton_context, map_context_su.
   rw -map_rev. apply parameter_references_skeleton. }
  rw params length_map.
  set (refs := PCUICSyntacticPositivityUniformParameters.parameter_references (List.rev (ind_params mib)) 0 []).
  assert (ctors : forall ctors initial,
  fold_left (fun count ctor => Nat.min count
    (PCUICSyntacticPositivityUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) (map guard_constructor_skeleton ctors) initial =
  fold_left (fun count ctor => Nat.min count
    (PCUICSyntacticPositivityUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) ctors initial).
  { intros ctors. induction ctors as [|ctor ctors IC]; intros initial; cbn; [reflexivity|].
   rw IC. f_equal. f_equal.
   unfold recursive_skeleton_context, map_context_su. rw -map_rev.
   apply uniform_fields_skeleton. }
  assert (bodies : forall bodies initial,
  fold_left (fun count ind => fold_left (fun count ctor => Nat.min count
    (PCUICSyntacticPositivityUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) (ind_ctors ind) count)
    (map guard_inductive_skeleton bodies) initial =
  fold_left (fun count ind => fold_left (fun count ctor => Nat.min count
    (PCUICSyntacticPositivityUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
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
  split_parameter_prefix n (recursive_skeleton_context Γ) =
    let '(prefix, suffix) := split_parameter_prefix n Γ in
      (recursive_skeleton_context prefix, recursive_skeleton_context suffix).
Proof.
  induction Γ as [|[na [value|] A s] Γ ih] in n |- *;
    destruct n; cbn [split_parameter_prefix recursive_skeleton_context
      map_context_su map_decl_su map decl_body decl_type decl_sort decl_name];
    try reflexivity.
  - rw (ih (S n)). now destruct (split_parameter_prefix (S n) Γ).
  - rw (ih n). now destruct (split_parameter_prefix n Γ).
Qed.

(** The checker computes the same parameter split after erasure, with the
    annotations of the resulting declarations erased. *)
Lemma get_params_sep_skeleton n mib u :
  get_params_sep n (guard_block_skeleton mib) u =
    let '(uniform, nonuniform) := get_params_sep n mib u in
      (recursive_skeleton_context uniform, recursive_skeleton_context nonuniform).
Proof.
  unfold get_params_sep. cbn [guard_block_skeleton ind_params].
  rw -recursive_skeleton_context_instance -recursive_skeleton_context_rev split_parameter_prefix_skeleton.
  destruct (split_parameter_prefix n (List.rev (subst_instance u mib.(ind_params))));
    now rw !recursive_skeleton_context_rev.
Qed.
End PCUICFixElimGuardRegeneration.

(** * Acceptance of generated eliminators *)
Module PCUICFixElimGuardEliminators.
(** Generated PCUIC eliminators pass ElimGuard. Both comparisons use the
    same annotated reference. *)
Import ssreflect ssrbool Lia.
Import utils MROption.
Import BasicAst Universes config.
Import PCUICAnnotatedTerm PCUICRecursionSyntax.
Import PCUICAst PCUICTyping PCUICAnnotationSkeleton PCUICAstUtils PCUICWeakeningEnv
  PCUICAnnotationSkeletonLemmas PCUICInstConv PCUICSigmaCalculus PCUICInduction PCUICNamelessDef
  PCUICReflect PCUICEquality PCUICOnFreeVars PCUICUnivSubst PCUICClosed PCUICClosedTyp PCUICCases
  PCUICLiftSubst PCUICUnivSubstitutionConv PCUICOnOne PCUICAnnotatedSpine PCUICContextSubst
  PCUICBranchInstantiation.
Import PCUICConstructorObserver PCUICOnFreeVarsConv.
Import PCUICGuardSpecification.
Import PCUICEliminatorsSpecification.
Import PCUICSyntacticPositivity PCUICSyntacticPositivityCorrect
  PCUICSyntacticPositivityUniformParametersLemmas.
Import PCUICSyntacticPositivityEliminators PCUICSyntacticPositivityUniformParameters
  PCUICSyntacticPositivityEliminatorsCorrect.
Import PCUICFixElimGuard.
Import PCUICFixElimGuardUniverses.
Export PCUICFixElimGuardRegeneration.
Import PCUICEnvironment OptionMonadNotation.
Import RecursionSyntax.
Import PCUICAnnotatedTerm.
Import GenerationLayout BodyTyping.

Module Regeneration.
(** The guarded argument lies inside the retained telescope after skipping
    the shared prefix. Counting assumptions skips let-ins. *)
(** Erasing cached annotations preserves scoped terms and contexts. *)
Lemma closedn_ctx_erased k Γ : closedn_ctx k (erased_context Γ).
Proof.
  induction Γ as [|d Γ IH]; [reflexivity|].
  change (erased_context (d :: Γ)) with (vass d.(decl_name) Sort.type0 (tSort Sort.type0) :: erased_context Γ).
  rw closedn_ctx_cons IH //.
Qed.

Lemma closedn_annotation_skeleton k t : closedn k t -> closedn k (annotation_skeleton t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    unfold test_def, map_def_su, test_predicate_k, test_branch_k in *; cbn in *;
    rtoProp; solve_all; try easy; try apply closedn_ctx_erased;
    rw /erased_context length_map; eauto.
Qed.

Lemma structural_domain_after_products ctx ty sd n :
  get_structural_domain (context_assumptions ctx + n) (it_mkProd_or_LetIn ctx sd ty) =
  get_structural_domain n ty.
Proof.
  induction ctx as [|decl ctx ih] using rev_ind; [reflexivity|].
  rw it_mkProd_or_LetIn_app context_assumptions_app.
  destruct decl as [na [value|] A sA]; cbn [it_mkProd_or_LetIn fold_left
    mkProd_or_LetIn context_assumptions decl_body decl_type decl_sort decl_name
    get_structural_domain].
  - now rw Nat.add_0_r.
  - replace (context_assumptions ctx + 1 + n) with (S (context_assumptions ctx + n)) by lia.
    apply ih.
Qed.

(** Decompose only the explicitly generated product/let spine. No claim is
    made about arbitrary type syntax whose erasure can expose extra binders. *)
Local Lemma decompose_skeleton_generated_products ctx s ty :
  decompose_prod_decls (annotation_skeleton ty) Sort.type0 =
    ([], annotation_skeleton ty, Sort.type0) ->
  decompose_prod_decls (annotation_skeleton (it_mkProd_or_LetIn ctx s ty)) Sort.type0 =
    (recursive_skeleton_context ctx, annotation_skeleton ty, Sort.type0).
Proof.
  induction ctx as [|decl ctx IH] using rev_ind; [easy|].
  rw it_mkProd_or_LetIn_app.
  unfold recursive_skeleton_context, map_context_su in *.
  rw map_app. cbn [map].
  destruct decl as [na [value|] A sd];
    cbn [it_mkProd_or_LetIn List.fold_left fst snd mkProd_or_LetIn annotation_skeleton
      decompose_prod_decls map_decl_su decl_body decl_name decl_type decl_sort].
  all: intro exposed; rw (IH exposed); reflexivity.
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
    (exists args, get_structural_domain header.(rarg) (annotation_skeleton header.(dtype)) =
      Some (tInd (mkInd kn 0) u args)) /\
    recover_eliminator_sort #|uniform| (skeleton_def header) = Some s.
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
  set full_types := map (fun ty => close_prods outer ty.2 ty.1) types in definitions_at.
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
  exists header. split; [reflexivity|]. subst header. cbn [dtype dsort rarg close_prods fst snd].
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
    cbn [mkProd_or_LetIn decl_body decl_type get_structural_domain P.make_ind annotation_skeleton].
    eexists. reflexivity.
  - unfold recover_eliminator_sort. cbn [skeleton_def map_def_su dtype dsort].
    rw -it_mkProd_or_LetIn_app.
    have exposed : decompose_prod_decls (annotation_skeleton result.(annotated_value)) Sort.type0 =
      ([], annotation_skeleton result.(annotated_value), Sort.type0).
    { pose proof (make_pred_isApp _ _ _ _ _ _ motive_applied) as applied.
      destruct result as [result result_ty result_sort]. cbn in applied |- *.
      destruct result; try discriminate applied. reflexivity. }
    rw (decompose_skeleton_generated_products _ _ _ exposed).
    unfold recursive_skeleton_context, map_context_su.
    rw -map_rev nth_error_map (first_motive_in_layout _ _ _ _ _ _ _ _ _ first).
    cbn [option_map map_decl_su decl_sort decl_type].
    unfold P.make_type_pred, close_prods. cbn [fst snd].
    rw (decompose_skeleton_generated_products _ _ (tSort s) eq_refl).
    reflexivity.
Qed.

(** The generated definitions contain the information needed to recover
    their source declaration, universe instance, and target sort. *)
Lemma direct_eliminator_recovered_header (Σ : global_env) mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body) :
  let kn := ind.(inductive_mind) in
  let closed := layout_defs _ _ _ _ _ _ layout in
  let n := count_uniform_parameters kn mib in
  lookup_env Σ kn = Some (InductiveDecl mib) ->
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  recover_eliminator_header Σ (map skeleton_def closed) = Some (mib, kn, u, s).
Proof.
  intros kn closed n lookup npars complete.
  destruct (direct_eliminator_first_def_layout _ _ _ _ _ _ layout npars)
    as [header [first [[arguments domain] sorted]]].
  fold closed in first.
  destruct closed as [|definition tail]; [discriminate first|].
  injection first as <-.
  cbn [map]. unfold recover_eliminator_header.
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
  reflexivity.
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

End Regeneration.
Import Regeneration.

Section Acceptance.
Context {cf : checker_flags}.
Local Existing Instance elim_guard_checker.
Local Existing Instance syntactic_positivity_criterion.

Local Lemma result_sort_close_prods ctx s ty :
  eliminator_result_sort (close_prods ctx s ty).1 (close_prods ctx s ty).2 =
  eliminator_result_sort ty s.
Proof.
  unfold close_prods. cbn [fst snd].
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
  match_result_sort out.(annotated_value) = Some s.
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
  apply forallb2_refl, check_component_model_view_refl.
Qed.

Lemma generated_eliminator_passes_guard (Σ : global_env_ext) mib ind u s defs :
  wf Σ ->
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  closedn 0 (tFix defs 0) ->
  P.gen_elim_term mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
  check_fix Σ [] defs.
Proof.
  intros wfΣ lookup formed completed closed generated.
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
  have raw := gen_elim_term_block _ _ _ _ _ generated.
  have recovered := direct_eliminator_recovered_header Σ.1 mib ind u s ty _ layout
    lookup (onNpars formed) completed.
  cbn zeta in recovered. rw -target in recovered.
  have skeleton_closed := closedn_annotation_skeleton _ _ closed.
  change (closedn 0 (tFix (map skeleton_def defs) 0) = true) in skeleton_closed.
  unfold check_fix.
  rw skeleton_closed recovered raw.
  cbn [andb].
  apply/andP; split.
  - apply/andP; split.
    + apply (introP (eqb_term_spec _ _)). reflexivity.
    + rw target.
      eapply generated_block_result_sorts;
        [exact (layout_returns _ _ _ _ _ _ layout)|
         exact (layout_definitions _ _ _ _ _ _ layout)].
  - apply generated_block_model_view.
Qed.

End Acceptance.

(** * The generated binder prefix is tied to the declared products *)

(** Read on model views: each leading lambda of the body carries the domain
    of the product it faces, lifted over the [n] recursive definitions, and
    the same codomain sort flag; each leading let carries the lifted value. *)
Fixpoint prefix_tied (n k : nat) (ty : term) (prefix : list term) : Prop :=
  match ty, prefix with
  | tProd _ _ sb A B, tLambda _ _ sb' A' _ _ :: rest =>
      A' = lift n k A /\ sb' = sb /\ prefix_tied n (S k) B rest
  | tLetIn _ _ value _ B _, tLetIn _ _ value' _ _ _ :: rest =>
      value' = lift n k value /\ prefix_tied n (S k) B rest
  | _, _ => True
  end.

Local Lemma prefix_tied_nil n k ty : prefix_tied n k ty [].
Proof. now destruct ty. Qed.

Local Lemma sort_of_product_flag sA sB :
  Sort.is_propositional (Sort.sort_of_product sA sB) = Sort.is_propositional sB.
Proof. now destruct sA, sB. Qed.

Local Lemma it_sort_of_prod_flag ctx s :
  Sort.is_propositional (it_sort_of_prod ctx s) = Sort.is_propositional s.
Proof.
  unfold it_sort_of_prod.
  induction ctx as [|[na [value|] A sort] ctx ih] in s |- *; cbn [fold_left]; [reflexivity| |].
  - exact (ih _).
  - rw ih. unfold sort_of_prod_or_LetIn. cbn [decl_body decl_sort].
    apply sort_of_product_flag.
Qed.

Local Lemma it_type_of_lambda_flag ctx T s :
  Sort.is_propositional (it_type_of_lambda_or_LetIn ctx (T, s)).2 = Sort.is_propositional s.
Proof.
  unfold it_type_of_lambda_or_LetIn.
  induction ctx as [|[na [value|] A sort] ctx ih] in T, s |- *; cbn [fold_left]; [reflexivity| |].
  - exact (ih _ _).
  - unfold type_of_lambda_or_LetIn at 2. cbn [decl_body decl_sort decl_type decl_name fst snd].
    rw ih. apply sort_of_product_flag.
Qed.

Lemma closed_prefix_tied n k ctx s T s' T' t :
  eliminator_prefix_model_view t = [] ->
  Sort.is_propositional s' = Sort.is_propositional s ->
  prefix_tied n k (model_sort_view (it_mkProd_or_LetIn ctx s T))
    (eliminator_prefix_model_view
      (it_mkLambda_or_LetIn (lift_context n k ctx) T' s' t)).
Proof.
  intros stop flag.
  revert k. induction ctx as [|decl ctx ih] using rev_ind; intros k.
  - cbn. rw stop. apply prefix_tied_nil.
  - change (ctx ++ [decl]) with ([decl] ,,, ctx).
    rw lift_context_app. unfold app_context.
    rw it_mkProd_or_LetIn_app it_mkLambda_or_LetIn_app.
    specialize (ih (S k)).
    destruct decl as [na [value|] A sort];
      cbn [lift_context fold_context_k rev mapi mapi_rec app map_decl lift_decl
        decl_body decl_type decl_name decl_sort option_map length Nat.pred Nat.sub Nat.add
        it_mkProd_or_LetIn it_mkLambda_or_LetIn fold_left fst snd
        mkProd_or_LetIn mkLambda_or_LetIn model_sort_view eliminator_prefix_model_view
        prefix_tied] in ih |- *.
    + split; [apply model_sort_view_lift|exact ih].
    + split; [apply model_sort_view_lift|]. split; [|exact ih].
      now rw it_type_of_lambda_flag it_sort_of_prod_flag flag.
Qed.

Local Lemma make_case_prefix kn u mib s i component uniform nonuniform nctors shared Γ out :
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  eliminator_prefix_model_view out.(annotated_value) = [] /\ out.(annotated_sort) = s.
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

(** Every definition of a generated block has its binder prefix tied to its
    declared type. The elimination guard compares the prefix of an accepted
    block with this one. *)
Lemma generated_prefix_tied mib kn u s defs :
  gen_elim_block mib kn u s = Some defs ->
  forall i d, nth_error defs i = Some d ->
  prefix_tied #|mib.(ind_bodies)| 0 (model_sort_view d.(dtype))
    (eliminator_prefix_model_view d.(dbody)).
Proof.
  unfold P.gen_elim_block, P.gen_elim_components.
  destruct (P.make_eliminator_parameters kn u mib s) as [p|]; [|discriminate].
  cbn [bind option_monad].
  destruct (map_option_out (mapi (P.make_signature kn u mib s p) mib.(ind_bodies)))
    as [signatures|] eqn:signed; [|discriminate].
  match goal with
  | |- context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [components|] eqn:built; [|discriminate]
  end.
  cbn [option_map]. injection 1 as <-. intros i d found.
  rw nth_error_map in found.
  destruct (nth_error components i) as [c|] eqn:component_at; [|discriminate found].
  injection found as <-.
  have at_i := proj2 (sequence_options_spec _ _ built) i.
  have sig_at := proj2 (sequence_options_spec _ _ signed).
  rw component_at nth_error_mapi in at_i.
  destruct (nth_error mib.(ind_bodies) i) as [body|]; [|discriminate at_i].
  cbn [option_map] in at_i.
  destruct (nth_error signatures i) as [sg|] eqn:signature_at; [|discriminate at_i].
  cbn [bind option_monad] in at_i.
  match type of at_i with
  | context [P.make_case ?kn ?u ?mib ?s ?i ?component ?uniform ?nonuniform ?nctors ?shared ?ctx] =>
    destruct (P.make_case kn u mib s i component uniform nonuniform nctors shared ctx)
      as [out|] eqn:made; [|discriminate at_i]
  end.
  injection at_i as <-.
  destruct (make_case_prefix _ _ _ _ _ _ _ _ _ _ _ _ made) as [stop case_sort].
  specialize (sig_at i). rw signature_at nth_error_mapi in sig_at.
  have result_sort : sg.(P.elim_result_sort) = s.
  { destruct (nth_error mib.(ind_bodies) i) as [body'|]; [|discriminate sig_at].
    cbn [option_map] in sig_at. unfold P.make_signature in sig_at.
    match type of sig_at with
    | context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
      destruct (P.make_pred ctx pos pars inds value) as [?|]; [|discriminate sig_at]
    end.
    now injection sig_at as <-. }
  unfold P.close_component, P.close_signature, P.component_body_context, close_prods, close_lambdas.
  cbn [dtype dbody fst snd P.component_signature P.component_case annotated_value].
  apply closed_prefix_tied; [exact stop|].
  now rw case_sort result_sort.
Qed.

End PCUICFixElimGuardEliminators.
Import PCUICFixElimGuardEliminators PCUICEliminatorsSpecification PCUICSyntacticPositivityCorrect
  config.

(** Generated blocks satisfy the guard premise of eliminator correctness. *)
Global Instance elim_guard_accepts_eliminators {cf : checker_flags} :
  @GuardAcceptsEliminators cf elim_guard_checker syntactic_positivity_criterion P.gen_elim_term.
Proof.
  constructor.
  - reflexivity.
  - reflexivity.
  - exact generated_eliminator_passes_guard.
Qed.
