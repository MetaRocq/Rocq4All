(* Distributed under the terms of the MIT license. *)
(** Universe substitution commutes with the eliminator builder. Case
    declaration contexts stay fixed on both sides. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICUnivSubst PCUICUnivSubstitutionConv PCUICAnnotationSkeleton
  PCUICAnnotationSkeletonLemmas PCUICSigmaCalculus PCUICInstConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators
  Require Import PCUICEliminators PCUICUniformParameters.
Import PCUICEnvironment OptionMonadNotation.
Local Open Scope type_scope.

Section UniverseSubstitution.
Context (v : Instance.t).

Local Abbreviation SU := (subst_instance v).

Definition subst_data (d : term_data) : term_data :=
  {| generated_value := SU d.(generated_value);
     generated_type := SU d.(generated_type);
     generated_sort := SU d.(generated_sort) |}.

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
  unfold context_arguments. rw su_terms_rev; f_equal.
  unfold mapi. generalize 0 as i.
  induction ctx as [|[na [value|] ty sA] ctx ih]; intros i; cbn; now rw ?ih.
Qed.

Lemma su_context_arguments_rel ctx offset : SU (context_arguments ctx offset) = context_arguments ctx offset.
Proof.
  unfold context_arguments. rw su_terms_rev; f_equal.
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
  induction t in s |- *; cbn; try reflexivity.
  - rw IHt2. lazymatch goal with |- context [decompose_prod_decls t2 ?r] =>
      destruct (decompose_prod_decls t2 r) as [[ctx head] out] end.
    now rw su_context_app.
  - rw IHt3. destruct (decompose_prod_decls t3 s) as [[ctx head] r].
    now rw su_context_app.
Qed.

Lemma apply_telescope_subst_instance ctx result s f values args :
  apply_telescope (SU ctx) (SU result) (SU s) (SU f) (SU values) (SU args) =
  option_map subst_data (apply_telescope ctx result s f values args).
Proof.
  induction ctx as [|[na [value|] ty sA] ctx ih] in f, values, args |- *;
    destruct args as [|arg args]; cbn [apply_telescope
      subst_instance subst_instance_list subst_instance_context map_context_su map map_decl_su subst_data
      decl_body decl_type decl_sort decl_name option_map]; try reflexivity.
  - unfold subst_data. cbn [generated_type generated_value generated_sort].
    now rw subst_instance_subst.
  - rw -!(subst_instance_subst v _ _ _). exact (ih f (subst0 values value :: values) []).
  - rw -!(subst_instance_subst v _ _ _). exact (ih f (subst0 values value :: values) (arg :: args)).
  - change (map (map_decl_su SU SU) ctx) with (SU ctx).
    rw -su_context_rev close_prods_subst_instance.
    cbn [subst_type_sort fst snd]. rw -!(subst_instance_subst v _ _ _).
    exact (ih (tApp na sA (close_prods (List.rev ctx) s result).2
      (subst0 values ty) (subst values 1 (close_prods (List.rev ctx) s result).1) f arg)
      (arg :: values) args).
Qed.

Lemma apply_source_type_subst_instance ty s f values args :
  apply_source_type (SU ty) (SU s) (SU f) (SU values) (SU args) =
  option_map subst_data (apply_source_type ty s f values args).
Proof.
  induction ty in s, f, values, args |- *;
    destruct args as [|arg args]; cbn [apply_source_type subst_instance
      subst_instance_constr subst_instance_list map option_map subst_data];
    try reflexivity.
  all: try solve [unfold subst_data; cbn [generated_type generated_value generated_sort];
    now rw subst_instance_subst].
  all: rw -!(subst_instance_subst v _ _ _).
  - exact (IHty2 sB (tApp na sA sB (subst0 values ty1) (subst values 1 ty2) f arg)
      (arg :: values) args).
  - exact (IHty3 s f (subst0 values ty1 :: values) []).
  - exact (IHty3 s f (subst0 values ty1 :: values) (arg :: args)).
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
    as [value|]; cbn [option_map generated_value]; [|reflexivity].
  rw !List.firstn_map.
  rw -!(map_skipn SU).
  fold (SU (skipn nuniform (firstn mib.(ind_npars) args))).
  fold (SU (skipn mib.(ind_npars) args)).
  rw make_pred_subst_instance.
  destruct (make_pred _ _ _ _ _) as [hyp|];
    cbn [option_map generated_value]; [|reflexivity].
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
  destruct (make_pred _ _ _ _ _) as [result|]; cbn [option_map subst_data generated_value]; [|reflexivity].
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
  destruct (make_pred _ _ _ _ _) as [result|]; cbn [option_map subst_data generated_value]; [|reflexivity].
  now rw close_prods_subst_instance.
Qed.

Lemma close_lambdas_value_subst_instance ctx d :
  (close_lambdas (SU ctx) (subst_data d)).(generated_value) = SU (close_lambdas ctx d).(generated_value).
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
    as [value|]; cbn [option_map generated_value]; [|reflexivity].
  rw -(map_skipn SU).
  fold (SU (skipn nuniform args)).
  change [generated_value (subst_data value)] with (SU [generated_value value]).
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
      Some {| bcontext := cstr_branch_context (mkInd kn i) mib ctor; bbody := result.(generated_value) |})
      =
      option_map (fun br => {| bcontext := br.(bcontext); bbody := SU br.(bbody) |})
        (let* values := compute_args_fix kn mib nup (args ++ ctx)
          (context_arguments shared (#|args| + local_depth)) (#|args| + local_depth + #|shared|) (List.rev (mapi (fun k a => (k,a)) args)) in
        let* result := apply_rel (args ++ ctx)
          (#|args| + local_depth + (nctors - S (previous + j)))
          (context_arguments nonuniform (#|args| + S #|indices|) ++ values) in
        Some {| bcontext := cstr_branch_context (mkInd kn i) mib ctor; bbody := result.(generated_value) |}).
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
      Some {| bcontext := cstr_branch_context (mkInd kn i) mib ctor; bbody := result.(generated_value) |})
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
        Some {| bcontext := cstr_branch_context (mkInd kn i) mib ctor; bbody := result.(generated_value) |})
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
  unfold subst_data, branch_transfer. cbn [generated_type generated_sort generated_value].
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
  unfold gen_elim_block.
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
      dbody := (close_lambdas shared (close_lambdas ctx value)).(generated_value);
      rarg := context_assumptions outer + ((mib.(ind_npars) - nuniform) + #|context_arguments idecl.(ind_indices) 0|) |}.
  rw context_assumptions_subst_instance su_context_length.
  set target_def := fun i idecl =>
    let* ty := nth_error (map subst_type_sort full_types) i in
    let ctx := lift_context ninds #|outer| (make_return_context kn (SU u) i idecl (SU uniform) (SU nonuniform) (ninds + nctors)) in
    let* value := make_case kn (SU u) mib (SU s) i idecl (SU uniform) (SU nonuniform) nctors (SU shared)
      (ctx ++ SU shared ++ SU fix_ctx) in
    Some {| dname := mkBindAnn (nNamed "F") (relevance_of_sort (SU s));
      dtype := ty.1; dsort := ty.2;
      dbody := (close_lambdas (SU shared) (close_lambdas ctx value)).(generated_value);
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
    cbn [close_lambdas generated_value generated_type generated_sort subst_data].
    rw -!it_mkLambda_or_LetIn_app. unfold map_def_su. cbn [dname dtype dbody dsort rarg].
    now rw subst_instance_it_mkLambda_or_LetIn su_context_app. }
  exact definitions_agree.
Qed.

End UniverseSubstitution.
