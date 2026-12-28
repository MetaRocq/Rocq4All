(* Distributed under the terms of the MIT license. *)
(** Properties of the local syntactic uniform-parameter computation.
    These results concern parameter identities, prefix bounds, renaming and
    universe instantiation. They do not depend on eliminator generation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICSigmaCalculus PCUICLiftSubst PCUICRenameDef PCUICUnivSubst PCUICAnnotationSkeleton.
From MetaRocq.PCUIC.SyntacticPositivity Require Export
  PCUICSyntacticPositivityUniformParameters.
From Stdlib Require Import ssreflect ssrbool Lia.
Import PCUICEnvironment.

(** Every argument in the recognized prefix has its expected parameter identity. *)
Lemma uniform_prefix_sound refs next remaining args k arg :
  k < uniform_prefix refs next remaining args ->
  nth_error args k = Some arg ->
  parameter_reference refs arg = Some (next + k).
Proof.
  induction remaining in next, args, k |- *; cbn; [lia|].
  destruct args as [|a args]; [cbn; lia|].
  destruct (parameter_reference refs a) as [p|] eqn:ha;
    [|cbn; lia].
  destruct (Nat.eqb p next) eqn:hp; [|cbn; lia].
  apply Nat.eqb_eq in hp. subst p.
  destruct k as [|k]; cbn.
  - intros _ [= <-]. now rw Nat.add_0_r.
  - intros bound found. specialize (IHremaining (S next) args k ltac:(lia) found).
    replace (next + S k) with (S next + k) by lia. exact IHremaining.
Qed.

(** Read the recognized prefix as the consecutive parameter identities. *)
Lemma uniform_prefix_arguments refs next remaining args count :
  count <= uniform_prefix refs next remaining args ->
  map (parameter_reference refs) (firstn count args) =
    map (@Some nat) (seq next count).
Proof.
  induction count as [|count ih] in next, remaining, args |- *; [reflexivity|].
  destruct remaining as [|remaining]; [cbn; lia|].
  destruct args as [|arg args]; [cbn; lia|].
  cbn [uniform_prefix].
  destruct (parameter_reference refs arg) as [p|] eqn:reference;
    [|lia].
  destruct (Nat.eqb p next) eqn:equal; [|lia].
  apply Nat.eqb_eq in equal. subst p. intro bound.
  cbn [firstn map seq]. rw reference. f_equal. apply (ih (S next) remaining args). lia.
Qed.

(** The block-wide count is bounded by the count for each constructor. *)
Lemma count_uniform_parameters_constructor kn mib component ctor :
  In component mib.(ind_bodies) -> In ctor component.(ind_ctors) ->
  count_uniform_parameters kn mib <=
    uniform_fields kn #|mib.(ind_bodies)| mib.(ind_npars)
      (parameter_references (List.rev mib.(ind_params)) 0 [])
      (List.rev ctor.(cstr_args)).
Proof.
  unfold count_uniform_parameters.
  set (measure := fun cd : constructor_body =>
    uniform_fields kn #|mib.(ind_bodies)| mib.(ind_npars)
      (parameter_references (List.rev mib.(ind_params)) 0 [])
      (List.rev cd.(cstr_args))).
  intros member constructor.
  change (fold_left (fun count body =>
    fold_left (fun n cd => Nat.min n (measure cd)) body.(ind_ctors) count)
    mib.(ind_bodies) mib.(ind_npars) <= measure ctor).
  clearbody measure.
  assert (bound : forall bodies initial,
    fold_left (fun count body =>
      fold_left (fun n cd => Nat.min n (measure cd)) body.(ind_ctors) count)
      bodies initial <= initial).
  { intros bs seed. apply fold_left_le_acc. intros n body.
    apply fold_left_le_acc. intros k cd. apply Nat.le_min_l. }
  generalize (ind_npars mib) as initial.
  induction (ind_bodies mib) as [|body bodies ih] in member |- *; intro initial; [contradiction|].
  cbn. destruct member as [<-|member].
  - eapply Nat.le_trans; [apply bound|]. now apply fold_min_member.
  - apply ih. exact member.
Qed.

(** The uniform count cannot exceed the declared parameter count. *)
Lemma count_uniform_parameters_bound kn mib :
  count_uniform_parameters kn mib <= mib.(ind_npars).
Proof.
  unfold count_uniform_parameters.
  apply fold_left_le_acc. intros n component. apply fold_left_le_acc.
  intros k ctor. apply Nat.le_min_l.
Qed.

(** A renaming preserves the parameter identity stored at each source position. *)
Definition parameter_reference_embedding (refs refs' : list (option nat)) f :=
  forall i, nth (f i) refs' None = nth i refs None.

(** Renaming along an identity-preserving embedding preserves parameter recognition. *)
Lemma parameter_reference_rename refs refs' f t :
  parameter_reference_embedding refs refs' f ->
  parameter_reference refs' (rename f t) =
    parameter_reference refs t.
Proof.
  intro embedding. induction t using term_forall_list_ind;
    cbn [rename parameter_reference]; try reflexivity.
  - apply embedding.
  - exact IHt.
  - exact IHt2.
Qed.

(** An identity-preserving renaming leaves the recognized prefix length unchanged. *)
Lemma uniform_prefix_rename refs refs' f next remaining args :
  parameter_reference_embedding refs refs' f ->
  uniform_prefix refs' next remaining (map (rename f) args) =
    uniform_prefix refs next remaining args.
Proof.
  intro embedding. induction remaining in next, args |- *; [reflexivity|].
  destruct args as [|arg args]; [reflexivity|].
  cbn [map uniform_prefix].
  rw (parameter_reference_rename refs refs' f arg embedding).
  destruct (parameter_reference refs arg) as [p|]; [|reflexivity].
  destruct (Nat.eqb p next); [apply f_equal; apply IHremaining|reflexivity].
Qed.

(** Extend an embedding with a fresh binder carrying no parameter identity. *)
Lemma parameter_reference_embedding_binder refs refs' f :
  parameter_reference_embedding refs refs' f ->
  parameter_reference_embedding (None :: refs) (None :: refs') (shiftn 1 f).
Proof.
  intros embedding [|i]; [reflexivity|]. rw shiftn_1_S.
  exact (embedding i).
Qed.

(** An identity-preserving renaming leaves the field uniformity check unchanged. *)
Lemma uniform_field_rename kn ninds npars refs refs' f ty :
  parameter_reference_embedding refs refs' f ->
  uniform_field kn ninds npars refs' (rename f ty) =
    uniform_field kn ninds npars refs ty.
Proof.
  induction ty using term_forall_list_ind in refs, refs', f |- *; intro embedding;
    cbn [rename uniform_field]; try reflexivity.
  - apply IHty2. now apply parameter_reference_embedding_binder.
  - apply IHty3. now apply parameter_reference_embedding_binder.
  - destruct (eqb kn i.(inductive_mind) && (i.(inductive_ind) <? ninds)); [|reflexivity].
    now apply uniform_prefix_rename.
  - now apply IHty.
  - now apply IHty2.
Qed.

(** Look through fresh binders before consulting the tracked parameter identities. *)
Lemma parameter_reference_prefix_lookup (refs : list (option nat)) depth i :
  nth i (repeat None depth ++ refs) None =
    if i <? depth then None else nth (i - depth) refs None.
Proof.
  induction depth as [|depth ih] in i |- *.
  - cbn [repeat app Nat.ltb Nat.leb]. now rw Nat.sub_0_r.
  - destruct i; [reflexivity|]. cbn [repeat app nth Nat.sub Nat.ltb Nat.leb].
    apply ih.
Qed.

(** Move one anonymous identity across a prefix of anonymous binders. *)
Lemma parameter_none_prefix_snoc (refs : list (option nat)) n :
  repeat None n ++ None :: refs = repeat None (S n) ++ refs.
Proof. induction n; cbn [repeat app]; [reflexivity|]. now rw IHn. Qed.

(** The telescope-wide uniform count is bounded by each selected assumption field. *)
Lemma uniform_fields_selected_bound kn ninds npars refs prefix d rest count :
  d.(decl_body) = None ->
  count <= uniform_fields kn ninds npars refs (prefix ++ d :: rest) ->
  count <= uniform_field kn ninds npars
    (repeat None #|prefix| ++ refs) d.(decl_type).
Proof.
  intros assumption. induction prefix as [|previous prefix ih] in refs |- *.
  - cbn [app uniform_fields repeat length]. rw assumption.
    intro bound. eapply Nat.le_trans; [exact bound|apply Nat.le_min_l].
  - cbn [app uniform_fields length].
    rw -parameter_none_prefix_snoc.
    destruct previous.(decl_body) as [value|]; intro bound; apply ih.
    + exact bound.
    + eapply Nat.le_trans; [exact bound|apply Nat.le_min_r].
Qed.

(** Universe instantiation preserves the parameter recognized in a term. *)
Lemma parameter_reference_instance refs ty u :
  parameter_reference refs (subst_instance u ty) =
    parameter_reference refs ty.
Proof.
  induction ty using term_forall_list_ind;
    cbn [subst_instance subst_instance_constr parameter_reference];
    try reflexivity; assumption.
Qed.

(** Universe instantiation preserves the recognized uniform prefix. *)
Lemma uniform_prefix_instance refs next remaining args u :
  uniform_prefix refs next remaining (map (subst_instance u) args) =
    uniform_prefix refs next remaining args.
Proof.
  induction remaining in next, args |- *; [reflexivity|].
  destruct args as [|arg args]; [reflexivity|].
  cbn [map uniform_prefix]. rw parameter_reference_instance.
  destruct (parameter_reference refs arg) as [p|]; [|reflexivity].
  destruct (Nat.eqb p next); [apply f_equal; apply IHremaining|reflexivity].
Qed.

(** Universe instantiation preserves a field uniformity check. *)
Lemma uniform_field_instance kn ninds npars refs ty u :
  uniform_field kn ninds npars refs (subst_instance u ty) =
    uniform_field kn ninds npars refs ty.
Proof.
  induction ty using term_forall_list_ind in refs |- *;
    cbn [subst_instance subst_instance_constr uniform_field]; try reflexivity.
  - apply IHty2.
  - apply IHty3.
  - change ((if eqb kn i.(inductive_mind) && (i.(inductive_ind) <? ninds)
      then uniform_prefix refs 0 npars (map (subst_instance u) args) else npars) =
      (if eqb kn i.(inductive_mind) && (i.(inductive_ind) <? ninds)
      then uniform_prefix refs 0 npars args else npars)).
    destruct (eqb kn i.(inductive_mind) && (i.(inductive_ind) <? ninds)); [|reflexivity].
    apply uniform_prefix_instance.
  - apply IHty.
  - apply IHty2.
Qed.

(** Insert fresh binders at a context split while preserving tracked identities. *)
Lemma parameter_reference_embedding_insert (near far : list (option nat)) extra :
  parameter_reference_embedding (near ++ far) (near ++ repeat None extra ++ far)
    (lift_renaming extra #|near|).
Proof.
  induction near as [|reference near ih]; intro i.
  - change (nth (extra + i) (repeat None extra ++ far) None = nth i far None).
    rw parameter_reference_prefix_lookup.
    assert (outside : (extra + i <? extra) = false) by (apply Nat.ltb_ge; lia).
    rw outside. f_equal. lia.
  - destruct i as [|i]; [reflexivity|]. cbn [length].
    rw -(shiftn_lift_renaming extra 1 #|near| (S i)) shiftn_1_S.
    exact (ih i).
Qed.

(** Lifting across inserted binders preserves field uniformity. *)
Lemma uniform_field_insert kn ninds npars near far extra ty :
  uniform_field kn ninds npars (near ++ repeat None extra ++ far)
    (lift extra #|near| ty) =
  uniform_field kn ninds npars (near ++ far) ty.
Proof.
  rw lift_rename. apply uniform_field_rename. apply parameter_reference_embedding_insert.
Qed.

(** Universe instantiation preserves the uniformity of a field telescope. *)
Lemma uniform_fields_instance kn ninds npars refs fields u :
  uniform_fields kn ninds npars refs (subst_instance u fields) =
    uniform_fields kn ninds npars refs fields.
Proof.
  induction fields as [|[na [value|] A sd] fields ih] in refs |- *;
    cbn [subst_instance subst_instance_context map_context_su
      uniform_fields map_decl decl_body decl_type];
    try reflexivity.
  - apply ih.
  - change (Nat.min (uniform_field kn ninds npars refs (subst_instance u A))
      (uniform_fields kn ninds npars (None :: refs) (subst_instance u fields)) =
      Nat.min (uniform_field kn ninds npars refs A)
      (uniform_fields kn ninds npars (None :: refs) fields)).
    rw uniform_field_instance. now rw ih.
Qed.

(** Insert fresh binders while preserving telescope uniformity. *)
Lemma uniform_fields_insert kn ninds npars near far extra fields :
  uniform_fields kn ninds npars
    (near ++ repeat None extra ++ far)
    (mapi (fun i d => map_decl (lift extra (i + #|near|)) d) fields) =
  uniform_fields kn ninds npars (near ++ far) fields.
Proof.
  induction fields as [|d fields ih] in near |- *; [reflexivity|].
  rw mapi_cons.
  assert (shifted : mapi (fun i d => map_decl (lift extra (S i + #|near|)) d) fields =
    mapi (fun i d => map_decl (lift extra (i + #|None :: near|)) d) fields).
  { apply mapi_ext. intros i entry. cbn [length].
    replace (S i + #|near|) with (i + S #|near|) by lia. reflexivity. }
  cbn [Nat.add]. rw shifted.
  destruct d as [na [value|] A sd];
    cbn [map_decl option_map decl_body decl_type uniform_fields].
  - exact (ih (None :: near)).
  - rw uniform_field_insert. f_equal. exact (ih (None :: near)).
Qed.

(** Tracking parameters preserves an existing suffix of identities. *)
Lemma parameter_references_acc params next refs suffix :
  parameter_references params next (refs ++ suffix) =
    parameter_references params next refs ++ suffix.
Proof.
  induction params as [|[na [value|] A sd] params ih] in next, refs |- *;
    cbn [parameter_references decl_body]; try reflexivity.
  - exact (ih next (None :: refs)).
  - exact (ih (S next) (Some next :: refs)).
Qed.

(** Track concatenated parameter telescopes in two successive passes. *)
Lemma parameter_references_app params params' next refs :
  parameter_references (params ++ params') next refs =
    parameter_references params' (next + context_assumptions params)
      (parameter_references params next refs).
Proof.
  induction params as [|[na [value|] A sd] params ih] in next, refs |- *;
    cbn [app parameter_references context_assumptions decl_body].
  - now rw Nat.add_0_r.
  - apply ih.
  - rw ih. f_equal. lia.
Qed.

(** Separate the identities of uniform and non-uniform parameter contexts. *)
Lemma parameter_references_partition uniform nonuniform :
  parameter_references (List.rev (nonuniform ++ uniform)) 0 [] =
    parameter_references (List.rev nonuniform)
      (context_assumptions uniform) [] ++
    parameter_references (List.rev uniform) 0 [].
Proof.
  rw List.rev_app_distr parameter_references_app context_assumptions_rev.
  change (parameter_references (List.rev nonuniform)
    (context_assumptions uniform)
    ([] ++ parameter_references (List.rev uniform) 0 []) =
    parameter_references (List.rev nonuniform)
      (context_assumptions uniform) [] ++
    parameter_references (List.rev uniform) 0 []).
  apply parameter_references_acc.
Qed.

(** Each tracked parameter identity occurs at most once. *)
Definition parameter_identities_unique (refs : list (option nat)) :=
  forall i j p, nth i refs None = Some p -> nth j refs None = Some p -> i = j.

(** Every tracked identity is smaller than the next available identity. *)
Definition parameter_identities_below (refs : list (option nat)) limit :=
  forall i p, nth i refs None = Some p -> p < limit.

(** Parameter tracking preserves uniqueness and updates the bound on identities. *)
Lemma parameter_references_invariants params next refs :
  parameter_identities_unique refs -> parameter_identities_below refs next ->
  parameter_identities_unique (parameter_references params next refs) ×
  parameter_identities_below (parameter_references params next refs)
    (next + context_assumptions params).
Proof.
  induction params as [|[na [value|] A sd] params ih] in next, refs |- *;
    intros unique bounded; cbn [parameter_references context_assumptions decl_body].
  - split; [exact unique|]. now rw Nat.add_0_r.
  - apply ih.
    + intros [|i] [|j] p left right; cbn in left, right; try discriminate.
      f_equal. exact (unique i j p left right).
    + intros [|i] p found; cbn in found; [discriminate|]. exact (bounded i p found).
  - assert (unique' : parameter_identities_unique (Some next :: refs)).
    { intros [|i] [|j] p left right; cbn in left, right; try congruence.
      - injection left as <-. pose proof (bounded j next right). lia.
      - injection right as <-. pose proof (bounded i next left). lia.
      - f_equal. exact (unique i j p left right). }
    assert (bounded' : parameter_identities_below (Some next :: refs) (S next)).
    { intros [|i] p found; cbn in found.
      - injection found as <-. lia.
      - pose proof (bounded i p found). lia. }
    destruct (ih (S next) (Some next :: refs) unique' bounded') as [final_unique final_bound].
    split; [exact final_unique|].
    intros i p found. specialize (final_bound i p found). lia.
Qed.

(** Tracking a parameter context from an empty state produces unique identities. *)
Lemma generated_parameter_identities_unique params :
  parameter_identities_unique (parameter_references params 0 []).
Proof.
  assert (unique : parameter_identities_unique []).
  { intros i j p found. destruct i; discriminate. }
  assert (bounded : parameter_identities_below [] 0).
  { intros i p found. destruct i; discriminate. }
  exact (parameter_references_invariants params 0 [] unique bounded).1.
Qed.

(** A recognized parameter is a variable after removing annotation wrappers. *)
Lemma parameter_reference_origin refs t p :
  parameter_reference refs t = Some p ->
  { i : nat & (nth i refs None = Some p) * (annotation_skeleton t = tRel i) }%type.
Proof.
  induction t using term_forall_list_ind;
    cbn [parameter_reference annotation_skeleton];
    intro identity; try discriminate.
  - exists n. split; [exact identity|reflexivity].
  - exact (IHt identity).
  - exact (IHt2 identity).
Qed.

(** Unique identities force recognized terms to have the same annotation skeleton. *)
Lemma parameter_reference_skeleton_agrees refs t t' p :
  parameter_identities_unique refs ->
  parameter_reference refs t = Some p ->
  parameter_reference refs t' = Some p ->
  annotation_skeleton t = annotation_skeleton t'.
Proof.
  intros unique left right.
  destruct (parameter_reference_origin refs t p left) as [i [i_id i_term]].
  destruct (parameter_reference_origin refs t' p right) as [j [j_id j_term]].
  now rw i_term j_term (unique i j p i_id j_id).
Qed.

(** Lists recognizing the same unique identities have equal annotation skeletons. *)
Lemma parameter_reference_lists_agree refs xs ys identities :
  parameter_identities_unique refs ->
  map (parameter_reference refs) xs = map (@Some nat) identities ->
  map (parameter_reference refs) ys = map (@Some nat) identities ->
  map annotation_skeleton xs = map annotation_skeleton ys.
Proof.
  intro unique. induction identities as [|p identities ih] in xs, ys |- *;
    intros left right; destruct xs as [|x xs]; destruct ys as [|y ys];
    cbn in left, right; try discriminate; try reflexivity.
  injection left as x_identity xs_identities. injection right as y_identity ys_identities.
  cbn [map]. f_equal.
  - eapply parameter_reference_skeleton_agrees; eassumption.
  - eapply ih; eassumption.
Qed.

(** The recognized prefix agrees with the expected variables after erasing annotations. *)
Lemma uniform_prefix_matches refs next remaining args count expected :
  parameter_identities_unique refs ->
  count <= uniform_prefix refs next remaining args ->
  map (parameter_reference refs) expected =
    map (@Some nat) (seq next count) ->
  map annotation_skeleton (firstn count args) = map annotation_skeleton expected.
Proof.
  intros unique bound expected_ids.
  eapply parameter_reference_lists_agree; [exact unique| |exact expected_ids].
  exact (uniform_prefix_arguments refs next remaining args count bound).
Qed.

(** Lift over one new binder while preserving parameter recognition. *)
Lemma parameter_reference_shift_cons reference refs t :
  parameter_reference (reference :: refs) (lift0 1 t) =
    parameter_reference refs t.
Proof.
  induction t using term_forall_list_ind;
    cbn [lift parameter_reference]; auto.
Qed.

(** Prepending anonymous binders preserves uniqueness of tracked identities. *)
Lemma parameter_identities_unique_prefix refs depth :
  parameter_identities_unique refs ->
  parameter_identities_unique (repeat None depth ++ refs).
Proof.
  intro unique. induction depth as [|depth ih]; [exact unique|].
  intros [|i] [|j] p left right; cbn [repeat app nth] in left, right;
    try discriminate. f_equal. exact (ih i j p left right).
Qed.

(** A recognized identity beyond inserted binders comes from its original position. *)
Lemma parameter_reference_insert_lookup (near far : list (option nat)) extra i p :
  nth i (near ++ repeat None extra ++ far) None = Some p ->
  exists j, nth j (near ++ far) None = Some p /\
    i = lift_renaming extra #|near| j.
Proof.
  induction near as [|reference near ih] in i |- *.
  - cbn [app length]. rw parameter_reference_prefix_lookup.
    destruct (i <? extra) eqn:inside; [discriminate|]. intro found.
    exists (i - extra). split; [exact found|].
    unfold lift_renaming. cbn. apply Nat.ltb_ge in inside. lia.
  - destruct i as [|i]; cbn [app nth length].
    + intro found. exists 0. split; [exact found|reflexivity].
    + intro found. destruct (ih i found) as [j [source target]].
      exists (S j). split; [exact source|].
      rw -(shiftn_lift_renaming extra 1 #|near| (S j)) shiftn_1_S.
      change (S i = S (lift_renaming extra #|near| j)).
      now rw target.
Qed.

(** Inserting anonymous binders preserves uniqueness of tracked identities. *)
Lemma parameter_identities_unique_insert near far extra :
  parameter_identities_unique (near ++ far) ->
  parameter_identities_unique (near ++ repeat None extra ++ far).
Proof.
  intros unique i j p left right.
  destruct (parameter_reference_insert_lookup near far extra i p left)
    as [i' [left' ->]].
  destruct (parameter_reference_insert_lookup near far extra j p right)
    as [j' [right' ->]].
  now rw (unique i' j' p left' right').
Qed.

(** Compare a recognized prefix with expected variables lifted across inserted binders. *)
Lemma uniform_prefix_insert_matches near far extra next remaining args count expected :
  parameter_identities_unique (near ++ far) ->
  count <= uniform_prefix
    (near ++ repeat None extra ++ far) next remaining args ->
  map (parameter_reference (near ++ far)) expected =
    map (@Some nat) (seq next count) ->
  map annotation_skeleton (firstn count args) =
  map annotation_skeleton (map (lift extra #|near|) expected).
Proof.
  intros unique checked identities.
  eapply uniform_prefix_matches; [now apply parameter_identities_unique_insert|exact checked|].
  rw map_map. transitivity
    (map (parameter_reference (near ++ far)) expected);
    [|exact identities].
  apply map_ext. intro t. rw lift_rename.
  apply parameter_reference_rename. apply parameter_reference_embedding_insert.
Qed.

(** Parameter tracking adds one position per declaration, including let-ins. *)
Lemma parameter_references_length params next refs :
  #|parameter_references params next refs| = #|params| + #|refs|.
Proof.
  induction params as [|[na [value|] A sd] params ih] in next, refs |- *;
    cbn; rw ?ih; cbn; lia.
Qed.

(** Universe instantiation preserves all tracked parameter identities. *)
Lemma parameter_references_instance params next refs u :
  parameter_references (subst_instance u params) next refs =
    parameter_references params next refs.
Proof.
  induction params as [|[na [value|] A sd] params ih] in next, refs |- *;
    cbn [subst_instance subst_instance_context map_context_su
      parameter_references map_decl decl_body];
    try reflexivity; apply ih.
Qed.

(** Split the tracked identities after instantiating the parameter context. *)
Lemma parameter_references_instantiated_partition params u uniform nonuniform :
  subst_instance u params = nonuniform ++ uniform ->
  parameter_references (List.rev nonuniform)
    (context_assumptions uniform) [] ++
    parameter_references (List.rev uniform) 0 [] =
  parameter_references (List.rev params) 0 [].
Proof.
  intro partition. rw -parameter_references_partition -partition.
  change (parameter_references
    (List.rev (map (subst_instance u) params)) 0 [] =
    parameter_references (List.rev params) 0 []).
  rw -map_rev. apply parameter_references_instance.
Qed.

(** Renaming changes binder references while preserving the sorts that
    determine whether an arity lift is trivial. *)
Lemma trivial_arity_lift_rename Σ T s' f :
  trivial_arity_lift Σ (rename f T) s' = trivial_arity_lift Σ T s'.
Proof.
  induction T in f |- *; cbn [rename trivial_arity_lift]; try reflexivity.
  now rw rename_arity_up_sort IHT2.
Qed.

(** Renaming keeps the variable at the bottom of the same chain of lifts. *)
Lemma trivial_parameter_lifts_rename Σ arg f :
  trivial_parameter_lifts Σ (rename f arg) = trivial_parameter_lifts Σ arg.
Proof.
  induction arg in f |- *; cbn [rename trivial_parameter_lifts]; try reflexivity.
  - now rw IHarg.
  - now rw trivial_arity_lift_rename IHarg2.
Qed.

(** Inserting binders by renaming preserves the lift test for a recursive field. *)
Lemma check_uniform_field_lifts_rename Σ kn ninds u count ty f :
  check_uniform_field_lifts Σ kn ninds u count (rename f ty) =
  check_uniform_field_lifts Σ kn ninds u count ty.
Proof.
  induction ty using term_forall_list_ind in f |- *; cbn [rename check_uniform_field_lifts]; try reflexivity.
  - apply IHty2.
  - apply IHty3.
  - match goal with |- (if ?same then _ else _) = _ => destruct same end; [|reflexivity].
    rw firstn_map forallb_map.
    induction (firstn count args) as [|a rest ih]; cbn; [reflexivity|].
    now rw trivial_parameter_lifts_rename ih.
  - apply IHty.
  - apply IHty2.
Qed.

From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec PCUICTyping
  PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICConversionBoundary
  PCUICClosedTyp PCUICWfUniverses PCUICTelescopeWf PCUICGlobalEnv.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalSound PCUICProductChains.

Section TrivialLiftConversion.
Import ComputationalSoundness.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** A trivial arity lift preserves the underlying product type. *)
Local Lemma trivial_arity_type_conversion T s' Γ r r' :
  trivial_arity_lift Σ T s' = true ->
  Σ ⨾ Γ ⊢ T : tSort r ->
  Σ ⨾ Γ ⊢ PCUICAst.arity_up T s' : tSort r' ->
  Σ ⨾ Γ ⊢ T ≡ PCUICAst.arity_up T s' : tSort r.
Proof.
  induction T in Γ, r, r' |- *; simpl; try discriminate.
  - intros equal source target.
    eapply conv_retarget; [|exact source].
    apply conv_Sort.
    + exact (typing_wf_local source).
    + exact (conv_boundary_Sort_wf source).
    + exact (conv_boundary_Sort_wf target).
    + exact ((proj1 (syntactic_eq_sort_spec _ _ _) equal)).
  - move/andP=> [equal trivial] source target.
    pose proof (inversion_Prod_dom source) as domain.
    pose proof (inversion_Prod_codom source) as codomain.
    pose proof (inversion_Prod_codom target) as raised.
    eapply conv_retarget; [|exact source].
    eapply conv_Prod.
    + reflexivity.
    + apply eq_sort_refl.
    + exact (typing_wf_sort wfΣ (vass_s_sorted domain)).
    + exact ((proj1 (syntactic_eq_sort_spec _ _ _) equal)).
    + exact (typing_wf_sort wfΣ raised).
    + exact domain.
    + apply conv_Refl. exact (vass_s_sorted domain).
    + exact (IHT2 _ _ _ trivial codomain raised).
Qed.

(** At an arity, conversion of a trivial lift is proved by applying both
    functions to the same bound variable and comparing their results. *)
Local Lemma trivial_up_at_conversion T s' Γ s r r' f :
  use_cumulativity = true ->
  trivial_arity_lift Σ T s' = true ->
  PCUICAst.arity_concl T = Some s ->
  PCUICAst.arity_relevant T ->
  wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) s s' ->
  Σ ⨾ Γ ⊢ T : tSort r ->
  Σ ⨾ Γ ⊢ PCUICAst.arity_up T s' : tSort r' ->
  Σ ⨾ Γ ⊢ f : T ->
  Σ ⨾ Γ ⊢ PCUICAst.up_at T s' f ≡ f : T.
Proof.
  intros cumulative.
  induction T in Γ, s, r, r', f |- *; intros trivial concl relevant target_sort order source target fn;
    try solve [discriminate].
  - cbn [PCUICAst.up_at PCUICAst.arity_concl] in *.
    injection concl as <-.
    pose proof (trivial_arity_type_conversion _ _ _ _ _ trivial source target) as arity_conv.
    eapply conv_retarget.
    2: exact (type_Conv _ _ _ _ _ _ (type_Up _ _ _ _ _ cumulative fn target_sort order) source
      (conv_Sym _ _ _ _ _ _ arity_conv)).
    apply conv_up_refl; [exact cumulative|exact fn|exact target_sort|].
    exact (proj1 (syntactic_eq_sort_spec _ _ _) trivial).
  - pose proof (trivial_arity_type_conversion _ _ _ _ _ trivial source target) as arity_conv.
    pose proof (type_up_at cumulative fn source concl relevant target_sort order target) as raised_fn.
    pose proof (type_Conv _ _ _ _ _ _ raised_fn source (conv_Sym _ _ _ _ _ _ arity_conv)) as lowered_fn.
    move/andP: trivial=> [_ trivial].
    move/andP: relevant=> [_ relevant].
    pose proof (inversion_Prod_dom source) as domain.
    pose proof (inversion_Prod_codom source) as codomain.
    pose proof (typing_wf_local codomain) as extended.
    cbn [PCUICAst.up_at].
    eapply conv_η_fun; [exact domain|exact codomain|exact lowered_fn|exact fn|].
    pose proof (weakening Σ Γ [_] _ _ wfΣ extended fn) as fn1.
    pose proof (weakening Σ Γ [_] _ _ wfΣ extended lowered_fn) as lifted1.
    pose proof (weakening Σ Γ [_] _ _ wfΣ extended source) as source1.
    cbn [length lift] in fn1, source1.
    cbn [length lift PCUICAst.up_at] in lifted1.
    pose proof (inversion_Prod_dom source1) as domain1.
    pose proof (inversion_Prod_codom source1) as codomain1.
    pose proof (type_Rel Σ _ 0 _ extended eq_refl) as arg.
    cbn in arg.
    pose proof (type_App _ _ _ _ _ _ _ _ _ domain1 codomain1 fn1 arg) as app.
    rw beta_subst_rel0_lift_id in app.
    pose proof (inversion_Prod_codom target) as target_body.
    pose proof (IHT2 _ _ _ _ _ trivial concl relevant target_sort order codomain target_body app) as result.
    eapply conv_Trans.
    + exact (typing_closed_context arg).
    + pose proof (conv_upA_beta typing Σ _ na sA sB (lift0 1 T1) (lift 1 1 T2)
        na sA sB (lift0 1 T1) (lift 1 1 T2) s s' (lift0 1 f) (tRel 0)
        cumulative domain1 codomain1 arg ltac:(now rw lift_arity_concl) lifted1
        ltac:(now rw beta_subst_rel0_lift_id; exact (conv_typing wfΣ _ _ _ _ result).1))
        as beta.
      now rw beta_subst_rel0_lift_id in beta.
    + exact result.
Qed.

(** Uniform parameter recognition may erase lifts, and this conversion
    justifies doing so when every erased lift passes the triviality check. *)
Lemma trivial_parameter_lifts_conversion Γ arg k A :
  trivial_parameter_lifts Σ arg = true ->
  annotation_skeleton arg = tRel k ->
  Σ ⨾ Γ ⊢ arg : A ->
  Σ ⨾ Γ ⊢ arg ≡ tRel k : A.
Proof.
  induction arg in A |- *; simpl; try discriminate.
  - intros _ [= <-] typed. now apply conv_Refl.
  - move/andP=> [equal trivial] reference typed.
    pose proof (typing_tUp_cumulative typed) as cumulative.
    destruct (inversion_tUp typed) as [inner [ws order]].
    eapply conv_retarget; [|exact typed].
    eapply conv_Trans.
    + exact (typing_closed_context typed).
    + apply conv_up_refl; [exact cumulative|exact inner|exact ws|exact ((proj1 (syntactic_eq_sort_spec _ _ _) equal))].
    + eapply conv_retarget.
      * exact (IHarg _ trivial reference inner).
      * exact (conv_typing wfΣ _ _ _ _
          (conv_up_refl typing Σ Γ _ _ _ cumulative inner ws ((proj1 (syntactic_eq_sort_spec _ _ _) equal)))).2.
  - move/andP=> [equal trivial] reference typed.
    destruct (inversion_tUpA_parts typed)
      as (na & sA & sB & D & B & s & r & r' & e & inner & source & concl & ws & order & target).
    subst arg1.
    pose proof (trivial_up_at_conversion _ _ _ _ _ _ _ (typing_tUpA_cumulative typed) equal concl
      (typing_tUpA_relevant typed) ws order source target inner) as lowered.
    eapply conv_retarget; [|exact typed].
    eapply conv_Trans; [exact (typing_closed_context typed)|exact lowered|].
    exact (IHarg2 _ trivial reference inner).
Qed.
End TrivialLiftConversion.

From MetaRocq.PCUIC Require Import PCUICAnnotatedTerm PCUICCtxInst PCUICRenameTyp PCUICRenameConv PCUICConversionBoundary
  PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICNormalCertificateRename PCUICErasureNormalDeterminism.
(** Parameter splitting partitions assumptions, including when uniform
    parameters contain lets. *)
Lemma get_params_sep_counts n mib u uniform nonuniform :
  context_assumptions mib.(ind_params) = mib.(ind_npars) -> n <= mib.(ind_npars) ->
  get_params_sep n mib u = (uniform, nonuniform) ->
  context_assumptions uniform = n /\
  context_assumptions uniform + context_assumptions nonuniform = mib.(ind_npars).
Proof.
  assert (split_counts : forall ds n pre suf,
    n <= context_assumptions ds -> split_parameter_prefix n ds = (pre, suf) ->
    context_assumptions pre = n /\
    context_assumptions pre + context_assumptions suf = context_assumptions ds).
  { intros ds. induction ds as [|[na [value|] A sd] ds ih]; intros k pre suf bound split.
    - destruct k; cbn in *; [injection split as <- <-; cbn; auto|lia].
    - destruct k; cbn in split.
      + injection split as <- <-. cbn. auto.
      + destruct (split_parameter_prefix (S k) ds) as [pre' suf'] eqn:e.
        injection split as <- <-. cbn. apply ih; assumption.
    - destruct k; cbn in split.
      + injection split as <- <-. cbn. auto.
      + destruct (split_parameter_prefix k ds) as [pre' suf'] eqn:e.
        injection split as <- <-. destruct (ih k pre' suf' ltac:(cbn in bound; lia) e).
        cbn. split; lia. }
  intros count bound. unfold get_params_sep.
  destruct (split_parameter_prefix n (List.rev (subst_instance u mib.(ind_params))))
    as [pre suf] eqn:split.
  intros h. injection h as <- <-. rw !context_assumptions_rev.
  assert (size : context_assumptions (List.rev (subst_instance u mib.(ind_params))) = mib.(ind_npars)).
  { now rw context_assumptions_rev context_assumptions_subst_instance count. }
  assert (bound' : n <= context_assumptions (List.rev (subst_instance u mib.(ind_params)))).
  { rw size. exact bound. }
  destruct (split_counts (List.rev (subst_instance u mib.(ind_params))) n pre suf
    bound' split) as [prefix total].
  split; [exact prefix|]. now rw size in total.
Qed.

(** Splitting parameters preserves their declaration order. *)
Lemma split_parameter_prefix_partition n ctx prefix suffix :
  split_parameter_prefix n ctx = (prefix, suffix) -> ctx = prefix ++ suffix.
Proof.
  induction ctx as [|[na [b|] A sd] ctx ih] in n, prefix, suffix |- *;
    destruct n; cbn; try (intros [= <- <-]; reflexivity).
  - destruct (split_parameter_prefix (S n) ctx) as [pre suf] eqn:e.
    intros [= <- <-]. cbn. now rw (ih _ _ _ e).
  - destruct (split_parameter_prefix n ctx) as [pre suf] eqn:e.
    intros [= <- <-]. cbn. now rw (ih _ _ _ e).
Qed.

(** Reassemble the instantiated parameters from the two generated parts. *)
Lemma get_params_sep_partition n mib u uniform nonuniform :
  get_params_sep n mib u = (uniform, nonuniform) ->
  subst_instance u mib.(ind_params) = nonuniform ++ uniform.
Proof.
  unfold get_params_sep.
  destruct (split_parameter_prefix n (List.rev (subst_instance u mib.(ind_params))))
    as [pre suf] eqn:e.
  intros [= <- <-].
  pose proof (split_parameter_prefix_partition _ _ _ _ e) as h.
  apply (f_equal (@List.rev PCUICEnvironment.context_decl)) in h.
  now rw List.rev_involutive List.rev_app_distr in h.
Qed.

(** Separate the closed prefix of a typed telescope instantiation. *)
Lemma ctx_inst_closed_prefix
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) base uniform prefix :
  wf_local Σ uniform -> wf_local Σ (base ,,, uniform ,,, prefix) ->
  ctx_inst (typing Σ) (base ,,, uniform ,,, prefix) (to_extended_list_k uniform #|prefix|) (List.rev uniform).
Proof.
  intros outer local.
  pose proof (All_local_env_app_inv (All_local_env_app_inv local).1).1 as base_local.
  pose proof (ctx_inst_closed_self outer base_local) as self.
  pose proof (ctx_inst_nren (nren_weaken local) self) as moved.
  rewrite (rename_closed_telescope _ (closed_wf_local wfΣ outer)) in moved.
  assert (canonical : map (rename (lift_renaming #|prefix| 0)) (to_extended_list uniform) =
    to_extended_list_k uniform #|prefix|).
  { unfold to_extended_list. rewrite <- (Nat.add_0_r #|prefix|) at 2.
    rewrite lift_to_extended_list_k. apply map_ext. intro t. symmetry. apply lift_rename. }
  rw canonical in moved. exact moved.
Qed.

(** Recognized uniform arguments agree with the canonical variables after annotation erasure. *)
Lemma uniform_skeleton_agreement uniform offset args :
  map annotation_skeleton args = map annotation_skeleton (to_extended_list_k uniform offset) ->
  All2 (fun a a' => (∑ i, (annotation_skeleton a = tRel i) × (a' = tRel i))) args (to_extended_list_k
    uniform offset).
Proof.
  generalize (to_extended_list_k_spec uniform offset).
  generalize (to_extended_list_k uniform offset) as canonical.
  intros canonical.
  induction canonical as [|a' rest ih] in args |- *;
    destruct args; cbn; intros rels viewed; try discriminate; constructor.
  - destruct a'; try solve [exfalso; destruct (Forall_inv rels) as [? [bad _]]; discriminate].
    exists n. injection viewed as head _. now split.
  - apply ih; [exact (Forall_inv_tail rels)|now injection viewed].
Qed.

(** The generator's canonical parameter variables carry the consecutive
    identities assigned by the uniform-prefix pass, including parameter lets. *)
Local Lemma parameter_references_context_arguments ctx next :
  map (parameter_reference
    (parameter_references (List.rev ctx) next []))
    (context_arguments ctx 0) =
  map (@Some nat) (seq next (context_assumptions ctx)).
Proof.
  induction ctx as [|[na [value|] A sd] ctx ih] in next |- *; try reflexivity;
    rw context_arguments_cons; cbn [List.rev]; rw parameter_references_app context_assumptions_rev;
    cbn [parameter_references decl_body context_assumptions].
  - rw map_map. transitivity
      (map (parameter_reference
        (parameter_references (List.rev ctx) next []))
        (context_arguments ctx 0)); [|apply ih].
    apply map_ext. intro t. apply parameter_reference_shift_cons.
  - rw map_app map_map. cbn [map parameter_reference nth].
    rw seq_S map_app. cbn [map]. f_equal.
    transitivity (map (parameter_reference
      (parameter_references (List.rev ctx) next []))
      (context_arguments ctx 0)); [|apply ih].
    apply map_ext. intro t. apply parameter_reference_shift_cons.
Qed.

(** Select the uniform variables from the full parameter argument list. *)
Local Lemma context_arguments_uniform_prefix uniform nonuniform :
  firstn (context_assumptions uniform) (context_arguments (nonuniform ++ uniform) 0) =
    context_arguments uniform #|nonuniform|.
Proof.
  rw context_arguments_extended to_extended_list_k_app_ctx Nat.add_0_r
    -!context_arguments_extended.
  rw -(context_arguments_length uniform #|nonuniform|).
  rw firstn_app firstn_all Nat.sub_diag. cbn [firstn]. now rw app_nil_r.
Qed.

(** Canonical uniform arguments carry the expected parameter identities. *)
Local Lemma uniform_parameter_argument_identities uniform nonuniform depth :
  map (parameter_reference
    (repeat None depth ++
      parameter_references (List.rev (nonuniform ++ uniform)) 0 []))
    (context_arguments uniform (depth + #|nonuniform|)) =
  map (@Some nat) (seq 0 (context_assumptions uniform)).
Proof.
  rw -(lift_context_arguments_above uniform #|nonuniform| depth 0 ltac:(lia)).
  rw map_map.
  transitivity (map (parameter_reference
    (parameter_references (List.rev (nonuniform ++ uniform)) 0 []))
    (context_arguments uniform #|nonuniform|)).
  - apply map_ext. intro t. rw lift_rename. apply parameter_reference_rename.
    exact (parameter_reference_embedding_insert []
      (parameter_references (List.rev (nonuniform ++ uniform)) 0 []) depth).
  - rw -context_arguments_uniform_prefix -firstn_map
      parameter_references_context_arguments firstn_map.
    rw (firstn_seq_bound 0 (context_assumptions uniform)
      (context_assumptions (nonuniform ++ uniform)) ltac:(rw context_assumptions_app; lia)).
    reflexivity.
Qed.

(** Compare uniform arguments after inserting binders at the parameter split. *)
Lemma uniform_prefix_split_inserted uniform nonuniform args remaining depth extra :
  context_assumptions uniform <= uniform_prefix
    (repeat None depth ++
      parameter_references (List.rev nonuniform)
        (context_assumptions uniform) [] ++ repeat None extra ++
      parameter_references (List.rev uniform) 0 [])
    0 remaining args ->
  map annotation_skeleton (firstn (context_assumptions uniform) args) =
    map annotation_skeleton (context_arguments uniform (extra + (depth + #|nonuniform|))).
Proof.
  intro checked.
  pose proof (uniform_prefix_insert_matches
    (repeat None depth ++ parameter_references
      (List.rev nonuniform) (context_assumptions uniform) [])
    (parameter_references (List.rev uniform) 0 [])
    extra 0 remaining args (context_assumptions uniform)
    (context_arguments uniform (depth + #|nonuniform|))) as matched.
  rw -!app_assoc in matched.
  assert (unique : parameter_identities_unique
    (repeat None depth ++
      parameter_references (List.rev nonuniform)
        (context_assumptions uniform) [] ++
      parameter_references (List.rev uniform) 0 [])).
  { rw -parameter_references_partition. apply parameter_identities_unique_prefix.
    apply generated_parameter_identities_unique. }
  specialize (matched unique checked).
  rw -parameter_references_partition in matched.
  specialize (matched (uniform_parameter_argument_identities uniform nonuniform depth)).
  rw length_app repeat_length parameter_references_length List.length_rev in matched.
  cbn [length] in matched. rw Nat.add_0_r in matched.
  rw matched. f_equal. apply lift_context_arguments_above. lia.
Qed.
