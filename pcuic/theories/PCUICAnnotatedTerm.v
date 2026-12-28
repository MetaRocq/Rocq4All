(* Portions adapted from Rocq's tactics/indrec.ml.
   Copyright INRIA, CNRS and contributors.
   Distributed under the GNU Lesser General Public License version 2.1
   (or, at your option, any later version), as is the Rocq source. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICInduction PCUICLiftSubst PCUICContextSubst PCUICAnnotatedSpine
  PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary
  PCUICConversionBoundary PCUICCumulativitySpec PCUICCtxInst
  PCUICSigmaCalculus PCUICRenameDef PCUICRenameTyp PCUICSubstitution PCUICSubslet
  PCUICRenameConv PCUICInstDef PCUICInstConv PCUICWeakeningConv PCUICWeakeningTyp
  PCUICAnnotatedCumulTyping PCUICConversionChain PCUICAlphaAdmissible
  PCUICTelescopeWf PCUICUnivSubstitutionTyp PCUICCaseInstantiation PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICContextSelfInstantiation.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Import PCUICEnvironment OptionMonadNotation.

Set Default Goal Selector "!".

(** * Construction of terms with their PCUIC annotations *)

(** A value, its assigned type, and the sort of that type.
    These are computational data. [annotated_term_typing] states their typing
    invariant in a particular environment and context. *)
Record annotated_term := {
  annotated_value : term;
  annotated_type : term;
  annotated_sort : sort
}.

(** List the assumption variables in application order, shifted by [offset]. *)
Definition context_arguments (ctx : context) (offset : nat) : list term :=
  to_extended_list_k ctx offset.

(** Close a type over a context and compute the sort of the resulting telescope. *)
Definition close_prods ctx s body : term * sort :=
  (it_mkProd_or_LetIn ctx s body, it_sort_of_prod ctx s).

(** Abstract a term over a context and close its assigned type over the same binders. *)
Definition close_lambdas ctx (body : annotated_term) : annotated_term :=
  let Ts :=
    it_type_of_lambda_or_LetIn ctx (body.(annotated_type), body.(annotated_sort)) in
  {| annotated_value := it_mkLambda_or_LetIn ctx body.(annotated_type)
       body.(annotated_sort) body.(annotated_value);
     annotated_type := Ts.1;
     annotated_sort := Ts.2 |}.

(** Decompose a type through products, lets, and explicit universe lifts.
    Crossing a lift recovers the source sort for the underlying type. *)
Fixpoint decompose_prod_decls (t : term) (s : sort) : context * term * sort :=
  match t with
  | tUp source _ A => decompose_prod_decls A source
  | tProd na sA sB A B =>
    let '(ctx, head, r) := decompose_prod_decls B sB in
    (ctx ++ [vass na sA A], head, r)
  | tLetIn na sA value A B _ =>
    let '(ctx, head, r) := decompose_prod_decls B s in
    (ctx ++ [vdef na sA value A], head, r)
  | _ => ([], t, s)
  end.

(** Apply a telescope in declaration order. Lets extend the substitution
    without consuming arguments. Return [None] if the argument count differs
    from the number of assumptions. *)
Definition apply_telescope (decls : context) result result_sort
    f (values args : list term) : option annotated_term :=
  let* sub := make_context_subst decls args values in
  Some {| annotated_value := mkApps f (app_spine_tel decls result_sort result values args);
          annotated_type := subst sub 0 result;
          annotated_sort := result_sort |}.

(** Apply a source type without rebuilding its product annotations. In
    particular, a stored codomain sort may be larger than the least sort of
    the remaining telescope. Substitution instantiates binders as they are
    consumed; it does not expose products hidden behind an alias. *)
Fixpoint apply_source_type (ty : term) (s : sort) f (values args : list term)
    : option annotated_term :=
  match ty with
  | tUp source _ A => apply_source_type A source f values args
  | tProd na sA sB A B =>
    match args with
    | [] => None
    | arg :: args =>
      apply_source_type B sB
        (tApp na sA sB (subst values 0 A) (subst values 1 B) f arg)
        (arg :: values) args
    end
  | tLetIn _ _ value _ body _ =>
    apply_source_type body s f (subst values 0 value :: values) args
  | _ =>
    match args with
    | [] => Some {| annotated_value := f; annotated_type := subst values 0 ty;
                    annotated_sort := s |}
    | _ => None
    end
  end.

(** Apply a local variable using the telescope recovered from its lifted declaration. *)
Definition apply_rel (Γ : context) position args : option annotated_term :=
  let* d := nth_error Γ position in
  let '(ctx, result, r) := decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) in
  apply_telescope (List.rev ctx) result r (tRel position) [] args.

(** Apply a source field using its declared annotations. *)
Definition apply_source_rel (Γ : context) position args : option annotated_term :=
  let* d := nth_error Γ position in
  apply_source_type (lift0 (S position) d.(decl_type)) d.(decl_sort)
    (tRel position) [] args.

(** Count product binders through let-ins and universe lifts. *)
Fixpoint product_arity (t : term) : nat :=
  match t with
  | tProd _ _ _ _ body => S (product_arity body)
  | tLetIn _ _ _ _ body _ | tUp _ _ body => product_arity body
  | _ => 0
  end.

(** Apply a parallel substitution to the value and assigned type.
    The sort is unchanged by substitution of local variables. *)
Definition inst_annotated_term σ (out : annotated_term) : annotated_term :=
  {| annotated_value := inst σ out.(annotated_value);
     annotated_type := inst σ out.(annotated_type);
     annotated_sort := out.(annotated_sort) |}.

(** Look up a de Bruijn variable and lift its declared type into [Γ]. *)
Definition annotated_rel (Γ : context) (position : nat) : option annotated_term :=
  let* d := nth_error Γ position in
  Some {| annotated_value := tRel position;
          annotated_type := lift0 (S position) d.(decl_type);
          annotated_sort := d.(decl_sort) |}.

(** Abstract one declaration over a term. Let binders instantiate the result type. *)
Definition annotated_lambda (d : context_decl) (body : annotated_term) : annotated_term :=
  close_lambdas [d] body.

(** Apply a function with a syntactic product type to one argument.
    Drop leading universe lifts before reading the product annotation.
    A head let or any other non-product returns [None]. *)
Local Fixpoint annotated_app_type (ty : term) (f arg : term) : option annotated_term :=
  match ty with
  | tUp _ _ A => annotated_app_type A f arg
  | tProd na sA sB A B =>
    Some {| annotated_value := tApp na sA sB A B f arg;
            annotated_type := subst0 [arg] B;
            annotated_sort := sB |}
  | _ => None
  end.

(** Apply an annotated function to one argument using its assigned type. *)
Definition annotated_app (f : annotated_term) (arg : term) : option annotated_term :=
  annotated_app_type f.(annotated_type) f.(annotated_value) arg.

(** Lift the free variables of a value and its assigned type at cutoff [k]. *)
Definition lift_annotated_term n k (out : annotated_term) : annotated_term :=
  {| annotated_value := lift n k out.(annotated_value);
     annotated_type := lift n k out.(annotated_type);
     annotated_sort := out.(annotated_sort) |}.

(** Substitute [values] at cutoff [k] in the value and its assigned type. *)
Definition subst_annotated_term values k (out : annotated_term) : annotated_term :=
  {| annotated_value := subst values k out.(annotated_value);
     annotated_type := subst values k out.(annotated_type);
     annotated_sort := out.(annotated_sort) |}.

(** Instantiate universes throughout an annotated term, including its sort. *)
Definition subst_instance_annotated_term u (out : annotated_term) : annotated_term :=
  {| annotated_value := subst_instance u out.(annotated_value);
     annotated_type := subst_instance u out.(annotated_type);
     annotated_sort := subst_instance_sort u out.(annotated_sort) |}.

(** * Structural properties *)

(** Successful telescope application agrees with the annotated application
    spine and its complete substitution, including entries for lets. *)
Lemma apply_telescope_spine decls result s f values args out :
  apply_telescope decls result s f values args = Some out ->
  ∑ sub,
    (make_context_subst decls args values = Some sub) ×
    (out.(annotated_value) = mkApps f (app_spine_tel decls s result values args)) ×
    (out.(annotated_type) = subst sub 0 result).
Proof.
  unfold apply_telescope.
  destruct (make_context_subst decls args values) as [sub|]; [|discriminate].
  intros [= <-]. exists sub. repeat split; reflexivity.
Qed.

(** The generator lists the assumptions in their standard argument order. *)
Lemma context_arguments_extended ctx k :
  context_arguments ctx k = to_extended_list_k ctx k.
Proof. reflexivity. Qed.

(** An indexed view of the standard context arguments. *)
Lemma context_arguments_mapi ctx offset :
  context_arguments ctx offset = List.rev (flat_map (fun id =>
    match id.2.(decl_body) with
    | None => [tRel (offset + id.1)]
    | Some _ => []
    end) (mapi (fun i d => (i, d)) ctx)).
Proof.
  unfold context_arguments, to_extended_list_k. symmetry. rw reln_alt_eq app_nil_r.
  f_equal. unfold mapi.
  assert (walk : forall ctx start,
    flat_map (fun id => match id.2.(decl_body) with
      | None => [tRel (offset + id.1)] | Some _ => [] end)
      (mapi_rec (fun i d => (i, d)) ctx start) = reln_alt (offset + start) ctx).
  { intros ds. induction ds as [|[na [b|] A sd] ds ih]; intro start; cbn;
      try reflexivity; rw ih; replace (offset + S start) with (offset + start + 1) by lia;
      reflexivity. }
  rw walk Nat.add_0_r. reflexivity.
Qed.

(** Each assumption contributes one argument, while lets contribute none. *)
Lemma context_arguments_length ctx k :
  #|context_arguments ctx k| = context_assumptions ctx.
Proof.
  rw context_arguments_extended. apply to_extended_list_k_length.
Qed.

(** Concatenation preserves and reflects the absence of lets. *)
Lemma assumption_context_app ctx ctx' :
  is_assumption_context (ctx ++ ctx') =
  (is_assumption_context ctx && is_assumption_context ctx').
Proof.
  induction ctx as [|[na [value|] A sd] ctx ih]; cbn; auto.
Qed.

(** Closing a nonempty assumption telescope always starts with a lambda. *)
Lemma close_lambdas_isLambda ctx value :
  is_assumption_context ctx = true -> ctx <> [] ->
  isLambda (close_lambdas ctx value).(annotated_value) = true.
Proof.
  induction ctx using rev_ind.
  - intros _ nonempty. contradiction.
  - intros allowed _. rw assumption_context_app in allowed.
    move/andP: allowed => [_ last].
    destruct x as [na [body|] A sd]; [discriminate last|].
    cbn [close_lambdas annotated_value]. rw it_mkLambda_or_LetIn_app.
    reflexivity.
Qed.

(** Annotation construction fails exactly on a telescope arity mismatch;
    it does not require a typing derivation. *)
Lemma apply_telescope_success decls result r f values args :
  #|args| = context_assumptions decls ->
  exists out, apply_telescope decls result r f values args = Some out.
Proof.
  intro arity. unfold apply_telescope.
  destruct (make_context_subst_context_assumptions decls args values (eq_sym arity))
    as [sub ->]. eexists. reflexivity.
Qed.

Lemma apply_telescope_arity decls result r f values args out :
  apply_telescope decls result r f values args = Some out ->
  #|args| = context_assumptions decls.
Proof.
  intro success. destruct (apply_telescope_spine _ _ _ _ _ _ _ success)
    as [sub [walk _]].
  exact (make_context_subst_assumption_count _ _ _ _ walk).
Qed.

(** Consuming at least one argument produces an application. An existing
    application also stays an application when the telescope ends in lets. *)
Lemma apply_telescope_isApp decls result result_sort f values args out :
  apply_telescope decls result result_sort f values args = Some out ->
  (isApp f = true \/ args <> []) -> isApp out.(annotated_value) = true.
Proof.
  intro success.
  pose proof (apply_telescope_arity _ _ _ _ _ _ _ success) as count.
  destruct (apply_telescope_spine _ _ _ _ _ _ _ success) as [sub [_ [-> _]]].
  pose proof (map_app_spine_tel_args decls result_sort result values args count) as spine.
  destruct (app_spine_tel decls result_sort result values args) as [|a rest].
  - cbn in spine. subst args. intros [application|absurd]; [exact application|contradiction].
  - intros _. clear spine success. revert f a.
    induction rest as [|b rest ih]; intros f a; [reflexivity|apply ih].
Qed.

Lemma product_arity_lift t n k : product_arity (lift n k t) = product_arity t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; try reflexivity.
  - now rw IHt2.
  - apply IHt3.
  - apply IHt.
Qed.

(** Preserving source annotations does not change which argument spines
    are accepted. Products consume an argument and lets consume none. *)
Lemma apply_source_type_success ty s f values args :
  #|args| = product_arity ty ->
  exists out, apply_source_type ty s f values args = Some out.
Proof.
  induction ty using term_forall_list_ind in s, f, values, args |- *;
    cbn [apply_source_type product_arity];
    try solve [destruct args; [intros _; eexists; reflexivity|discriminate]].
  - destruct args as [|arg args]; [discriminate|].
    intros h. apply IHty2. cbn in h. lia.
  - apply IHty3.
  - apply IHty.
Qed.

(** Conversely, a successful source application consumes the complete
    syntactic telescope, including when its final declarations are lets. *)
Lemma apply_source_type_arity ty s f values args out :
  apply_source_type ty s f values args = Some out ->
  #|args| = product_arity ty.
Proof.
  induction ty using term_forall_list_ind in s, f, values, args |- *;
    cbn [apply_source_type product_arity];
    try solve [destruct args; [reflexivity|discriminate]].
  - destruct args as [|arg args]; [discriminate|].
    intro h. cbn. f_equal. exact (IHty2 _ _ _ _ h).
  - apply IHty3.
  - apply IHty.
Qed.

Lemma product_arity_close_prods ctx s t :
  product_arity (close_prods ctx s t).1 = context_assumptions ctx + product_arity t.
Proof.
  induction ctx as [|[na [value|] A sd] ctx ih] in s, t |- *; try reflexivity.
  - change (product_arity (close_prods ctx s (tLetIn na sd value A t (tSort s))).1 =
      context_assumptions ctx + product_arity t).
    rw ih. reflexivity.
  - change (product_arity (close_prods ctx (Sort.sort_of_product sd s)
      (tProd na sd s A t)).1 = S (context_assumptions ctx) + product_arity t).
    rw ih. cbn [product_arity]. lia.
Qed.

Lemma product_arity_decompose t s :
  let '(ctx, head, _) := decompose_prod_decls t s in
  context_assumptions ctx = product_arity t.
Proof.
  induction t using term_forall_list_ind in s |- *; cbn; try reflexivity.
  - specialize (IHt2 sB). destruct (decompose_prod_decls t2 sB) as [[ctx head] r].
    cbn in IHt2 |- *. rw context_assumptions_app IHt2. cbn. lia.
  - specialize (IHt3 s). destruct (decompose_prod_decls t3 s) as [[ctx head] r].
    cbn in IHt3 |- *. rw context_assumptions_app IHt3. cbn. lia.
  - apply IHt.
Qed.

Lemma apply_rel_success Γ position args d
    (selected : nth_error Γ position = Some d)
    (arity : #|args| = product_arity d.(decl_type)) :
  exists out, apply_rel Γ position args = Some out.
Proof.
  unfold apply_rel. rw selected.
  pose proof (decomposed := product_arity_decompose
    (lift0 (S position) d.(decl_type)) d.(decl_sort)).
  destruct (decompose_prod_decls _ _) as [[ctx result] s].
  apply apply_telescope_success.
  rw context_assumptions_rev decomposed product_arity_lift. exact arity.
Qed.

(** Source-field application has the same arity criterion as generated
    motive application, while retaining the source annotations. *)
Lemma apply_source_rel_success Γ position args d
    (selected : nth_error Γ position = Some d)
    (arity : #|args| = product_arity d.(decl_type)) :
  exists out, apply_source_rel Γ position args = Some out.
Proof.
  unfold apply_source_rel. rw selected.
  apply apply_source_type_success. now rw product_arity_lift.
Qed.

(** A decomposed conclusion has no remaining product or let binder. *)
Lemma decompose_prod_decls_head t s :
  let '(_, head, _) := decompose_prod_decls t s in
  isProd head = false /\
  (match head with tLetIn _ _ _ _ _ _ | tUp _ _ _ => false | _ => true end) = true.
Proof.
  induction t using term_forall_list_ind in s |- *; cbn; try (split; reflexivity).
  - specialize (IHt2 sB). destruct (decompose_prod_decls t2 sB) as [[ctx head] r]. exact IHt2.
  - specialize (IHt3 s). destruct (decompose_prod_decls t3 s) as [[ctx head] r]. exact IHt3.
  - apply IHt.
Qed.

(** A function-valued field can be applied to the assumptions of its own
    telescope after that telescope has been placed in front of the context. *)
Lemma apply_field_under_telescope ctx position d locals :
  nth_error ctx position = Some d ->
  context_assumptions locals = product_arity d.(decl_type) ->
  exists value, apply_source_rel (locals ++ ctx) (position + #|locals|)
    (context_arguments locals 0) = Some value.
Proof.
  intros found arity. eapply apply_source_rel_success with (d := d).
  - rw nth_error_app_ge; [lia|].
    replace (position + #|locals| - #|locals|) with position by lia. exact found.
  - now rw context_arguments_length.
Qed.

(** Applying at least one argument leaves an application at the head, so
    the generated term has no syntactic product binders. *)
Lemma apply_rel_arity_zero ctx position args out :
  apply_rel ctx position args = Some out -> args <> [] ->
  product_arity out.(annotated_value) = 0.
Proof.
  unfold apply_rel. destruct (nth_error ctx position) as [d|]; [|discriminate].
  destruct (decompose_prod_decls _ _) as [[decls head] r].
  intros success nonempty.
  pose proof (app := apply_telescope_isApp _ _ _ _ _ _ _ success (or_intror nonempty)).
  destruct out.(annotated_value); cbn in *; congruence.
Qed.

Lemma decompose_prod_decls_lift ty s n k :
  let '(ctx, head, r) := decompose_prod_decls ty s in
  decompose_prod_decls (lift n k ty) s =
    (lift_context n k ctx, lift n (#|ctx| + k) head, r).
Proof.
  induction ty using term_forall_list_ind in s, k |- *;
    cbn [lift decompose_prod_decls]; try reflexivity.
  - specialize (IHty2 sB (S k)).
    destruct (decompose_prod_decls ty2 sB) as [[ctx head] r] eqn:source.
    rw IHty2. rw lift_context_app length_app. cbn [length Nat.add].
    replace (#|ctx| + 1 + k) with (#|ctx| + S k) by lia. reflexivity.
  - specialize (IHty3 s (S k)).
    destruct (decompose_prod_decls ty3 s) as [[ctx head] r] eqn:source.
    rw IHty3. rw lift_context_app length_app. cbn [length Nat.add].
    replace (#|ctx| + 1 + k) with (#|ctx| + S k) by lia. reflexivity.
  - exact (IHty _ k).
Qed.

(** Source annotations affect application nodes, but the resulting type
    is instantiated by the ordinary telescope substitution, including lets. *)
Lemma apply_source_type_substitution ty s f values args out :
  apply_source_type ty s f values args = Some out ->
  let '(ctx, result, _) := decompose_prod_decls ty s in
  ∑ sub, (make_context_subst (List.rev ctx) args values = Some sub) ×
    (out.(annotated_type) = subst sub 0 result).
Proof.
  induction ty using term_forall_list_ind in s, f, values, args, out |- *;
    intro generated;
    try solve [destruct args; cbn [apply_source_type] in generated;
      [injection generated as <-; exists values; split; reflexivity|discriminate]].
  - destruct args as [|arg args]; [discriminate|].
    cbn [apply_source_type] in generated.
    pose proof (IHty2 sB _ (arg :: values) args out generated) as result.
    destruct (decompose_prod_decls ty2 sB) as [[ctx head] r] eqn:decomposed.
    cbn [decompose_prod_decls]. rw decomposed.
    rw List.rev_app_distr. cbn [List.rev app make_context_subst]. exact result.
  - cbn [apply_source_type] in generated.
    pose proof (IHty3 s f (subst values 0 ty1 :: values) args out generated) as result.
    destruct (decompose_prod_decls ty3 s) as [[ctx head] r] eqn:decomposed.
    cbn [decompose_prod_decls]. rw decomposed.
    rw List.rev_app_distr. cbn [List.rev app make_context_subst]. exact result.
  - exact (IHty _ f values args out generated).
Qed.

Lemma apply_telescope_sort decls result r f values args out :
  apply_telescope decls result r f values args = Some out -> out.(annotated_sort) = r.
Proof.
  unfold apply_telescope.
  destruct (make_context_subst decls args values); [|discriminate].
  intros [= <-]. reflexivity.
Qed.

Lemma apply_rel_result_substitution Γ position d ctx result s args out :
  nth_error Γ position = Some d ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) = (ctx, result, s) ->
  apply_rel Γ position args = Some out ->
  ∑ sub, context_subst ctx args sub ×
    (out.(annotated_type) = subst0 sub result).
Proof.
  intros found decomposed generated.
  unfold apply_rel in generated. rw found decomposed in generated.
  destruct (apply_telescope_spine _ _ _ _ _ _ _ generated) as [sub [substituted [_ result_type]]].
  exists sub. split; [|exact result_type].
  apply make_context_subst_spec in substituted. now rw List.rev_involutive in substituted.
Qed.

(** Putting the recursive block before an existing context preserves each
    local application, lifting precisely the free variables of its annotations. *)
Lemma apply_rel_before_context Γ F n position args out out' :
  apply_rel Γ position args = Some out ->
  apply_rel (lift_context n 0 Γ ++ F) position (map (lift n #|Γ|) args) = Some out' ->
  lift n #|Γ| out.(annotated_value) = out'.(annotated_value).
Proof.
  unfold apply_rel.
  destruct (nth_error Γ position) as [d|] eqn:decl; [|discriminate].
  have inside := nth_error_Some_length decl.
  have inside' : position < #|lift_context n 0 Γ| by now rw lift_context_length.
  rw (nth_error_app1 _ _ inside') nth_error_lift_context decl.
  cbn [option_map map_decl decl_type decl_sort Nat.add].
  have lifted : lift0 (S position) (lift n (#|Γ| - S position) d.(decl_type)) =
     lift n #|Γ| (lift0 (S position) d.(decl_type)).
  { change (lift (S position) 0 (lift n (#|Γ| - S position) d.(decl_type)) = lift n #|Γ| (lift (S
    position) 0 d.(decl_type))). rewrite (permute_lift d.(decl_type) n (#|Γ| - S position) (S position) 0
    ltac:(lia)). f_equal. lia. }
  rw lifted.
  have views := decompose_prod_decls_lift (lift0 (S position) d.(decl_type)) d.(decl_sort) n #|Γ|.
  destruct (decompose_prod_decls _ _) as [[Δ T] s]. rw views.
  intros generated generated'.
  destruct (apply_telescope_spine _ _ _ _ _ _ _ generated) as [sub [_ [value _]]].
  destruct (apply_telescope_spine _ _ _ _ _ _ _ generated') as [sub' [_ [value' _]]].
  rw value value'. change (lift n #|Γ| (mkApps (tRel position) (app_spine Δ s T args)) =
    mkApps (tRel position) (app_spine (lift_context n #|Γ| Δ) s
      (lift n (#|Δ| + #|Γ|) T) (map (lift n #|Γ|) args))).
  rw lift_rename rename_mkApps rename_app_spine rename_context_lift_context.
  cbn [rename]. unfold lift_renaming at 1.
  rw (proj2 (Nat.leb_gt _ _) inside).
  f_equal. f_equal.
  - rw lift_rename. apply rename_ext. intro k. apply shiftn_lift_renaming.
  - apply map_ext. intro t. symmetry. apply lift_rename.
Qed.

(** In an assumption-only telescope the type recorded by lambda closure
    is exactly the product used for the eliminator's public type. *)
Lemma close_lambdas_assumption_annotations ctx A s :
  assumption_context ctx ->
  it_type_of_lambda_or_LetIn ctx (A, s) =
    (it_mkProd_or_LetIn ctx s A, it_sort_of_prod ctx s).
Proof.
  induction ctx as [|[na [b|] ty sd] ctx ih] in A,s |- *.
  - reflexivity.
  - intro h. pose proof (assumption_context_hd _ _ h). discriminate.
  - intro h. apply ih. now apply assumption_context_tl in h.
Qed.

Lemma inst_annotated_term_ids out : inst_annotated_term ids out = out.
Proof. destruct out; unfold inst_annotated_term; cbn [annotated_value annotated_type annotated_sort]. now
  rw !subst_ids. Qed.

Lemma inst_annotated_term_comp σ τ out :
  inst_annotated_term τ (inst_annotated_term σ out) =
  inst_annotated_term (σ ∘s τ) out.
Proof. destruct out; unfold inst_annotated_term; cbn [annotated_value annotated_type annotated_sort]. now
  rw !inst_assoc. Qed.

Lemma inst_annotated_term_subst σ k out :
  inst_annotated_term (⇑^k (subst_consn σ ids)) out =
  subst_annotated_term σ k out.
Proof. destruct out; unfold inst_annotated_term, subst_annotated_term; cbn [annotated_value
  annotated_type annotated_sort]. now rw -!subst_inst. Qed.

Lemma close_lambdas_app ctx ctx' body :
  close_lambdas (ctx ++ ctx') body = close_lambdas ctx' (close_lambdas ctx body).
Proof.
  destruct body; unfold close_lambdas; cbn [annotated_value annotated_type annotated_sort].
  rw it_mkLambda_or_LetIn_app.
  unfold it_type_of_lambda_or_LetIn. rw fold_left_app.
  destruct (fold_left _ ctx (annotated_type0, annotated_sort0)); reflexivity.
Qed.

Lemma close_lambdas_cons d ctx body :
  close_lambdas (d :: ctx) body = close_lambdas ctx (annotated_lambda d body).
Proof. exact (close_lambdas_app [d] ctx body). Qed.

(** * Typing properties *)

Section Typing.
Context {pc : PositivityCriterion} {pst : PositivityStable}.

(** Typing the generator's canonical telescope applications uses the same
    argument-instantiation relation as saturated inductive and constructor
    nodes. This lemma will also apply to constructor methods in the body. *)
Lemma apply_telescope_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) Γ decls result s f values args out U :
  wf Σ ->
  ctx_inst (typing Σ) Γ args (subst_telescope values 0 decls) ->
  typing Σ Γ f (subst values 0 (it_mkProd_or_LetIn (List.rev decls) s result)) ->
  typing Σ Γ (subst values 0 (it_mkProd_or_LetIn (List.rev decls) s result)) U ->
  apply_telescope decls result s f values args = Some out ->
  typing Σ Γ out.(annotated_value) out.(annotated_type).
Proof.
  intros wfΣ arguments head telescope generated.
  destruct (apply_telescope_spine _ _ _ _ _ _ _ generated)
    as [sub [hs [hv ht]]].
  destruct (type_app_spine_tel (wfΣ := wfΣ) Γ decls s result values args f U
    arguments head telescope) as [sub' [hs' typed]].
  rw hs in hs'. injection hs' as <-.
  now rw hv ht.
Qed.

(** Closing a sorted result under its well-formed telescope gives exactly
    the sort computed by the generator. *)
Lemma close_prods_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ ctx s result :
  wf Σ -> typing Σ (ctx ++ Γ) result (tSort s) ->
  typing Σ Γ (close_prods ctx s result).1 (tSort (close_prods ctx s result).2).
Proof.
  intros wfΣ typed. exact (type_annotated_prod (wfΣ := wfΣ) typed).
Qed.

(** A canonical variable type can be applied with the telescope typing
    lemma. The exact type equation is internal to generated motives and
    methods; arbitrary source-field types use the annotation-preserving walk. *)
Lemma apply_rel_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ position args d ctx result s out U :
  wf Σ -> wf_local Σ Γ -> nth_error Γ position = Some d ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) = (ctx, result, s) ->
  lift0 (S position) d.(decl_type) = it_mkProd_or_LetIn ctx s result ->
  typing Σ Γ (it_mkProd_or_LetIn ctx s result) U ->
  ctx_inst (typing Σ) Γ args (List.rev ctx) ->
  apply_rel Γ position args = Some out ->
  typing Σ Γ out.(annotated_value) out.(annotated_type).
Proof.
  intros wfΣ local found decomposed canonical sorted arguments generated.
  unfold apply_rel in generated. rw found decomposed in generated.
  eapply apply_telescope_typing; [exact wfΣ| | | |exact generated].
  - now rw subst_telescope_empty.
  - rw List.rev_involutive subst_empty -canonical.
    exact (type_Rel Σ Γ position d local found).
  - now rw List.rev_involutive subst_empty.
Qed.

Lemma apply_rel_sort_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ position args d ctx s r out U :
  wf Σ -> wf_local Σ Γ -> nth_error Γ position = Some d ->
  decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) =
    (ctx, tSort s, r) ->
  lift0 (S position) d.(decl_type) = it_mkProd_or_LetIn ctx r (tSort s) ->
  typing Σ Γ (it_mkProd_or_LetIn ctx r (tSort s)) U ->
  ctx_inst (typing Σ) Γ args (List.rev ctx) ->
  apply_rel Γ position args = Some out ->
  typing Σ Γ out.(annotated_value) (tSort s).
Proof.
  intros wfΣ local found decomposed canonical sorted arguments generated.
  pose proof (apply_rel_typing Σ Γ position args d ctx (tSort s) r out U
    wfΣ local found decomposed canonical sorted arguments generated) as typed.
  unfold apply_rel in generated. rw found decomposed in generated.
  destruct (apply_telescope_spine _ _ _ _ _ _ _ generated) as [values [_ [_ result]]].
  now rw result in typed.
Qed.

Lemma typing_let_type_zeta {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ f na sd value A body annotation :
  wf Σ ->
  typing Σ Γ f (tLetIn na sd value A body annotation) ->
  typing Σ Γ f (body{0 := value}).
Proof.
  intros wfΣ head.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) head) as [r sorted].
  destruct (inversion_tLetIn sorted) as [annotation_sort [declaration [annotation_typed body_typed]]].
  assert (zeta : convSpec0 typing Σ Γ
    (tLetIn na sd value A body annotation) (body{0 := value}) (annotation{0 := value})).
  { eapply conv_zeta; eassumption. }
  pose proof (conversion_retype wfΣ zeta sorted) as converted.
  eapply type_Conv; [exact head| |exact converted].
  exact (conv_typing wfΣ _ _ _ _ converted).2.
Qed.

(** Typing the annotation-preserving source application walk, including
    source lets. Argument typing uses the same instantiation relation as the
    canonical application walk, but product annotations come from the source. *)
Lemma apply_source_type_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ ty s f values args out :
  wf Σ ->
  ctx_inst (typing Σ) Γ args
    (subst_telescope values 0 (List.rev (decompose_prod_decls ty s).1.1)) ->
  typing Σ Γ f (subst values 0 ty) ->
  apply_source_type ty s f values args = Some out ->
  typing Σ Γ out.(annotated_value) out.(annotated_type).
Proof.
  intro wfΣ. induction ty using term_forall_list_ind in s, f, values, args, out |- *;
    intros arguments head generated;
    try solve [destruct args; cbn [apply_source_type] in generated;
      [injection generated as <-; exact head|discriminate]].
  - destruct args as [|arg args]; [discriminate|].
    destruct (decompose_prod_decls ty2 sB) as [[ctx result] r] eqn:decomposed.
    cbn [decompose_prod_decls] in arguments. rw decomposed in arguments.
    cbn [fst List.rev] in arguments. rw List.rev_app_distr in arguments.
    cbn [List.rev app] in arguments. rw subst_telescope_cons in arguments.
    cbn [map_decl vass decl_body decl_type] in arguments. depelim arguments.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) head) as [U sorted].
    cbn [subst] in sorted, head.
    pose proof (annotated_prod_decl sorted) as domain.
    pose proof (inversion_Prod_codom sorted) as codomain.
    cbn [apply_source_type] in generated.
    refine (IHty2 sB _ (arg :: values) args out _ _ generated).
    + rw decomposed. cbn [fst].
      rw (subst_app_telescope [arg] values 0 (List.rev ctx)). exact arguments.
    + rw (subst_app_simpl [arg] values 0). cbn [subst].
      eapply type_App; eassumption.
  - destruct (decompose_prod_decls ty3 s) as [[ctx result] r] eqn:decomposed.
    cbn [decompose_prod_decls] in arguments. rw decomposed in arguments.
    cbn [fst List.rev] in arguments. rw List.rev_app_distr in arguments.
    cbn [List.rev app] in arguments. rw subst_telescope_cons in arguments.
    cbn [map_decl vdef decl_body decl_type] in arguments. depelim arguments.
    cbn [subst] in head.
    pose proof (typing_let_type_zeta Σ Γ f _ _ _ _ _ _ wfΣ head) as reduced.
    rw /subst1 -(subst_app_simpl [subst values 0 ty1] values 0) in reduced.
    eapply IHty3; [|exact reduced|exact generated].
    rw decomposed. cbn [fst].
    now rw subst_app_telescope.
  - cbn [subst] in head.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) head) as [U sorted].
    destruct (inversion_tUp sorted) as [source [target lifted]].
    eapply IHty; [exact arguments| |exact generated].
    exact (type_Lower Σ Γ _ _ _ _ (typing_tUp_cumulative sorted) head source target lifted).
Qed.

(** Decomposition retains the original head and a typing derivation for it,
    even when source let annotations are not syntactic sorts. *)
Lemma decompose_prod_decls_head_typing {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ ty s U :
  wf Σ -> typing Σ Γ ty U ->
  let '(locals, head, _) := decompose_prod_decls ty s in
  ∑ T, typing Σ (locals ++ Γ) head T.
Proof.
  intro wfΣ. induction ty using term_forall_list_ind in Γ, s, U |- *; intro typed;
    cbn [decompose_prod_decls]; try solve [exists U; exact typed].
  - pose proof (inversion_Prod_codom typed) as body.
    specialize (IHty2 _ sB _ body).
    destruct (decompose_prod_decls ty2 sB) as [[locals head] r].
    now rw -app_assoc.
  - destruct (inversion_LetIn_body (wfΣ := wfΣ) typed) as [T body].
    specialize (IHty3 _ s _ body).
    destruct (decompose_prod_decls ty3 s) as [[locals head] r].
    now rw -app_assoc.
  - exact (IHty _ _ _ (inversion_tUp typed).1).
Qed.

Lemma close_lambdas_typing_prod {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ (out : annotated_term) :
  wf Σ ->
  typing Σ (Δ ++ Γ) out.(annotated_value) out.(annotated_type) ->
  typing Σ (Δ ++ Γ) out.(annotated_type) (tSort out.(annotated_sort)) ->
  typing Σ Γ (close_lambdas Δ out).(annotated_value)
    (close_prods Δ out.(annotated_sort) out.(annotated_type)).1.
Proof.
  intros wfΣ typed sorted.
  exact (type_annotated_lambda_prod (wfΣ := wfΣ) typed sorted).
Qed.

(** Both annotations of a well-typed constructed term are justified in [Γ]. *)
Definition annotated_term_typing {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) (out : annotated_term) : Type :=
  typing Σ Γ out.(annotated_value) out.(annotated_type) ×
  typing Σ Γ out.(annotated_type) (tSort out.(annotated_sort)).

Lemma close_lambdas_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ body :
  wf Σ -> annotated_term_typing Σ (Δ ++ Γ) body ->
  annotated_term_typing Σ Γ (close_lambdas Δ body).
Proof.
  intros wfΣ [typed sorted].
  exact (type_annotated_lambda (wfΣ := wfΣ) typed sorted).
Qed.

Lemma annotated_lambda_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ d body :
  wf Σ -> annotated_term_typing Σ (d :: Γ) body ->
  annotated_term_typing Σ Γ (annotated_lambda d body).
Proof. exact (close_lambdas_typing Σ Γ [d] body). Qed.

Lemma annotated_rel_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ i out :
  wf Σ -> wf_local Σ Γ -> annotated_rel Γ i = Some out ->
  annotated_term_typing Σ Γ out.
Proof.
  intros wfΣ local. unfold annotated_rel.
  destruct (nth_error Γ i) as [d|] eqn:found; [|discriminate].
  intros [= <-]. split; [exact (type_Rel Σ Γ i d local found)|].
  destruct (All_local_env_nth_error_weaken wfΣ local found) as [_ [s [sorted evidence]]].
  destruct evidence as [[sort_eq _]]. cbn in sort_eq, sorted. now subst s.
Qed.

Lemma annotated_app_product_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ f arg out na sA sB A B :
  wf Σ -> annotated_term_typing Σ Γ f ->
  f.(annotated_type) = tProd na sA sB A B ->
  typing Σ Γ arg A ->
  annotated_app f arg = Some out ->
  annotated_term_typing Σ Γ out.
Proof.
  intros wfΣ [head sorted] product argument.
  unfold annotated_app. rw product. cbn. intros [= <-].
  rw product in head, sorted.
  pose proof (annotated_prod_decl sorted) as domain.
  pose proof (inversion_Prod_codom sorted) as codomain.
  split.
  - eapply type_App; eassumption.
  - change (typing Σ Γ (subst0 [arg] B) (subst0 [arg] (tSort sB))).
    exact (substitution0 (wfΣ := wfΣ) codomain argument).
Qed.

Lemma lift_annotated_term_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Δ body :
  wf Σ.1 -> wf_local Σ (Δ ++ Γ) -> annotated_term_typing Σ Γ body ->
  annotated_term_typing Σ (Δ ++ Γ) (lift_annotated_term #|Δ| 0 body).
Proof.
  intros wfΣ local [typed sorted]. split;
    [exact (weakening Σ Γ Δ _ _ wfΣ local typed)|
     exact (weakening Σ Γ Δ _ _ wfΣ local sorted)].
Qed.

Lemma subst_annotated_term_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ Γ' Δ σ body :
  wf Σ -> subslet Σ Γ σ Γ' ->
  annotated_term_typing Σ (Δ ++ Γ' ++ Γ) body ->
  annotated_term_typing Σ (subst_context σ 0 Δ ++ Γ)
    (subst_annotated_term σ #|Δ| body).
Proof.
  intros wfΣ sub [typed sorted]. split;
    [exact (substitution (wfΣ := wfΣ) sub typed)|
     exact (substitution (wfΣ := wfΣ) sub sorted)].
Qed.

Lemma subst_instance_annotated_term_typing {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ φ u body :
  wf_ext_wk Σ -> consistent_instance_ext (Σ.1, φ) Σ.2 u ->
  annotated_term_typing Σ Γ body ->
  annotated_term_typing (Σ.1, φ) (subst_instance u Γ)
    (subst_instance_annotated_term u body).
Proof.
  intros wfΣ consistent [typed sorted]. split;
    [exact (typing_subst_instance (wfΣ := wfΣ) consistent typed)|
     exact (typing_subst_instance (wfΣ := wfΣ) consistent sorted)].
Qed.

End Typing.

(** * Canonical arguments under context operations *)

(** Lifting below all listed arguments shifts their common offset. *)
Lemma lift_context_arguments_above ctx offset n k :
  k <= offset ->
  map (lift n k) (context_arguments ctx offset) =
    context_arguments ctx (n + offset).
Proof.
  intro bound. rw !context_arguments_mapi map_rev map_flat_map.
  f_equal. apply flat_map_ext. intros [i d]. cbn.
  destruct d.(decl_body); cbn; [reflexivity|].
  assert (e : (k <=? offset + i) = true) by (apply Nat.leb_le; lia).
  rw e. f_equal. f_equal. lia.
Qed.

(** Lifting above all listed arguments leaves them unchanged. *)
Lemma lift_context_arguments_below ctx offset n k :
  offset + #|ctx| <= k ->
  map (lift n k) (context_arguments ctx offset) = context_arguments ctx offset.
Proof.
  intro bound. transitivity (map (fun t => t) (context_arguments ctx offset));
    [apply map_ext_in|apply map_id].
  intros t member.
  rw context_arguments_extended in member.
  pose proof (to_extended_list_k_spec ctx offset) as spec.
  apply Forall_forall with (x := t) in spec; [|exact member].
  destruct spec as [i [-> [lo hi]]]. cbn.
  assert (e : (k <=? i) = false) by (apply Nat.leb_gt; lia).
  now rw e.
Qed.

(** Lifting declaration types does not change the listed variable positions. *)
Lemma context_arguments_lift n k ctx offset :
  context_arguments (PCUICEnvironment.lift_context n k ctx) offset = context_arguments ctx offset.
Proof.
  rw !context_arguments_extended.
  unfold to_extended_list_k, lift_context. apply reln_fold.
Qed.

(** Adding one declaration shifts older arguments and adds a variable for an assumption. *)
Lemma context_arguments_cons d ctx :
  context_arguments (d :: ctx) 0 =
    match d.(decl_body) with
    | None => map (lift0 1) (context_arguments ctx 0) ++ [tRel 0]
    | Some _ => map (lift0 1) (context_arguments ctx 0)
    end.
Proof.
  rw !context_arguments_extended to_extended_list_k_cons.
  rw -(to_extended_list_k_lift 1 0 ctx). destruct d.(decl_body); reflexivity.
Qed.

(** List the arguments of concatenated contexts in application order. *)
Lemma context_arguments_app near far offset :
  context_arguments (near ++ far) offset =
    context_arguments far (offset + #|near|) ++ context_arguments near offset.
Proof.
  rw !context_arguments_extended to_extended_list_k_app_ctx.
  replace (offset + #|near|) with (#|near| + offset) by lia. reflexivity.
Qed.

(** Substituting in declaration types preserves the listed variable positions. *)
Lemma context_arguments_inst_context σ Δ k :
  context_arguments (inst_context σ Δ) k = context_arguments Δ k.
Proof.
  rw !context_arguments_extended. unfold to_extended_list_k, inst_context.
  apply reln_fold.
Qed.

(** Expose the source-annotated application of a variable under additional local binders. *)
Lemma source_rel_under_locals Γ position d locals :
  nth_error Γ position = Some d ->
  apply_source_rel (locals ++ Γ) (position + #|locals|)
    (context_arguments locals 0) =
  apply_source_type (lift0 #|locals| (lift0 (S position) d.(decl_type))) d.(decl_sort)
    (tRel (position + #|locals|)) [] (context_arguments locals 0).
Proof.
  intro found. unfold apply_source_rel.
  rw (nth_error_app_ge locals Γ (position + #|locals|) ltac:(lia)).
  replace (position + #|locals| - #|locals|) with position by lia. rw found.
  rw simpl_lift; try lia.
  replace (S (position + #|locals|)) with (#|locals| + S position) by lia. reflexivity.
Qed.

(** List a context extended by one declaration at an arbitrary offset. *)
Lemma context_arguments_cons_offset d ctx offset :
  context_arguments (d :: ctx) offset =
  context_arguments ctx (S offset) ++
    match d.(decl_body) with Some _ => [] | None => [tRel offset] end.
Proof.
  change (d :: ctx) with ([d] ++ ctx).
  rw context_arguments_app (context_arguments_mapi [d]).
  cbn [mapi mapi_rec List.rev flat_map fst snd app length].
  rw Nat.add_0_r. replace (offset + 1) with (S offset) by lia.
  destruct d.(decl_body); reflexivity.
Qed.

(** A substitution fixing assumption positions preserves the canonical arguments. *)
Lemma context_arguments_inst_assumptions ctx offset σ :
  (forall i d, nth_error ctx i = Some d -> d.(decl_body) = None ->
    σ (offset + i) = tRel (offset + i)) ->
  map (inst σ) (context_arguments ctx offset) = context_arguments ctx offset.
Proof.
  induction ctx as [|d ctx ih] in offset |- *; intro fixes; [reflexivity|].
  rw context_arguments_cons_offset map_app.
  assert (tail_fixes : forall i declaration, nth_error ctx i = Some declaration ->
    declaration.(decl_body) = None -> σ (S offset + i) = tRel (S offset + i)).
  { intros i declaration found assumption.
      replace (S offset + i) with (offset + S i) by lia.
      exact (fixes (S i) declaration found assumption). }
  rw (ih (S offset) tail_fixes).
  destruct d.(decl_body) eqn:body; [reflexivity|].
  cbn [map inst]. rw -(Nat.add_0_r offset).
  now rw (fixes 0 d eq_refl body).
Qed.

(** Unfolding local definitions preserves the canonical assumption arguments. *)
Lemma context_arguments_unfold_local_definitions ctx :
  map (inst (unfold_local_definitions ctx)) (context_arguments ctx 0) =
    context_arguments ctx 0.
Proof.
  apply context_arguments_inst_assumptions.
  intros i d found assumption. cbn [Nat.add].
  exact (unfold_local_definitions_assumption ctx i d found assumption).
Qed.
