(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Bool.
From MetaRocq.Utils Require Import utils ReflectEq.
From MetaRocq.Common Require Import BasicAst config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICPropTypeFunctions PCUICWfUniverses.
From MetaRocq.PCUIC.Syntax Require Import PCUICLiftSubst PCUICReflect.
From MetaRocq.PCUIC.Conversion Require Import PCUICOutwardTypeNormalization PCUICNormalForms PCUICProductLiftForms.

(** Positive checking for annotated function terms in the candidate order.
    Assignment compares two type codes after whole lifts to a common sort.
    This keeps product domains intact when a lift cannot distribute inward. *)
Module PropTypeFunctionCheck.
Module O := OutwardTypeNormalization.
Module F := PropTypeFunctions.

Section Check.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Local Definition sortedb Γ A s :=
  match O.normalize_sort_products Σ Γ A s with
  | Some _ => true
  | None => false
  end.

Local Lemma sortedb_sound Γ A s :
  sortedb Γ A s = true -> F.typing Σ Γ A (tSort s).
Proof.
  unfold sortedb. destruct (O.normalize_sort_products Σ Γ A s) eqn:found;
    try discriminate.
  intros _. exact (O.normalize_sort_products_typed Σ _ _ _ _ found).
Qed.

Definition assignable Γ (inferred expected : term) (source target : sort) :=
  if eqb inferred expected then true
  else
    let upper := Sort.sup source target in
    O.compare_sort_products_logical Σ Γ
      (tUp source upper inferred) (tUp target upper expected) upper.

(** A successful assignment gives either identical codes or a common
    lifted sort with both code typings and a conversion. The same witness
    transports typing and typed conversion. *)
Lemma assignable_view Γ inferred expected source target :
  assignable Γ inferred expected source target = true ->
  (inferred = expected) +
  (let upper := Sort.sup source target in
   F.typing Σ Γ inferred (tSort source) ×
   F.typing Σ Γ expected (tSort target) ×
   F.C.leq (leq_universe (global_ext_constraints Σ)) source upper ×
   F.C.leq (leq_universe (global_ext_constraints Σ)) target upper ×
   F.conversion Σ Γ (tUp source upper inferred) (tUp target upper expected) (tSort upper)).
Proof.
  unfold assignable. destruct (eqb inferred expected) eqn:same.
  - intros _. left. now apply eqb_eq in same.
  - intros accepted. right.
    unfold O.compare_sort_products_logical in accepted.
    set (upper := Sort.sup source target) in *.
    unfold O.normalize_sort_products, O.normalize_source in accepted.
    destruct (O.raw_form Σ (O.sort_leaf Σ) Γ (tUp source upper inferred) upper)
      as [first|] eqn:first_form; try discriminate.
    destruct (O.raw_form Σ (O.sort_leaf Σ) Γ (tUp target upper expected) upper)
      as [second|] eqn:second_form; try discriminate.
    assert (accepted' : O.compare_sort_products_logical Σ Γ
      (tUp source upper inferred) (tUp target upper expected) upper = true).
    { unfold O.compare_sort_products_logical, O.normalize_sort_products, O.normalize_source.
      now rewrite first_form, second_form. }
    apply O.compare_sort_products_logical_sound in accepted'.
    cbn [O.raw_form] in first_form, second_form.
    destruct (wf_sortb Σ upper && wf_sortb Σ upper && normal_sort_eqb Σ upper upper &&
      O.lift_allowed (global_ext_constraints Σ) source upper) eqn:left_check; try discriminate.
    destruct (wf_sortb Σ upper && wf_sortb Σ upper && normal_sort_eqb Σ upper upper &&
      O.lift_allowed (global_ext_constraints Σ) target upper) eqn:right_check; try discriminate.
    apply andb_true_iff in left_check as [_ left_bound].
    apply andb_true_iff in right_check as [_ right_bound].
    apply O.lift_allowed_spec in left_bound, right_bound.
    destruct (O.raw_form Σ (O.sort_leaf Σ) Γ inferred source) eqn:inferred_form; try discriminate.
    destruct (O.raw_form Σ (O.sort_leaf Σ) Γ expected target) eqn:expected_form; try discriminate.
    assert (inferred_sorted : F.typing Σ Γ inferred (tSort source)).
    { apply sortedb_sound. unfold sortedb, O.normalize_sort_products, O.normalize_source.
      now rewrite inferred_form. }
    assert (expected_sorted : F.typing Σ Γ expected (tSort target)).
    { apply sortedb_sound. unfold sortedb, O.normalize_sort_products, O.normalize_source.
      now rewrite expected_form. }
    exact (inferred_sorted, (expected_sorted, (left_bound, (right_bound, accepted')))).
Qed.

Lemma assignable_sound Γ value inferred expected source target :
  assignable Γ inferred expected source target = true ->
  F.typing Σ Γ value inferred -> F.typing Σ Γ value expected.
Proof.
  intros accepted typed.
  destruct (assignable_view _ _ _ _ _ accepted)
    as [-> | [inferred_sorted [expected_sorted [left_bound [right_bound converts]]]]].
  - exact typed.
  - set (upper := Sort.sup source target) in *.
    apply (F.ty_lower Σ Γ value expected target upper); [ | exact expected_sorted | exact right_bound].
    eapply F.ty_conversion.
    + exact (F.ty_raise Σ Γ value inferred source upper typed inferred_sorted left_bound).
    + exact (F.ty_up Σ Γ expected target upper expected_sorted right_bound).
    + exact converts.
Qed.

Lemma assignable_conversion_sound Γ value reduct inferred expected source target :
  assignable Γ inferred expected source target = true ->
  F.conversion Σ Γ value reduct inferred -> F.conversion Σ Γ value reduct expected.
Proof.
  intros accepted converts.
  destruct (assignable_view _ _ _ _ _ accepted)
    as [-> | [inferred_sorted [expected_sorted [left_bound [right_bound codes]]]]].
  - exact converts.
  - set (upper := Sort.sup source target) in *.
    apply (F.cv_lower Σ Γ value reduct expected target upper); [ | exact expected_sorted | exact right_bound].
    eapply F.cv_retype.
    + exact (F.cv_raise Σ Γ value reduct inferred source upper converts inferred_sorted left_bound).
    + exact (F.ty_up Σ Γ expected target upper expected_sorted right_bound).
    + exact codes.
Qed.

(** The second component records a sort to use in later assignment
    checks. Assignment verifies both type codes whenever it uses that sort. *)
Fixpoint infer_using
  (assign : context -> term -> term -> sort -> sort -> bool) Γ (value : term) : option (term * sort) :=
  match value with
  | tRel i =>
      match nth_error Γ i with
      | Some d => Some (lift0 (S i) d.(decl_type), d.(decl_sort))
      | None => None
      end
  | tSort s =>
      if wf_sortb Σ s then Some (tSort (Sort.super s), Sort.super (Sort.super s))
      else None
  | tProd na sa sb A B =>
      let Δ := Γ ,, vass na sa A in
      let root := Sort.sort_of_product sa sb in
      if wf_sortb Σ sa && wf_sortb Σ sb && wf_sortb Σ root &&
         eqb (relevance_of_sort sa) na.(binder_relevance) then
        match infer_using assign Γ A, infer_using assign Δ B with
        | Some (T, s), Some (U, r) =>
            if assign Γ T (tSort sa) s (Sort.super sa) &&
               assign Δ U (tSort sb) r (Sort.super sb)
            then Some (tSort root, Sort.super root)
            else None
        | _, _ => None
        end
      else None
  | tUp source target A =>
      if wf_sortb Σ target && O.lift_allowed (global_ext_constraints Σ) source target then
        match infer_using assign Γ A with
        | Some (T, s) =>
            if assign Γ T (tSort source) s (Sort.super source)
            then Some (tSort target, Sort.super target) else None
        | None => None
        end
      else None
  | tLambda na sa sb A B body =>
      let Δ := Γ ,, vass na sa A in
      if eqb (relevance_of_sort sa) na.(binder_relevance) &&
         sortedb Γ A sa && sortedb Δ B sb then
        match infer_using assign Δ body with
        | Some (T, s) =>
            if assign Δ T B s sb
            then Some (tProd na sa sb A B, Sort.sort_of_product sa sb)
            else None
        | None => None
        end
      else None
  | tLetIn na sb bound B body T =>
      let Δ := Γ ,, vdef na sb bound B in
      if eqb (relevance_of_sort sb) na.(binder_relevance) && sortedb Γ B sb then
        match infer_using assign Γ bound, infer_using assign Δ body with
        | Some (U, r), Some (V, s) =>
            if assign Γ U B r sb && assign Δ V T s s then Some (subst [bound] 0 T, s)
            else None
        | _, _ => None
        end
      else None
  | tApp na sa sb A B fn arg =>
      let Δ := Γ ,, vass na sa A in
      if eqb (relevance_of_sort sa) na.(binder_relevance) &&
         sortedb Γ A sa && sortedb Δ B sb then
        match infer_using assign Γ fn, infer_using assign Γ arg with
        | Some (T, s), Some (U, r) =>
            if assign Γ T (tProd na sa sb A B) s (Sort.sort_of_product sa sb) &&
               assign Γ U A r sa
            then Some (subst [arg] 0 B, sb)
            else None
        | _, _ => None
        end
      else None
  | _ => None
  end.

Lemma infer_using_sound assign
  (assign_sound : forall Γ value inferred expected source target,
    assign Γ inferred expected source target = true ->
    F.typing Σ Γ value inferred -> F.typing Σ Γ value expected)
  Γ value A s :
  infer_using assign Γ value = Some (A, s) -> F.typing Σ Γ value A.
Proof.
  induction value in Γ, A, s |- *; cbn [infer_using]; try discriminate.
  - destruct (nth_error Γ n) eqn:lookup; try discriminate.
    intros found. inversion found; subst. now apply F.ty_rel.
  - match goal with |- context [wf_sortb Σ ?r] => destruct (wf_sortb Σ r) end; try discriminate.
    intros found. inversion found; subst. apply F.ty_sort.
  - destruct (wf_sortb Σ s' &&
      O.lift_allowed (global_ext_constraints Σ) s0 s') eqn:allowed; try discriminate.
    destruct (infer_using assign Γ value) as [[T r]|] eqn:body; try discriminate.
    destruct (assign Γ T (tSort s0) r (Sort.super s0)) eqn:accepted; try discriminate.
    intros found. inversion found; subst.
    apply andb_true_iff in allowed as [_ bound].
    apply O.lift_allowed_spec in bound.
    apply F.ty_up; [ | exact bound ].
    exact (assign_sound _ _ _ _ _ _ accepted (IHvalue _ _ _ body)).
  - destruct (wf_sortb Σ sA && wf_sortb Σ sB &&
      wf_sortb Σ (Sort.sort_of_product sA sB) &&
      eqb (relevance_of_sort sA) na.(binder_relevance)); try discriminate.
    destruct (infer_using assign Γ value1) as [[T r]|] eqn:domain,
      (infer_using assign (Γ ,, vass na sA value1) value2) as [[U q]|] eqn:family;
      try discriminate.
    destruct (assign Γ T (tSort sA) r (Sort.super sA) &&
      assign (Γ ,, vass na sA value1) U (tSort sB) q (Sort.super sB))
      eqn:accepted; try discriminate.
    intros found. inversion found; subst.
    apply andb_true_iff in accepted as [domain_ok family_ok].
    apply F.ty_prod.
    + exact (assign_sound _ _ _ _ _ _ domain_ok (IHvalue1 _ _ _ domain)).
    + exact (assign_sound _ _ _ _ _ _ family_ok (IHvalue2 _ _ _ family)).
  - destruct (eqb (relevance_of_sort sA) na.(binder_relevance) && sortedb Γ value1 sA && sortedb (Γ ,, vass na sA value1) value2 sB)
      eqn:sorted; try discriminate.
    destruct (infer_using assign (Γ ,, vass na sA value1) value3) as [[T r]|] eqn:body; try discriminate.
    destruct (assign (Γ ,, vass na sA value1) T value2 r sB)
      eqn:accepted; try discriminate.
    intros found. inversion found; subst.
    apply andb_true_iff in sorted as [domain family].
    apply andb_true_iff in domain as [_ domain].
    apply F.ty_lambda; try now apply sortedb_sound.
    exact (assign_sound _ _ _ _ _ _ accepted (IHvalue3 _ _ _ body)).
  - destruct (eqb (relevance_of_sort sB) na.(binder_relevance) && sortedb Γ value2 sB)
      eqn:sorted; try discriminate.
    destruct (infer_using assign Γ value1) as [[U r]|] eqn:bound,
      (infer_using assign (Γ ,, vdef na sB value1 value2) value3) as [[V q]|] eqn:body;
      try discriminate.
    destruct (assign Γ U value2 r sB &&
      assign (Γ ,, vdef na sB value1 value2) V value4 q q) eqn:accepted;
      try discriminate.
    intros found. inversion found; subst.
    apply andb_true_iff in accepted as [bound_ok body_ok].
    apply F.ty_let.
    + exact (assign_sound _ _ _ _ _ _ bound_ok (IHvalue1 _ _ _ bound)).
    + exact (assign_sound _ _ _ _ _ _ body_ok (IHvalue3 _ _ _ body)).
  - destruct (eqb (relevance_of_sort sA) na.(binder_relevance) && sortedb Γ value1 sA && sortedb (Γ ,, vass na sA value1) value2 sB)
      eqn:sorted; try discriminate.
    destruct (infer_using assign Γ value3) as [[T r]|] eqn:fn,
             (infer_using assign Γ value4) as [[U q]|] eqn:arg; try discriminate.
    destruct (assign Γ T (tProd na sA sB value1 value2) r (Sort.sort_of_product sA sB) &&
      assign Γ U value1 q sA) eqn:accepted; try discriminate.
    intros found. inversion found; subst.
    apply andb_true_iff in sorted as [domain family].
    apply andb_true_iff in domain as [_ domain].
    apply andb_true_iff in accepted as [fn_ok arg_ok].
    apply F.ty_app; try now apply sortedb_sound.
    + exact (assign_sound _ _ _ _ _ _ fn_ok (IHvalue3 _ _ _ fn)).
    + exact (assign_sound _ _ _ _ _ _ arg_ok (IHvalue4 _ _ _ arg)).
Qed.

Definition infer := infer_using assignable.

Lemma infer_sound Γ value A s :
  infer Γ value = Some (A, s) -> F.typing Σ Γ value A.
Proof. apply infer_using_sound. exact assignable_sound. Qed.

Definition check Γ value expected target :=
  match infer Γ value with
  | Some (inferred, source) => assignable Γ inferred expected source target
  | None => false
  end.

Theorem check_sound Γ value expected target :
  check Γ value expected target = true -> F.typing Σ Γ value expected.
Proof.
  unfold check. destruct (infer Γ value) as [[inferred source]|] eqn:found;
    try discriminate.
  intros accepted.
  exact (assignable_sound _ _ _ _ _ _ accepted (infer_sound _ _ _ _ found)).
Qed.

(** A beta step checks the actual lambda against the application product.
    It also checks the body in the application's binder context, as
    required by the candidate beta rule for independently annotated nodes. *)
Local Definition beta_reduction Γ (value : term) : option (term * (term * sort)) :=
  match value with
  | tApp na sa sb A B (tLambda na' sa' sb' A' B' body as fn) arg =>
      let Δ := Γ ,, vass na sa A in
      if eqb (relevance_of_sort sa) na.(binder_relevance) &&
         sortedb Γ A sa && sortedb Δ B sb && check Δ body B sb &&
         check Γ arg A sa && check Γ fn (tProd na sa sb A B) (Sort.sort_of_product sa sb)
      then Some (subst [arg] 0 body, (subst [arg] 0 B, sb))
      else None
  | _ => None
  end.

Local Lemma beta_reduction_sound Γ value reduct T s :
  beta_reduction Γ value = Some (reduct, (T, s)) ->
  F.conversion Σ Γ value reduct T.
Proof.
  destruct value; try discriminate.
  match goal with
  | |- beta_reduction _ (tApp _ _ _ _ _ ?fn _) = _ -> _ => destruct fn
  end; cbn [beta_reduction]; try discriminate.
  match goal with
  | |- (if ?test then _ else _) = _ -> _ => destruct test eqn:checked
  end; try discriminate.
  intros found. inversion found; subst.
  rewrite !andb_true_iff in checked.
  destruct checked as [[[[[_ domain] family] body] argument] fn].
  apply F.cv_beta.
  - now apply sortedb_sound.
  - now apply sortedb_sound.
  - now apply check_sound in body.
  - now apply check_sound in argument.
  - now apply check_sound in fn.
Qed.

Local Definition zeta_reduction Γ (value : term) : option (term * (term * sort)) :=
  match value with
  | tLetIn _ _ bound _ body T =>
      match infer Γ value with
      | Some (assigned, s) =>
          if eqb assigned (subst [bound] 0 T)
          then Some (subst [bound] 0 body, (assigned, s)) else None
      | None => None
      end
  | _ => None
  end.

Local Lemma zeta_reduction_sound Γ value reduct T s :
  zeta_reduction Γ value = Some (reduct, (T, s)) ->
  F.conversion Σ Γ value reduct T.
Proof.
  destruct value; try discriminate.
  cbn [zeta_reduction].
  match goal with |- (match infer _ ?t with _ => _ end) = _ -> _ =>
    destruct (infer Γ t) as [[assigned sort]|] eqn:found
  end; try discriminate.
  match goal with |- (if ?test then _ else _) = _ -> _ =>
    destruct test eqn:same
  end; try discriminate.
  intros output. inversion output; subst.
  apply eqb_eq in same. subst T.
  apply F.cv_zeta. now eapply infer_sound.
Qed.

Definition beta_step Γ value := option_map fst (beta_reduction Γ value).
Definition zeta_step Γ value := option_map fst (zeta_reduction Γ value).

Lemma beta_step_sound Γ value reduct :
  beta_step Γ value = Some reduct -> ∑ T, F.conversion Σ Γ value reduct T.
Proof.
  unfold beta_step.
  destruct (beta_reduction Γ value) as [[body [T s]]|] eqn:step; try discriminate.
  intros found. inversion found; subst. exists T. now eapply beta_reduction_sound.
Qed.

Lemma zeta_step_sound Γ value reduct :
  zeta_step Γ value = Some reduct -> ∑ T, F.conversion Σ Γ value reduct T.
Proof.
  unfold zeta_step.
  destruct (zeta_reduction Γ value) as [[body [T s]]|] eqn:step; try discriminate.
  intros found. inversion found; subst. exists T. now eapply zeta_reduction_sound.
Qed.

Local Definition application_head_step Γ na sa sb A B fn fn' arg inferred source :=
  let assigned := subst [arg] 0 B in
  let before := tApp na sa sb A B fn arg in
  let after := tApp na sa sb A B fn' arg in
  if assignable Γ inferred (tProd na sa sb A B) source (Sort.sort_of_product sa sb) &&
     check Γ before assigned sb && check Γ after assigned sb && check Γ arg A sa
  then Some (after, (assigned, sb)) else None.

Local Lemma application_head_step_sound Γ na sa sb A B fn fn' arg inferred source reduct assigned target :
  F.conversion Σ Γ fn fn' inferred ->
  application_head_step Γ na sa sb A B fn fn' arg inferred source =
    Some (reduct, (assigned, target)) ->
  F.conversion Σ Γ (tApp na sa sb A B fn arg) reduct assigned.
Proof.
  intros conversion. unfold application_head_step. cbn zeta.
  match goal with |- (if ?checks then _ else _) = _ -> _ =>
    destruct checks eqn:checked
  end; try discriminate.
  intros found. inversion found; subst.
  rewrite !andb_true_iff in checked.
  destruct checked as [[[functions before] after] argument].
  apply F.cv_app.
  - now apply check_sound in before.
  - now apply check_sound in after.
  - now eapply assignable_conversion_sound.
  - apply F.cv_refl. now apply check_sound in argument.
Qed.

Local Definition local_reduction Γ index : option (term * (term * sort)) :=
  match nth_error Γ index with
  | Some decl =>
      match decl.(decl_body) with
      | Some body => Some (lift0 (S index) body,
          (lift0 (S index) decl.(decl_type), decl.(decl_sort)))
      | None => None
      end
  | None => None
  end.

Local Lemma local_reduction_sound Γ index reduct assigned source :
  local_reduction Γ index = Some (reduct, (assigned, source)) ->
  F.conversion Σ Γ (tRel index) reduct assigned.
Proof.
  unfold local_reduction.
  destruct (nth_error Γ index) as [decl|] eqn:lookup; try discriminate.
  destruct decl.(decl_body) as [body|] eqn:definition; try discriminate.
  intro found. inversion found; subst. now apply F.cv_local.
Qed.

Local Fixpoint head_reduction Γ value {struct value} :=
  match value with
  | tRel index => local_reduction Γ index
  | tApp na sa sb A B fn arg =>
      match beta_reduction Γ value with
      | Some step => Some step
      | None =>
          match head_reduction Γ fn with
          | Some (fn', (inferred, source)) =>
              application_head_step Γ na sa sb A B fn fn' arg inferred source
          | None => None
          end
      end
  | tLetIn _ _ _ _ _ _ => zeta_reduction Γ value
  | _ => None
  end.

Local Lemma head_reduction_sound Γ value reduct assigned source :
  head_reduction Γ value = Some (reduct, (assigned, source)) ->
  F.conversion Σ Γ value reduct assigned.
Proof.
  induction value in Γ, reduct, assigned, source |- *; cbn [head_reduction]; try discriminate.
  - apply local_reduction_sound.
  - apply zeta_reduction_sound.
  - match goal with |- (match beta_reduction Γ ?app with _ => _ end) = _ -> _ =>
      destruct (beta_reduction Γ app) as [step|] eqn:beta
    end.
    + intros found. injection found as same. rewrite same in beta. now eapply beta_reduction_sound.
    + match goal with |- (match head_reduction Γ ?fn with _ => _ end) = _ -> _ =>
        destruct (head_reduction Γ fn) as [[body [inferred sort]]|] eqn:step
      end; try discriminate.
      intro found. eapply application_head_step_sound; [ | exact found].
      eauto.
Qed.

(** Each step keeps the comparison at the requested sort, even when
    the reduct's type was computed using different node annotations. *)
Local Definition root_type_step Γ value target : option term :=
  match head_reduction Γ value with
  | Some (reduct, (assigned, source)) =>
      if assignable Γ assigned (tSort target) source (Sort.super target)
      then Some reduct else None
  | None => None
  end.

Local Lemma root_type_step_sound Γ value target reduct :
  root_type_step Γ value target = Some reduct ->
  F.conversion Σ Γ value reduct (tSort target).
Proof.
  unfold root_type_step.
  destruct (head_reduction Γ value) as [[next [assigned source]]|] eqn:step;
    try discriminate.
  destruct (assignable Γ assigned (tSort target) source (Sort.super target))
    eqn:accepted; try discriminate.
  intros found. inversion found; subst.
  eapply assignable_conversion_sound; [exact accepted | ].
  now eapply head_reduction_sound.
Qed.

Local Definition product_domain_step Γ na sa sb A B A' : option term :=
  if eqb (relevance_of_sort sa) na.(binder_relevance) &&
     check Γ A (tSort sa) (Sort.super sa) &&
     check Γ A' (tSort sa) (Sort.super sa) &&
     check (Γ ,, vass na sa A) B (tSort sb) (Sort.super sb)
  then Some (tProd na sa sb A' B) else None.

Local Lemma product_domain_step_sound Γ na sa sb A B A' result :
  F.conversion Σ Γ A A' (tSort sa) ->
  product_domain_step Γ na sa sb A B A' = Some result ->
  F.conversion Σ Γ (tProd na sa sb A B) result
    (tSort (Sort.sort_of_product sa sb)).
Proof.
  intros converts. unfold product_domain_step.
  destruct (eqb (relevance_of_sort sa) na.(binder_relevance) &&
     check Γ A (tSort sa) (Sort.super sa) &&
     check Γ A' (tSort sa) (Sort.super sa) &&
     check (Γ ,, vass na sa A) B (tSort sb) (Sort.super sb)) eqn:checked;
     try discriminate.
  intro found. injection found as <-.
  rewrite !andb_true_iff in checked.
  destruct checked as [[[_ domain] replacement] body].
  apply check_sound in domain, replacement, body.
  assert (reflexive_bound : F.C.leq (leq_universe (global_ext_constraints Σ)) sa sa).
  { apply ProductLiftForms.below_refl. }
  apply F.cv_prod.
  - now apply F.ty_prod.
  - apply F.ty_prod; [exact replacement | ].
    eapply F.ty_change_domain with (upper := sa).
    + exact replacement.
    + exact reflexive_bound.
    + exact reflexive_bound.
    + now apply F.cv_up_congr.
    + exact body.
  - exact converts.
  - now apply F.cv_refl.
Qed.

Fixpoint type_step Γ value target : option term :=
  match value with
  | tUp source upper body =>
      if normal_sort_eqb Σ upper target &&
         O.lift_allowed (global_ext_constraints Σ) source upper
      then option_map (tUp source upper) (type_step Γ body source)
      else None
  | tProd na sa sb A B =>
      let root := Sort.sort_of_product sa sb in
      if normal_sort_eqb Σ root target then
        let domain_step :=
          match type_step Γ A sa with
          | Some A' => product_domain_step Γ na sa sb A B A'
          | None => None
          end in
        match domain_step with
        | Some product => Some product
        | None =>
          if check Γ A (tSort sa) (Sort.super sa) then
            match type_step (Γ ,, vass na sa A) B sb with
            | Some B' =>
                let result := tProd na sa sb A B' in
                if check Γ value (tSort root) (Sort.super root) &&
                   check Γ result (tSort root) (Sort.super root)
                then Some result else None
            | None => None
            end
          else None
        end
      else None
  | _ => root_type_step Γ value target
  end.

Lemma type_step_sound Γ value target reduct :
  type_step Γ value target = Some reduct ->
  F.conversion Σ Γ value reduct (tSort target).
Proof.
  induction value in Γ, target, reduct |- *; cbn [type_step];
    try solve [apply root_type_step_sound].
  - match goal with
    | |- (if ?test then _ else _) = _ -> _ => destruct test eqn:allowed
    end; try discriminate.
    match goal with
    | |- option_map _ (type_step Γ value ?source) = _ -> _ =>
        destruct (type_step Γ value source) as [body|] eqn:step
    end; try discriminate.
    intros found. inversion found; subst.
    apply andb_true_iff in allowed as [sorts bound].
    apply normal_sort_eqb_spec in sorts.
    apply O.lift_allowed_spec in bound.
    eapply F.cv_retype.
    + apply F.cv_up_congr; [exact (IHvalue _ _ _ step) | exact bound].
    + apply F.ty_sort.
    + now apply F.cv_sort.
  - set (root := Sort.sort_of_product sA sB).
    destruct (normal_sort_eqb Σ root target) eqn:sorts; try discriminate.
    apply normal_sort_eqb_spec in sorts.
    set (next_domain := match type_step Γ value1 sA with
      | Some domain' => product_domain_step Γ na sA sB value1 value2 domain'
      | None => None
      end).
    destruct next_domain as [product|] eqn:domain_answer.
    { intro found. injection found as <-.
      unfold next_domain in domain_answer.
      destruct (type_step Γ value1 sA) as [domain'|] eqn:domain_step;
        try discriminate.
      eapply F.cv_retype.
      - eapply product_domain_step_sound; [now eapply IHvalue1 | exact domain_answer].
      - apply F.ty_sort.
      - now apply F.cv_sort. }
    destruct (check Γ value1 (tSort sA) (Sort.super sA)) eqn:domain; try discriminate.
    destruct (type_step (Γ ,, vass na sA value1) value2 sB) as [body|] eqn:step;
      try discriminate.
    destruct (check Γ (tProd na sA sB value1 value2) (tSort root) (Sort.super root) &&
      check Γ (tProd na sA sB value1 body) (tSort root) (Sort.super root))
      eqn:typed; try discriminate.
    intros found. inversion found; subst.
    apply andb_true_iff in typed as [before after].
    eapply F.cv_retype.
    + apply F.cv_prod.
      * now apply check_sound in before.
      * now apply check_sound in after.
      * apply F.cv_refl. now apply check_sound in domain.
      * exact (IHvalue2 _ _ _ step).
    + apply F.ty_sort.
    + now apply F.cv_sort.
Qed.

(** The budget controls how many head steps to try. Every returned code
    is convertible to the input, including when the budget runs out. *)
Fixpoint reduce_type steps Γ value target :=
  match steps with
  | O => value
  | S steps =>
      match type_step Γ value target with
      | None => value
      | Some next => reduce_type steps Γ next target
      end
  end.

Lemma reduce_type_sound steps Γ value target :
  F.typing Σ Γ (reduce_type steps Γ value target) (tSort target) ->
  F.conversion Σ Γ value (reduce_type steps Γ value target) (tSort target).
Proof.
  induction steps in value |- *; cbn [reduce_type]; intros typed.
  - now apply F.cv_refl.
  - destruct (type_step Γ value target) as [next|] eqn:step.
    + eapply F.cv_trans.
      * now eapply type_step_sound.
      * now apply IHsteps.
    + now apply F.cv_refl.
Qed.

(** A checked structural parse contains neither a beta/zeta redex
    nor a reference to a local definition at any structural leaf. *)
Lemma structural_type_stops Γ A target n :
  O.raw_form Σ (O.sort_leaf Σ) Γ A target = Some n ->
  forall requested, type_step Γ A requested = None.
Proof.
  apply (O.raw_form_induction Σ (O.sort_leaf Σ)
    (fun Γ A _ _ => forall requested, type_step Γ A requested = None)).
  - intros Δ A0 form s parsed requested.
    destruct A0; cbn [O.sort_leaf] in parsed; try discriminate; [ | reflexivity].
    match type of parsed with
    | context [nth_error Δ ?index] =>
      destruct (nth_error Δ index) as [[name [body|] code stored]|] eqn:lookup
    end; try discriminate.
    unfold type_step, root_type_step, head_reduction, local_reduction.
    now rewrite lookup.
  - intros Δ na sa sb A0 B nA nB wf relevance left right requested.
    cbn [type_step].
    destruct (normal_sort_eqb Σ (Sort.sort_of_product sa sb) requested); [ | reflexivity].
    rewrite left.
    destruct (check Δ A0 (tSort sa) (Sort.super sa)); [now rewrite right | reflexivity].
  - intros Δ s t A0 form wf bound body requested. cbn [type_step].
    destruct (_ && _); [now rewrite body | reflexivity].
  - intros Δ A0 form s t wf same stopped. exact stopped.
Qed.

(** A finite computation witness determines how much fuel is sufficient.
    Once the result parses structurally, larger budgets leave it fixed. *)
Inductive type_reduction Γ target : term -> term -> Type :=
| type_reduction_refl A : type_reduction Γ target A A
| type_reduction_step A next normal :
    type_step Γ A target = Some next ->
    type_reduction Γ target next normal ->
    type_reduction Γ target A normal.

Lemma reduce_type_after_trace Γ target A final :
  type_reduction Γ target A final ->
  type_step Γ final target = None ->
  ∑ fuel, forall extra, reduce_type (fuel + extra) Γ A target = final.
Proof.
  intro trace.
  induction trace as [A | A next normal step trace IH]; intro stopped.
  - exists 0. intros [|extra]; cbn [Nat.add reduce_type]; [reflexivity | now rewrite stopped].
  - destruct (IH stopped) as [fuel computes].
    exists (S fuel). intro extra. cbn [Nat.add reduce_type].
    now rewrite step, computes.
Qed.

(** When a code is outside the structural grammar, reflexivity still
    applies if the checker can verify that code at the requested sort. *)
Local Definition compare_reducts Γ A B target :=
  match O.raw_form Σ (O.sort_leaf Σ) Γ A target,
        O.raw_form Σ (O.sort_leaf Σ) Γ B target with
  | Some first, Some second => O.Equations.compare_outward Σ target first second
  | _, _ => eqb A B && check Γ A (tSort target) (Sort.super target)
  end.

Local Lemma compare_reducts_sound Γ A B target :
  compare_reducts Γ A B target = true ->
  F.typing Σ Γ A (tSort target) × F.typing Σ Γ B (tSort target) ×
  F.conversion Σ Γ A B (tSort target).
Proof.
  unfold compare_reducts.
  destruct (O.raw_form Σ (O.sort_leaf Σ) Γ A target) as [n|] eqn:first,
    (O.raw_form Σ (O.sort_leaf Σ) Γ B target) as [m|] eqn:second.
  all: try solve [
    intros accepted; apply andb_true_iff in accepted as [same checked];
    apply eqb_eq in same; subst B;
    apply check_sound in checked;
    exact (checked, (checked, F.cv_refl Σ Γ A (tSort target) checked))].
  intros accepted.
  assert (same : O.compare_sort_products_logical Σ Γ A B target = true).
  { unfold O.compare_sort_products_logical. now rewrite first, second. }
  exact (fst (O.sort_products_canonical_certificate Σ Γ A target n first),
    (fst (O.sort_products_canonical_certificate Σ Γ B target m second),
     O.compare_sort_products_logical_sound Σ Γ A B target same)).
Qed.

Definition compare_type_codes steps Γ A B target :=
  compare_reducts Γ (reduce_type steps Γ A target)
    (reduce_type steps Γ B target) target.

Theorem compare_type_codes_sound steps Γ A B target :
  compare_type_codes steps Γ A B target = true ->
  F.conversion Σ Γ A B (tSort target).
Proof.
  unfold compare_type_codes. intro accepted.
  destruct (compare_reducts_sound _ _ _ _ accepted) as [left [right middle]].
  eapply F.cv_trans; [exact (reduce_type_sound _ _ _ _ left) | ].
  eapply F.cv_trans; [exact middle | ].
  apply F.cv_sym. exact (reduce_type_sound _ _ _ _ right).
Qed.

(** Once reduction exposes two checked structural forms, comparison
    decides the outward equation on those forms. This criterion concerns
    the selected reducts and their product/lift equations. *)
Theorem compare_type_codes_outward_complete steps Γ A B target a b :
  O.raw_form Σ (O.sort_leaf Σ) Γ (reduce_type steps Γ A target) target = Some a ->
  O.raw_form Σ (O.sort_leaf Σ) Γ (reduce_type steps Γ B target) target = Some b ->
  (compare_type_codes steps Γ A B target = true <->
    O.Equations.outward_equation Σ target a b) /\
  (compare_type_codes steps Γ A B target = false <->
    ~ O.Equations.outward_equation Σ target a b).
Proof.
  intros left right.
  pose proof (O.compare_product_equations_complete Σ _ _ _ _ _ _ left right)
    as [positive negative].
  unfold O.compare_product_equations in positive, negative.
  unfold compare_type_codes, compare_reducts.
  rewrite left, right in *.
  split.
  - split; [intro verdict; apply positive; now rewrite verdict | ].
    intro related. apply positive in related. now injection related.
  - split; [intro verdict; apply negative; now rewrite verdict | ].
    intro unrelated. apply negative in unrelated. now injection unrelated.
Qed.

Theorem compare_type_codes_after_traces Γ A B target final_a final_b a b :
  type_reduction Γ target A final_a ->
  type_reduction Γ target B final_b ->
  O.raw_form Σ (O.sort_leaf Σ) Γ final_a target = Some a ->
  O.raw_form Σ (O.sort_leaf Σ) Γ final_b target = Some b ->
  ∑ fuel, forall extra,
    (compare_type_codes (fuel + extra) Γ A B target = true <->
      O.Equations.outward_equation Σ target a b) /\
    (compare_type_codes (fuel + extra) Γ A B target = false <->
      ~ O.Equations.outward_equation Σ target a b).
Proof.
  intros left right parse_a parse_b.
  destruct (reduce_type_after_trace _ _ _ _ left
    (structural_type_stops _ _ _ _ parse_a target)) as [fuel_a compute_a].
  destruct (reduce_type_after_trace _ _ _ _ right
    (structural_type_stops _ _ _ _ parse_b target)) as [fuel_b compute_b].
  exists (fuel_a + fuel_b). intro extra.
  apply compare_type_codes_outward_complete.
  - rewrite <- PeanoNat.Nat.add_assoc. now rewrite compute_a.
  - rewrite (PeanoNat.Nat.add_comm fuel_a fuel_b), <- PeanoNat.Nat.add_assoc.
    now rewrite compute_b.
Qed.

(** The base checker validates the original code typings. The fallback
    may then compare their whole lifts using checked head steps. *)
Definition assignable_reduced steps Γ A B source target :=
  assignable Γ A B source target ||
  (let upper := Sort.sup source target in
   check Γ A (tSort source) (Sort.super source) &&
   check Γ B (tSort target) (Sort.super target) &&
   O.lift_allowed (global_ext_constraints Σ) source upper &&
   O.lift_allowed (global_ext_constraints Σ) target upper &&
   compare_type_codes steps Γ (tUp source upper A) (tUp target upper B) upper).

Lemma assignable_reduced_sound steps Γ value A B source target :
  assignable_reduced steps Γ A B source target = true ->
  F.typing Σ Γ value A -> F.typing Σ Γ value B.
Proof.
  unfold assignable_reduced. cbn zeta.
  destruct (assignable Γ A B source target) eqn:ordinary.
  - intros _ typed. exact (assignable_sound _ _ _ _ _ _ ordinary typed).
  - cbn [orb]. intros reduced typed.
    set (upper := Sort.sup source target) in reduced.
    rewrite !andb_true_iff in reduced.
    destruct reduced as [[[[left_sorted right_sorted] left_bound] right_bound] codes].
    apply check_sound in left_sorted, right_sorted.
    apply O.lift_allowed_spec in left_bound, right_bound.
    apply compare_type_codes_sound in codes.
    apply (F.ty_lower Σ Γ value B target upper);
      [ | exact right_sorted | exact right_bound].
    eapply F.ty_conversion.
    + exact (F.ty_raise Σ Γ value A source upper typed left_sorted left_bound).
    + exact (F.ty_up Σ Γ B target upper right_sorted right_bound).
    + exact codes.
Qed.

Definition infer_with_reduction steps := infer_using (assignable_reduced steps).

Lemma infer_with_reduction_sound steps Γ value A s :
  infer_with_reduction steps Γ value = Some (A, s) -> F.typing Σ Γ value A.
Proof. apply infer_using_sound. exact (assignable_reduced_sound steps). Qed.

Definition check_with_reduction steps Γ value expected target :=
  match infer_with_reduction steps Γ value with
  | Some (inferred, source) => assignable_reduced steps Γ inferred expected source target
  | None => false
  end.

Theorem check_with_reduction_sound steps Γ value expected target :
  check_with_reduction steps Γ value expected target = true ->
  F.typing Σ Γ value expected.
Proof.
  unfold check_with_reduction.
  destruct (infer_with_reduction steps Γ value) as [[inferred source]|] eqn:found;
    try discriminate.
  intros accepted.
  exact (assignable_reduced_sound _ _ _ _ _ _ _ accepted
    (infer_with_reduction_sound _ _ _ _ _ found)).
Qed.

End Check.
End PropTypeFunctionCheck.
