(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes.
From MetaRocq.PCUIC Require PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PElim Require Import PElimAst PElimInduction.
From MetaRocq.PElim.Syntax Require Import PElimLiftSubst PElimTelescopeSubstitution PElimClosed.
Import PElimEnvironment.

Local Lemma all_map_compose {A} (f g h : A -> A) xs :
  All (fun x => f (g x) = h x) xs -> map f (map g xs) = map h xs.
Proof. induction 1; cbn; congruence. Qed.

Local Lemma all_map_commute {A} (f g f' g' : A -> A) xs :
  All (fun x => f (g x) = f' (g' x)) xs ->
  map f (map g xs) = map f' (map g' xs).
Proof. induction 1; cbn; congruence. Qed.

Local Ltac instance_subterm_lists :=
  eapply all_map_commute; eapply All_impl; [eassumption|];
  intros value ih; apply ih.

Lemma subst_instance_lift v t n k :
  subst_instance v (lift n k t) = lift n k (subst_instance v t).
Proof.
  induction t in k |- * using term_nested_ind; cbn; try reflexivity;
    try solve [f_equal; eauto; instance_subterm_lists].
  destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [hty [hdefault hvalues]]. rw hty hdefault.
    f_equal. f_equal. f_equal. f_equal. instance_subterm_lists.
Qed.

Lemma subst_instance_subst v σ k t :
  subst_instance v (subst σ k t) = subst (map (subst_instance v) σ) k (subst_instance v t).
Proof.
  induction t in k |- * using term_nested_ind; cbn; try reflexivity;
    try solve [f_equal; eauto; instance_subterm_lists].
  - destruct (k <=? n); [|reflexivity]. rw nth_error_map.
    destruct nth_error; cbn; [apply subst_instance_lift|now rw length_map].
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [hty [hdefault hvalues]]. rw hty hdefault.
    f_equal. f_equal. f_equal. f_equal. instance_subterm_lists.
Qed.

Lemma subst_instance_compose v u (t : term) :
  subst_instance v (subst_instance u t) = subst_instance (subst_instance v u) t.
Proof.
  induction t using term_nested_ind; cbn; try reflexivity; try solve [
    f_equal; eauto using PCUICUnivSubstitutionConv.subst_instance_univ_two,
      PCUICUnivSubstitutionConv.subst_instance_two_instance, all_map_compose].
  destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
  destruct a. cbn in *. unfold mapu_array_model. cbn.
  destruct X as [hty [hdefault hvalues]]. rw hty hdefault (all_map_compose _ _ _ _ hvalues).
  f_equal. f_equal. f_equal. f_equal. apply PCUICUnivSubstitutionConv.subst_instance_univ0_two.
Qed.

Lemma subst_instance_context_compose v u (Γ : context) :
  subst_instance v (subst_instance u Γ) = subst_instance (subst_instance v u) Γ.
Proof.
  induction Γ as [|[na [b|] A s] Γ ih]; [reflexivity|..];
    rw !subst_instance_context_cons ih;
    unfold subst_instance, subst_instance_decl, map_decl_su; cbn [decl_name decl_body decl_type decl_sort option_map];
    f_equal; f_equal; eauto using subst_instance_compose, PCUICUnivSubstitutionConv.subst_instance_univ_two.
  f_equal. apply subst_instance_compose.
Qed.

Lemma subst_instance_context_lift v n k (Γ : context) :
  subst_instance v (lift_context n k Γ) = lift_context n k (subst_instance v Γ).
Proof.
  induction Γ as [|[na [b|] A s] Γ ih]; [reflexivity|..];
    rw !lift_context_cons !subst_instance_context_cons ih;
    rw (subst_instance_length v Γ);
    unfold lift_decl, map_decl, subst_instance, subst_instance_decl, map_decl_su;
    cbn [decl_name decl_body decl_type decl_sort option_map];
    f_equal; f_equal; try apply subst_instance_lift.
  f_equal. apply subst_instance_lift.
Qed.

Lemma subst_instance_context_subst v σ k (Γ : context) :
  subst_instance v (subst_context σ k Γ) =
  subst_context (map (subst_instance v) σ) k (subst_instance v Γ).
Proof.
  induction Γ as [|[na [b|] A s] Γ ih]; [reflexivity|..];
    rw subst_context_snoc /snoc !subst_instance_context_cons ih
      subst_context_snoc /snoc subst_instance_length;
    unfold subst_decl, map_decl, subst_instance, subst_instance_decl, map_decl_su;
    cbn [decl_name decl_body decl_type decl_sort option_map];
    f_equal; f_equal; try apply subst_instance_subst.
  f_equal. apply subst_instance_subst.
Qed.

Lemma subst_instance_extended_subst v Γ n :
  map (subst_instance v) (extended_subst Γ n) = extended_subst (subst_instance v Γ) n.
Proof.
  induction Γ as [|[na [b|] A s] Γ ih] in n |- *; [reflexivity|..];
    rw subst_instance_context_cons; cbn [extended_subst decl_body map];
    rw ?ih; try reflexivity.
  now rw subst_instance_subst ih subst_instance_lift
    context_assumptions_subst_instance -ih length_map.
Qed.

Lemma subst_instance_expand_lets_ctx v Γ Δ :
  subst_instance v (expand_lets_ctx Γ Δ) = expand_lets_ctx (subst_instance v Γ) (subst_instance v Δ).
Proof.
  unfold expand_lets_ctx, expand_lets_k_ctx.
  now rw subst_instance_context_subst subst_instance_extended_subst subst_instance_context_lift
    context_assumptions_subst_instance subst_instance_length.
Qed.

Lemma subst_instance_it_sort_of_prod v Γ s :
  subst_instance_sort v (it_sort_of_prod Γ s) = it_sort_of_prod (subst_instance v Γ) (subst_instance_sort v s).
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih] in s |- *; [reflexivity|..];
    rw subst_instance_context_cons; cbn [it_sort_of_prod fold_left]; rw ih.
  - reflexivity.
  - change (it_sort_of_prod (subst_instance v Γ)
      (subst_instance_sort v (Sort.sort_of_product sd s)) =
      it_sort_of_prod (subst_instance v Γ)
        (Sort.sort_of_product (subst_instance_sort v sd) (subst_instance_sort v s))).
    now rw PCUICUnivSubst.product_subst_instance.
Qed.

Lemma subst_instance_it_mkProd_or_LetIn v Γ s t :
  subst_instance v (it_mkProd_or_LetIn Γ s t) =
  it_mkProd_or_LetIn (subst_instance v Γ) (subst_instance_sort v s) (subst_instance v t).
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih] in s, t |- *; [reflexivity|..];
    rw it_mkProd_or_LetIn_cons subst_instance_context_cons it_mkProd_or_LetIn_cons ih;
    f_equal.
  apply PCUICUnivSubst.product_subst_instance.
Qed.

Lemma subst_instance_it_mkLambda_or_LetIn v Γ T s t :
  subst_instance v (it_mkLambda_or_LetIn Γ T s t) =
  it_mkLambda_or_LetIn (subst_instance v Γ) (subst_instance v T) (subst_instance_sort v s)
    (subst_instance v t).
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih] in T, s, t |- *; [reflexivity|..];
    rw it_mkLambda_or_LetIn_cons subst_instance_context_cons it_mkLambda_or_LetIn_cons ih;
    f_equal.
  - cbn [type_of_lambda_or_LetIn]. now rw subst_instance_subst.
  - apply PCUICUnivSubst.product_subst_instance.
Qed.

Lemma subst_instance_mkApps v f args :
  subst_instance v (mkApps f args) = mkApps (subst_instance v f) (map (subst_instance v) args).
Proof. induction args in f |- *; [reflexivity|]. cbn. now rw IHargs. Qed.

Lemma subst_instance_rev_context v Γ :
  subst_instance v (List.rev Γ : context) = List.rev (subst_instance v Γ).
Proof. unfold subst_instance, subst_instance_context, map_context_su. apply map_rev. Qed.

Lemma subst_instance_app_spine_tel v tel s T σ args :
  map (subst_instance v) (app_spine_tel tel s T σ args) =
  app_spine_tel (subst_instance v tel) (subst_instance_sort v s) (subst_instance v T)
    (map (subst_instance v) σ) (map (subst_instance v) args).
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in σ, args |- *; [reflexivity|..];
    rw subst_instance_context_cons.
  - change (map (subst_instance v) (app_spine_tel tel s T (subst0 σ b :: σ) args) =
      app_spine_tel (subst_instance v tel) (subst_instance_sort v s) (subst_instance v T)
        (subst0 (map (subst_instance v) σ) (subst_instance v b) :: map (subst_instance v) σ)
        (map (subst_instance v) args)).
    rw ih. cbn [map]. now rw subst_instance_subst.
  - destruct args as [|a args]; [reflexivity|].
    cbn [app_spine_tel decl_body map]. rw ih.
    match goal with |- _ = ?rhs => let rhs' := eval hnf in rhs in change rhs with rhs' end.
    f_equal.
    change (mk_app_annot na (subst_instance_sort v sd)
      (subst_instance_sort v (it_sort_of_prod (List.rev tel) s))
      (subst_instance v (subst0 σ A))
      (subst_instance v (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)))
      (subst_instance v a) =
      mk_app_annot na (subst_instance_sort v sd)
        (it_sort_of_prod (List.rev (subst_instance v tel)) (subst_instance_sort v s))
        (subst0 (map (subst_instance v) σ) (subst_instance v A))
        (subst (map (subst_instance v) σ) 1
          (it_mkProd_or_LetIn (List.rev (subst_instance v tel))
            (subst_instance_sort v s) (subst_instance v T)))
        (subst_instance v a)).
    now rw !subst_instance_subst subst_instance_it_mkProd_or_LetIn
      subst_instance_it_sort_of_prod subst_instance_rev_context.
Qed.

Lemma subst_instance_app_spine v Δ s T args :
  map (subst_instance v) (app_spine Δ s T args) =
  app_spine (subst_instance v Δ) (subst_instance_sort v s) (subst_instance v T)
    (map (subst_instance v) args).
Proof. unfold app_spine. now rw subst_instance_app_spine_tel subst_instance_rev_context. Qed.

Lemma subst_instance_to_extended_list_k v Γ k :
  map (subst_instance v) (to_extended_list_k Γ k) =
  to_extended_list_k (subst_instance v Γ) k.
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih] in k |- *; [reflexivity|..];
    rw to_extended_list_k_cons subst_instance_context_cons to_extended_list_k_cons;
    cbn [decl_body]; try now apply ih.
  rw map_app ih. reflexivity.
Qed.

Lemma subst_instance_to_extended_list v Γ :
  map (subst_instance v) (to_extended_list Γ) = to_extended_list (subst_instance v Γ).
Proof. apply subst_instance_to_extended_list_k. Qed.

Lemma subst_instance_set_names v names Γ :
  subst_instance v (map2 set_binder_name names Γ) =
  map2 set_binder_name names (subst_instance v Γ).
Proof.
  induction Γ as [|[na b A sd] Γ ih] in names |- *;
    destruct names as [|name names]; try reflexivity.
  cbn [map2]. rw !subst_instance_context_cons. cbn [map2]. now rw ih.
Qed.

Lemma subst_instance_arity_concl u T s :
  arity_concl T = Some s -> arity_concl T@[u] = Some (subst_instance_sort u s).
Proof. induction T; cbn; try congruence. eauto. Qed.

Lemma subst_instance_arity_up_sort u B s' :
  subst_instance_sort u (arity_up_sort B s') = arity_up_sort B@[u] (subst_instance_sort u s').
Proof.
  induction B; cbn; try apply PCUICUnivSubstitutionConv.subst_instance_univ_super.
  now rw PCUICUnivSubst.product_subst_instance IHB2.
Qed.

Lemma subst_instance_arity_up u T s' :
  (arity_up T s')@[u] = arity_up T@[u] (subst_instance_sort u s').
Proof.
  induction T; cbn; auto.
  now rw -IHT2 subst_instance_arity_up_sort.
Qed.

Lemma subst_instance_arity_relevant u T :
  arity_relevant T@[u] = arity_relevant T.
Proof.
  induction T; cbn; auto.
  rw IHT2. f_equal. f_equal.
  match goal with |- Sort.is_propositional (subst_instance_sort u ?k) = _ => now destruct k end.
Qed.

Lemma subst_instance_up_at u T s' g :
  (up_at T s' g)@[u] = up_at T@[u] (subst_instance_sort u s') g@[u].
Proof. destruct T; reflexivity. Qed.
