(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PElim Require Import PElimAst.
From MetaRocq.PElim.Syntax Require Import PElimLiftSubst.
Import PElimEnvironment.

Lemma it_mkProd_or_LetIn_cons d Γ s t :
  it_mkProd_or_LetIn (d :: Γ) s t =
  it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s t).
Proof. reflexivity. Qed.

Lemma it_mkLambda_or_LetIn_cons d Γ T s t :
  it_mkLambda_or_LetIn (d :: Γ) T s t =
  it_mkLambda_or_LetIn Γ (type_of_lambda_or_LetIn d (T, s)).1
    (type_of_lambda_or_LetIn d (T, s)).2 (mkLambda_or_LetIn d T s t).
Proof.
  unfold it_mkLambda_or_LetIn. cbn.
  now destruct (type_of_lambda_or_LetIn d (T, s)).
Qed.

Lemma lift_it_sort_of_prod n k Δ s :
  it_sort_of_prod (lift_context n k Δ) s = it_sort_of_prod Δ s.
Proof. induction Δ as [|[na [b|] A sd] Δ ih] in s |- *; [reflexivity|..];
  rw lift_context_cons; cbn; apply ih. Qed.

Lemma subst_it_sort_of_prod σ k Δ s :
  it_sort_of_prod (subst_context σ k Δ) s = it_sort_of_prod Δ s.
Proof. induction Δ as [|[na [b|] A sd] Δ ih] in s |- *; [reflexivity|..];
  rw subst_context_snoc /snoc; cbn; apply ih. Qed.

Lemma lift_it_mkProd_or_LetIn n k Δ s t :
  lift n k (it_mkProd_or_LetIn Δ s t) =
  it_mkProd_or_LetIn (lift_context n k Δ) s (lift n (#|Δ| + k) t).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in s, t |- *; [reflexivity|..];
    rw lift_context_cons !it_mkProd_or_LetIn_cons ih; reflexivity.
Qed.

Lemma subst_it_mkProd_or_LetIn σ k Δ s t :
  subst σ k (it_mkProd_or_LetIn Δ s t) =
  it_mkProd_or_LetIn (subst_context σ k Δ) s (subst σ (#|Δ| + k) t).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in s, t |- *; [reflexivity|..];
    rw subst_context_snoc /snoc !it_mkProd_or_LetIn_cons ih; reflexivity.
Qed.

Lemma lift_it_mkLambda_or_LetIn n k Δ T s t :
  lift n k (it_mkLambda_or_LetIn Δ T s t) =
  it_mkLambda_or_LetIn (lift_context n k Δ) (lift n (#|Δ| + k) T) s
    (lift n (#|Δ| + k) t).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in T, s, t |- *; [reflexivity|..];
    rw lift_context_cons !it_mkLambda_or_LetIn_cons ih;
    cbn; try reflexivity.
  now rw distr_lift_subst /=.
Qed.

Lemma subst_it_mkLambda_or_LetIn σ k Δ T s t :
  subst σ k (it_mkLambda_or_LetIn Δ T s t) =
  it_mkLambda_or_LetIn (subst_context σ k Δ) (subst σ (#|Δ| + k) T) s
    (subst σ (#|Δ| + k) t).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in T, s, t |- *; [reflexivity|..];
    rw subst_context_snoc /snoc !it_mkLambda_or_LetIn_cons ih;
    cbn; try reflexivity.
  now rw distr_subst /=.
Qed.

Definition lift_telescope n k (tel : context) :=
  mapi (fun i d => lift_decl n (i + k) d) tel.

Lemma lift_telescope_cons n k d tel :
  lift_telescope n k (d :: tel) = lift_decl n k d :: lift_telescope n (S k) tel.
Proof.
  unfold lift_telescope, mapi. cbn. f_equal.
  rw mapi_rec_Sk. apply mapi_rec_ext. intros. now rw Nat.add_succ_r.
Qed.

Lemma lift_subst_telescope n k values tel :
  lift_telescope n k (subst_telescope values 0 tel) =
  subst_telescope (map (lift n k) values) 0 (lift_telescope n (#|values| + k) tel).
Proof.
  unfold lift_telescope, subst_telescope, mapi.
  rw !mapi_rec_compose.
  apply mapi_rec_ext. intros depth [na [value|] A sd] _; unfold lift_decl, map_decl; cbn.
  all: rw !Nat.add_0_r !distr_lift_subst_rec; now rw !Nat.add_assoc.
Qed.

Lemma subst_telescope_cons σ k d tel :
  subst_telescope σ k (d :: tel) = subst_decl σ k d :: subst_telescope σ (S k) tel.
Proof.
  unfold subst_telescope, mapi. cbn. f_equal.
  rw mapi_rec_Sk. apply mapi_rec_ext. intros. now rw Nat.add_succ_r.
Qed.

Lemma rev_lift_telescope n k tel :
  List.rev (lift_telescope n k tel) = lift_context n k (List.rev tel).
Proof. unfold lift_telescope, lift_context, lift_decl, fold_context_k. now rw List.rev_involutive. Qed.

Lemma rev_subst_telescope σ k tel :
  List.rev (subst_telescope σ k tel) = subst_context σ k (List.rev tel).
Proof. unfold subst_telescope, subst_context, fold_context_k. now rw List.rev_involutive. Qed.

Lemma lift_mkApps n k f args :
  lift n k (mkApps f args) = mkApps (lift n k f) (map (map_annot_k (lift n) k) args).
Proof. induction args in f |- *; [reflexivity|]. cbn. now rw IHargs. Qed.

Lemma subst_mkApps σ k f args :
  subst σ k (mkApps f args) = mkApps (subst σ k f) (map (map_annot_k (subst σ) k) args).
Proof. induction args in f |- *; [reflexivity|]. cbn. now rw IHargs. Qed.

Lemma lift_app_spine_tel n k tel s T τ args :
  map (map_annot_k (lift n) k) (app_spine_tel tel s T τ args) =
  app_spine_tel (lift_telescope n (#|τ| + k) tel) s
    (lift n (#|tel| + (#|τ| + k)) T) (map (lift n k) τ) (map (lift n k) args).
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in τ, args |- *; [reflexivity|..].
  - rw lift_telescope_cons. cbn.
    now rw ih /= distr_lift_subst Nat.add_succ_r.
  - rw lift_telescope_cons. destruct args as [|a args]; [reflexivity|].
    cbn. rw (ih (a :: τ) args) /= Nat.add_succ_r.
    unfold map_annot_k. cbn.
    rw rev_lift_telescope lift_it_sort_of_prod distr_lift_subst.
    rw (distr_lift_subst_rec _ _ _ 1 k) lift_it_mkProd_or_LetIn List.length_rev.
    now rw Nat.add_succ_r.
Qed.

Lemma subst_app_spine_tel σ k tel s T τ args :
  map (map_annot_k (subst σ) k) (app_spine_tel tel s T τ args) =
  app_spine_tel (subst_telescope σ (#|τ| + k) tel) s
    (subst σ (#|tel| + (#|τ| + k)) T) (map (subst σ k) τ) (map (subst σ k) args).
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in τ, args |- *; [reflexivity|..].
  - rw subst_telescope_cons. cbn.
    now rw ih /= distr_subst Nat.add_succ_r.
  - rw subst_telescope_cons. destruct args as [|a args]; [reflexivity|].
    cbn. rw (ih (a :: τ) args) /= Nat.add_succ_r.
    unfold map_annot_k. cbn.
    rw rev_subst_telescope subst_it_sort_of_prod distr_subst.
    rw (distr_subst_rec _ _ _ 1 k) subst_it_mkProd_or_LetIn List.length_rev.
    now rw Nat.add_succ_r.
Qed.

Lemma lift_app_spine n k Δ s T args :
  map (map_annot_k (lift n) k) (app_spine Δ s T args) =
  app_spine (lift_context n k Δ) s (lift n (#|Δ| + k) T) (map (lift n k) args).
Proof.
  pose proof (rev_lift_telescope n k (List.rev Δ)) as reversed.
  rw List.rev_involutive in reversed.
  unfold app_spine. rw (lift_app_spine_tel n k (List.rev Δ) _ _ [] args)
    List.length_rev -reversed List.rev_involutive. reflexivity.
Qed.

Lemma subst_app_spine σ k Δ s T args :
  map (map_annot_k (subst σ) k) (app_spine Δ s T args) =
  app_spine (subst_context σ k Δ) s (subst σ (#|Δ| + k) T) (map (subst σ k) args).
Proof.
  pose proof (rev_subst_telescope σ k (List.rev Δ)) as reversed.
  rw List.rev_involutive in reversed.
  unfold app_spine. rw (subst_app_spine_tel σ k (List.rev Δ) _ _ [] args)
    List.length_rev -reversed List.rev_involutive. reflexivity.
Qed.

Lemma lift_subst_context n k σ Δ :
  lift_context n k (subst_context σ 0 Δ) =
  subst_context (map (lift n k) σ) 0 (lift_context n (#|σ| + k) Δ).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; [reflexivity|..];
    rw !lift_context_cons !subst_context_snoc /snoc lift_context_cons;
    rw subst_context_length lift_context_length ih /lift_decl /subst_decl /map_decl /= Nat.add_0_r;
    now rw !distr_lift_subst_rec !Nat.add_assoc.
Qed.

Lemma subst_subst_context outer k inner Δ :
  subst_context outer k (subst_context inner 0 Δ) =
  subst_context (map (subst outer k) inner) 0
    (subst_context outer (#|inner| + k) Δ).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; [reflexivity|..];
    rw !subst_context_snoc /snoc; rewrite ?subst_context_snoc; unfold snoc;
    rw !subst_context_length ih /subst_decl /map_decl /= Nat.add_0_r;
    now rw !distr_subst_rec !Nat.add_assoc.
Qed.

Lemma lift_context_set_names n k names Δ :
  #|names| = #|Δ| ->
  lift_context n k (map2 set_binder_name names Δ) =
  map2 set_binder_name names (lift_context n k Δ).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in names |- *;
    destruct names as [|name names]; cbn [map2 length]; try discriminate; try reflexivity;
    intro len_names; injection len_names as len_names;
    rw !lift_context_cons ih // map2_length len_names Nat.min_id; reflexivity.
Qed.

Lemma subst_context_set_names σ k names Δ :
  #|names| = #|Δ| ->
  subst_context σ k (map2 set_binder_name names Δ) =
  map2 set_binder_name names (subst_context σ k Δ).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in names |- *;
    destruct names as [|name names]; cbn [map2 length]; try discriminate; try reflexivity;
    intro len_names; injection len_names as len_names;
    rw !subst_context_snoc /snoc ih // map2_length len_names Nat.min_id; reflexivity.
Qed.
