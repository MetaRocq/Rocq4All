(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PElim Require Import PElimAst PElimInduction.

Local Lemma map_all_eq {A B} (f g : A -> B) args :
  All (fun x => f x = g x) args -> map f args = map g args.
Proof. induction 1; cbn; congruence. Qed.

Local Lemma map_all_id {A} (f : A -> A) args :
  All (fun x => f x = x) args -> map f args = args.
Proof. induction 1; cbn; congruence. Qed.

Local Ltac solve_mapped_arguments :=
  f_equal; try solve [eauto];
  first [apply map_all_eq | apply map_all_id];
  eapply All_impl; [eassumption|]; intros x ih; exact (ih _).

Lemma subst_empty k t : subst [] k t = t.
Proof.
  induction t in k |- * using term_nested_ind; cbn; rw ?map_map; try reflexivity;
    try solve [f_equal; eauto using map_all_eq | solve_mapped_arguments].
  - destruct (Nat.leb k n); [destruct (n - k)|]; cbn; now rw ?Nat.sub_0_r.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn. destruct X as [type_subst [default_subst terms_subst]].
    rw type_subst default_subst. f_equal. f_equal.
    induction terms_subst; cbn; congruence.
Qed.

(** Substitution removes a shift past its own window, leaving the initial
    lift by [k] under the untouched binders [c]. *)
Lemma subst_lift_prefix args k c t :
  subst args (k + c) (lift (k + #|args|) c t) = lift k c t.
Proof.
  revert c. induction t using term_nested_ind; intro c; cbn; rw ?map_map; try reflexivity;
    try solve [rw -?Nat.add_succ_r; f_equal; eauto using map_all_eq | solve_mapped_arguments].
  - destruct (Nat.leb_spec c n).
    + rw (proj2 (Nat.leb_le (k + c) (k + #|args| + n)) ltac:(lia)).
      assert (outside : nth_error args (k + #|args| + n - (k + c)) = None)
        by (apply nth_error_None; lia).
      rw outside. f_equal. lia.
    + rw (proj2 (Nat.leb_gt (k + c) n) ltac:(lia)). reflexivity.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn. destruct X as [type_subst [default_subst terms_subst]].
    rw type_subst default_subst. f_equal. f_equal.
    induction terms_subst; cbn; congruence.
Qed.

Lemma subst_app_simpl l l' k t :
  subst (l ++ l') k t = subst l k (subst l' (k + #|l|) t).
Proof.
  revert k. induction t using term_nested_ind; intro k; cbn; rw ?map_map; try reflexivity;
    try solve [rw -?Nat.add_succ_l; f_equal; eauto using map_all_eq | solve_mapped_arguments].
  - destruct (Nat.leb_spec k n) as [above|below].
    + destruct (lt_dec (n - k) #|l|) as [within|after].
      * assert (first : nth_error (l ++ l') (n - k) = nth_error l (n - k))
          by (apply nth_error_app1; exact within).
        rw first.
        rw (proj2 (Nat.leb_gt (k + #|l|) n) ltac:(lia)).
        cbn. rw (proj2 (Nat.leb_le _ _) above).
        destruct (nth_error l (n - k)) eqn:found; [reflexivity|].
        apply nth_error_None in found. lia.
      * assert (second : nth_error (l ++ l') (n - k) = nth_error l' (n - k - #|l|))
          by (apply nth_error_app2; lia).
        rw second.
        rw (proj2 (Nat.leb_le (k + #|l|) n) ltac:(lia)).
        replace (n - k - #|l|) with (n - (k + #|l|)) by lia.
        destruct (nth_error l' (n - (k + #|l|))) eqn:found.
        -- symmetry. change (subst l k (lift (k + #|l|) 0 t) = lift k 0 t).
           pose proof (subst_lift_prefix l k 0 t) as cancel.
           now rw Nat.add_0_r in cancel.
        -- apply nth_error_None in found.
           cbn. rw (proj2 (Nat.leb_le k (n - #|l'|)) ltac:(lia)).
           assert (outside : nth_error l (n - #|l'| - k) = None)
             by (apply nth_error_None; lia).
           rw outside. f_equal. rw length_app. lia.
    + rw (proj2 (Nat.leb_gt (k + #|l|) n) ltac:(lia)).
      cbn. now rw (proj2 (Nat.leb_gt _ _) below).
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn. destruct X as [type_subst [default_subst terms_subst]].
    rw type_subst default_subst. f_equal. f_equal.
    induction terms_subst; cbn; congruence.
Qed.

Lemma subst_telescope_cons s k d Γ :
  subst_telescope s k (d :: Γ) =
  map_decl (subst s k) d :: subst_telescope s (S k) Γ.
Proof.
  unfold subst_telescope, mapi. cbn. f_equal.
  rw mapi_rec_Sk. apply mapi_rec_ext.
  intros. cbn. now rw Nat.add_succ_r.
Qed.

Lemma subst_telescope_empty k Δ : subst_telescope [] k Δ = Δ.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in k |- *; [reflexivity| |].
  all: rw subst_telescope_cons ih; unfold map_decl; cbn; now rw !subst_empty.
Qed.

Lemma subst_app_telescope s s' k Γ :
  subst_telescope (s ++ s') k Γ = subst_telescope s k (subst_telescope s' (#|s| + k) Γ).
Proof.
  unfold subst_telescope, mapi.
  rw mapi_rec_compose.
  apply mapi_rec_ext. intros n [na [b|] A sd] _; unfold map_decl; cbn.
  - rw !subst_app_simpl. replace (n + k + #|s|) with (n + (#|s| + k)) by lia. reflexivity.
  - rw !subst_app_simpl. replace (n + k + #|s|) with (n + (#|s| + k)) by lia. reflexivity.
Qed.

Local Ltac apply_induction := first [eassumption | match goal with ih : forall _, _ |- _ => solve [eapply ih; lia] end].

Local Ltac solve_mapped :=
  f_equal; try solve [eauto]; apply map_all_eq;
  eapply All_impl; [eassumption|]; intros x ih; eapply ih; lia.

Lemma simpl_lift t n k p i :
  i <= k + n -> k <= i ->
  lift p i (lift n k t) = lift (p + n) k t.
Proof.
  revert n k p i; induction t using term_nested_ind; intros n' k p i htop hbot;
    cbn; rewrite ?map_map; try reflexivity;
    try solve [f_equal; try apply_induction; solve_mapped | solve_mapped].
  - destruct (Nat.leb_spec k n); destruct (Nat.leb_spec i (n' + n));
      try destruct (Nat.leb_spec i n); f_equal; lia.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [hty [hdef hterms]].
    rw (hty n' k p i htop hbot) (hdef n' k p i htop hbot) !map_map.
    f_equal. f_equal. f_equal. f_equal. apply map_all_eq.
    eapply All_impl; [exact hterms|]. intros x ih. exact (ih n' k p i htop hbot).
Qed.

Lemma permute_lift t n k p i :
  i <= k -> lift p i (lift n k t) = lift n (k + p) (lift p i t).
Proof.
  revert n k p i; induction t using term_nested_ind; intros n' k p i hle;
    cbn; rewrite ?map_map; try reflexivity;
    try solve [rewrite <- ?Nat.add_succ_l; f_equal; try apply_induction; solve_mapped | solve_mapped].
  - repeat match goal with |- context [Nat.leb ?a ?b] => destruct (Nat.leb_spec a b) end;
      f_equal; lia.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [hty [hdef hterms]].
    rw (hty n' k p i hle) (hdef n' k p i hle) !map_map.
    f_equal. f_equal. f_equal. f_equal. apply map_all_eq.
    eapply All_impl; [exact hterms|]. intros x ih. exact (ih n' k p i hle).
Qed.

Lemma commut_lift_subst_rec t values n p k :
  k <= p -> lift n k (subst values p t) = subst values (p + n) (lift n k t).
Proof.
  revert values n p k; induction t using term_nested_ind; intros values n' p k hle;
    cbn; rewrite ?map_map; try reflexivity;
    try solve [rewrite <- ?Nat.add_succ_l; f_equal; try apply_induction; solve_mapped | solve_mapped].
  - destruct (Nat.leb_spec p n).
    + rewrite (proj2 (Nat.leb_le k n) ltac:(lia)).
      rewrite (proj2 (Nat.leb_le (p+n') (n'+n)) ltac:(lia)).
      replace (n' + n - (p + n')) with (n-p) by lia.
      destruct (nth_error values (n - p)) as [a|] eqn:ha.
      * rw (simpl_lift a p 0 n' k); try lia. now rewrite Nat.add_comm.
      * apply nth_error_None in ha. cbn.
        rewrite (proj2 (Nat.leb_le k (n - #|values|)) ltac:(lia)). f_equal. lia.
    + destruct (Nat.leb_spec k n).
      * rw (proj2 (Nat.leb_gt (p + n') (n' + n)) ltac:(lia)). cbn. now rw (proj2 (Nat.leb_le k n) H0).
      * rw (proj2 (Nat.leb_gt (p + n') n) ltac:(lia)). cbn. now rw (proj2 (Nat.leb_gt k n) H0).
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [hty [hdef hterms]].
    rw (hty values n' p k hle) (hdef values n' p k hle) !map_map.
    f_equal. f_equal. f_equal. f_equal. apply map_all_eq.
    eapply All_impl; [exact hterms|]. intros x ih. exact (ih values n' p k hle).
Qed.

Lemma distr_lift_subst_rec t values n p k :
  lift n (p + k) (subst values p t) =
  subst (map (lift n k) values) p (lift n (p + #|values| + k) t).
Proof.
  revert values n p k; induction t using term_nested_ind; intros values n' p k;
    cbn; rw ?map_map; try reflexivity;
    try solve [f_equal; match goal with
      | |- lift _ _ (subst values ?cut ?t) = _ =>
        match goal with ih : forall vs a b c, lift _ _ (subst _ _ t) = _ |- _ =>
          exact (ih values n' cut k) end
      end];
    try solve [f_equal; try apply_induction; solve_mapped | solve_mapped].
  - destruct (Nat.leb_spec p n) as [in_scope|out_of_scope].
    + destruct (nth_error values (n - p)) as [a|] eqn:found.
      * pose proof (nth_error_Some_length found).
        rw (proj2 (Nat.leb_gt (p + #|values| + k) n) ltac:(lia)).
        cbn. rw (proj2 (Nat.leb_le p n) in_scope) nth_error_map found.
        cbn. rw (permute_lift a n' k p 0); [lia|now rw (Nat.add_comm k p)].
      * apply nth_error_None in found as outside.
        destruct (Nat.leb_spec (p + #|values| + k) n) as [past|before].
        -- cbn. rw (proj2 (Nat.leb_le (p+k) (n-#|values|)) ltac:(lia)).
           rw (proj2 (Nat.leb_le p (n'+n)) ltac:(lia)) nth_error_map.
           assert (shifted : nth_error values (n' + n - p) = None) by (apply nth_error_None; lia).
           rw shifted length_map. cbn. f_equal. lia.
        -- cbn. rw (proj2 (Nat.leb_gt (p+k) (n-#|values|)) ltac:(lia)).
           now rw (proj2 (Nat.leb_le p n) in_scope) nth_error_map found length_map.
    + rw (proj2 (Nat.leb_gt (p + #|values| + k) n) ltac:(lia)).
      cbn. rw (proj2 (Nat.leb_gt p n) out_of_scope).
      now rw (proj2 (Nat.leb_gt (p+k) n) ltac:(lia)).
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [hty [hdef hterms]].
    rw (hty values n' p k) (hdef values n' p k) !map_map.
    f_equal. f_equal. f_equal. f_equal. apply map_all_eq.
    eapply All_impl; [exact hterms|]. intros x ih. exact (ih values n' p k).
Qed.

Lemma distr_lift_subst t values n k :
  lift n k (subst0 values t) =
  subst0 (map (lift n k) values) (lift n (#|values| + k) t).
Proof. exact (distr_lift_subst_rec t values n 0 k). Qed.

Lemma simpl_subst_rec t values n p k :
  p <= n + k -> k <= p ->
  subst values p (lift (#|values| + n) k t) = lift n k t.
Proof.
  revert values n p k; induction t using term_nested_ind; intros values n' p k htop hbot;
    cbn; rw ?map_map; try reflexivity;
    try solve [f_equal; try apply_induction; solve_mapped | solve_mapped].
  - destruct (Nat.leb_spec k n) as [in_scope|out_of_scope].
    + rw (proj2 (Nat.leb_le p (#|values| + n' + n)) ltac:(lia)).
      assert (outside : nth_error values (#|values| + n' + n - p) = None)
        by (apply nth_error_None; lia).
      rw outside. f_equal. lia.
    + now rw (proj2 (Nat.leb_gt p n) ltac:(lia)).
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [hty [hdef hterms]].
    rw (hty values n' p k htop hbot) (hdef values n' p k htop hbot) !map_map.
    f_equal. f_equal. f_equal. f_equal. apply map_all_eq.
    eapply All_impl; [exact hterms|]. intros x ih. exact (ih values n' p k htop hbot).
Qed.

Lemma distr_subst_rec t inner outer p k :
  subst outer (p + k) (subst inner p t) =
  subst (map (subst outer k) inner) p (subst outer (p + #|inner| + k) t).
Proof.
  revert inner outer p k; induction t using term_nested_ind; intros inner outer p k;
    cbn; rw ?map_map; try reflexivity;
    try solve [f_equal; match goal with
      | |- subst _ _ (subst inner ?cut ?t) = _ =>
        match goal with ih : forall xs ys a b, subst _ _ (subst _ _ t) = _ |- _ =>
          exact (ih inner outer cut k) end
      end];
    try solve [f_equal; try apply_induction; solve_mapped | solve_mapped].
  - destruct (Nat.leb_spec p n) as [in_scope|out_of_scope].
    + destruct (nth_error inner (n - p)) as [a|] eqn:found.
      * pose proof (nth_error_Some_length found).
        rw (proj2 (Nat.leb_gt (p + #|inner| + k) n) ltac:(lia)).
        cbn. rw (proj2 (Nat.leb_le p n) in_scope) nth_error_map found.
        cbn. rw (commut_lift_subst_rec a outer p k 0); [lia|now rw (Nat.add_comm k p)].
      * apply nth_error_None in found as outside.
        destruct (Nat.leb_spec (p + #|inner| + k) n) as [past|before].
        -- cbn. rw (proj2 (Nat.leb_le (p+k) (n-#|inner|)) ltac:(lia)).
           replace (n - #|inner| - (p + k)) with (n - (p + #|inner| + k)) by lia.
           destruct (nth_error outer (n - (p + #|inner| + k))) eqn:outer_result.
           ++ replace (p + #|inner| + k) with (p + k + #|map (subst outer k) inner|)
                by (rw length_map; lia).
              symmetry. rw (Nat.add_comm (p + k) #|map (subst outer k) inner|).
              apply simpl_subst_rec; lia.
           ++ apply nth_error_None in outer_result. cbn.
              rw (proj2 (Nat.leb_le p (n - #|outer|)) ltac:(lia)) nth_error_map.
              assert (remaining : nth_error inner (n - #|outer| - p) = None)
                by (apply nth_error_None; lia).
              rw remaining length_map. cbn. f_equal. lia.
        -- cbn. rw (proj2 (Nat.leb_gt (p+k) (n-#|inner|)) ltac:(lia)).
           now rw (proj2 (Nat.leb_le p n) in_scope) nth_error_map found length_map.
    + rw (proj2 (Nat.leb_gt (p + #|inner| + k) n) ltac:(lia)).
      cbn. rw (proj2 (Nat.leb_gt p n) out_of_scope).
      now rw (proj2 (Nat.leb_gt (p+k) n) ltac:(lia)).
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [hty [hdef hterms]].
    rw (hty inner outer p k) (hdef inner outer p k) !map_map.
    f_equal. f_equal. f_equal. f_equal. apply map_all_eq.
    eapply All_impl; [exact hterms|]. intros x ih. exact (ih inner outer p k).
Qed.

Lemma distr_subst outer inner t k :
  subst outer k (subst0 inner t) =
  subst0 (map (subst outer k) inner) (subst outer (#|inner| + k) t).
Proof. exact (distr_subst_rec t inner outer 0 k). Qed.

Lemma lift_zero k t : lift 0 k t = t.
Proof.
  induction t in k |- * using term_nested_ind; cbn; try reflexivity;
    try solve [f_equal; eauto | solve_mapped_arguments].
  - now destruct (Nat.leb k n).
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [type_lift [default_lift terms_lift]].
    rw type_lift default_lift. f_equal. f_equal.
    induction terms_lift; cbn; congruence.
Qed.

Lemma subst_lift_cancel args k t :
  subst args k (lift #|args| k t) = t.
Proof.
  pose proof (subst_lift_prefix args 0 k t) as cancel.
  exact (eq_trans cancel (lift_zero k t)).
Qed.

Lemma lift_context_length n k Γ : #|lift_context n k Γ| = #|Γ|.
Proof. apply fold_context_k_length. Qed.

Lemma lift_context_cons n k Γ d :
  lift_context n k (d :: Γ) = lift_decl n (#|Γ| + k) d :: lift_context n k Γ.
Proof. unfold lift_context. now rw fold_context_k_snoc0. Qed.

Lemma nth_error_lift_context n k Γ i d :
  nth_error Γ i = Some d ->
  nth_error (lift_context n k Γ) i = Some (lift_decl n (#|Γ| - S i + k) d).
Proof.
  intro found. rw lift_context_alt nth_error_mapi found.
  now replace (Nat.pred #|Γ| - i) with (#|Γ| - S i) by lia.
Qed.

(** A singleton insertion shifts variables past the cut and lifts declarations
    before it. The equation relates both the type and any stored let body. *)
Lemma singleton_insert_lookup Γ Δ new i d :
  nth_error (Δ ++ Γ) i = Some d ->
  let j := if Nat.leb #|Δ| i then S i else i in
  ∑ moved,
    nth_error (lift_context 1 0 Δ ++ new :: Γ) j = Some moved ×
    lift_decl (S j) 0 moved = lift_decl 1 #|Δ| (lift_decl (S i) 0 d).
Proof.
  intros found j. unfold j.
  destruct (Nat.leb #|Δ| i) eqn:cut.
  - apply Nat.leb_le in cut. exists d. split.
    + assert (bound : #|lift_context 1 0 Δ| <= S i) by (rw lift_context_length; lia).
      rw (nth_error_app_ge _ _ _ bound) lift_context_length.
      replace (S i - #|Δ|) with (S (i - #|Δ|)) by lia. cbn.
      now rw (nth_error_app_ge _ _ _ cut) in found.
    + destruct d as [na [body|] A sd]; unfold lift_decl, map_decl; cbn.
      all: rw !(simpl_lift _ (S i) 0 1 #|Δ|) //; lia.
  - apply Nat.leb_gt in cut.
    assert (found' : nth_error Δ i = Some d).
    { now rw (nth_error_app_lt _ _ _ cut) in found. }
    exists (lift_decl 1 (#|Δ| - S i + 0) d). split.
    + assert (bound : i < #|lift_context 1 0 Δ|) by (now rw lift_context_length).
      rw (nth_error_app_lt _ _ _ bound). now apply nth_error_lift_context.
    + destruct d as [na [body|] A sd]; unfold lift_decl, map_decl; cbn.
      all: rw !(permute_lift _ 1 (#|Δ| - S i + 0) (S i) 0) //.
      all: now replace (#|Δ| - S i + 0 + S i) with #|Δ| by lia.
Qed.

Lemma lift_closed n k t : closedn k t -> lift n k t = t.
Proof.
  revert k. induction t using term_nested_ind; intros k scoped; cbn in *;
    try reflexivity.
  all: repeat match goal with
    | h : is_true (_ && _) |- _ => apply andb_true_iff in h as [h ?]
    end.
  all: try solve [f_equal; eauto | f_equal; try solve [eauto]; apply map_all_id;
    match goal with
    | ih : All _ ?l, h : is_true (forallb _ ?l) |- _ =>
        induction ih; cbn in h; [constructor|];
        apply andb_true_iff in h as [scoped rest]; constructor; eauto
    end].
  - apply Nat.ltb_lt in scoped. rw (proj2 (Nat.leb_gt _ _) scoped). reflexivity.
  - rw (IHt k H). f_equal. apply map_all_id.
    induction X; cbn in scoped; [constructor|].
    apply andb_true_iff in scoped as [first rest]. constructor; eauto.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [type_lift [default_lift terms_lift]].
    apply andb_true_iff in scoped as [initial type_closed].
    apply andb_true_iff in initial as [values default_closed].
    rw (type_lift _ type_closed) (default_lift _ default_closed).
    f_equal. f_equal. f_equal. f_equal. apply map_all_id.
    induction terms_lift; cbn in values; [constructor|].
    apply andb_true_iff in values as [first rest]. constructor; eauto.
Qed.

Lemma lift_arity_concl n k T : arity_concl (lift n k T) = arity_concl T.
Proof. induction T in k |- *; cbn; auto. Qed.

Lemma lift_arity_up_sort n k B s' : arity_up_sort (lift n k B) s' = arity_up_sort B s'.
Proof. induction B in k |- *; cbn; auto. now rw IHB2. Qed.

Lemma lift_arity_up n k T s' : lift n k (arity_up T s') = arity_up (lift n k T) s'.
Proof.
  induction T in k |- *; cbn; auto.
  now rw IHT2 lift_arity_up_sort.
Qed.

Lemma lift_arity_relevant n k T : arity_relevant (lift n k T) = arity_relevant T.
Proof. induction T in k |- *; cbn; auto. now rw IHT2. Qed.

Lemma lift_up_at n k T s' g : lift n k (up_at T s' g) = up_at (lift n k T) s' (lift n k g).
Proof. destruct T; reflexivity. Qed.

Lemma subst_arity_concl l k T s : arity_concl T = Some s -> arity_concl (subst l k T) = Some s.
Proof. induction T in k |- *; cbn; try congruence. eauto. Qed.

Lemma subst_arity_up_sort l k B s s' :
  arity_concl B = Some s -> arity_up_sort (subst l k B) s' = arity_up_sort B s'.
Proof. induction B in k |- *; cbn; try congruence. intros h. now rw (IHB2 _ h). Qed.

Lemma subst_arity_up l k T s s' :
  arity_concl T = Some s -> subst l k (arity_up T s') = arity_up (subst l k T) s'.
Proof.
  induction T in k |- *; cbn; try congruence; auto.
  intros h. now rw (IHT2 _ h) (subst_arity_up_sort _ _ _ _ _ h).
Qed.

Lemma subst_arity_relevant l k T : arity_relevant T -> arity_relevant (subst l k T).
Proof.
  induction T in k |- *; cbn; try discriminate; auto.
  move/andP=> [hs hB]. now rw hs (IHT2 _ hB).
Qed.
Lemma arity_relevant_concl T : arity_relevant T -> ∑ s, arity_concl T = Some s.
Proof.
  induction T; cbn; try discriminate; [eexists; reflexivity|].
  move/andP=> [_ hB]. exact (IHT2 hB).
Qed.

Lemma subst_up_at l k T s s' g :
  arity_concl T = Some s -> subst l k (up_at T s' g) = up_at (subst l k T) s' (subst l k g).
Proof. destruct T; cbn; congruence. Qed.
