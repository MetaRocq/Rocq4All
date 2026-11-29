(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PElim Require Import PElimAst PElimInduction.
From MetaRocq.PElim.Syntax Require Import PElimLiftSubst PElimTelescopeSubstitution.
Import PElimEnvironment.

Abbreviation closedn_ctx := (test_context_k closedn).
Abbreviation closed_decl n := (test_decl (closedn n)).

Local Lemma forallb_map_all {A B} (p : A -> bool) (q : B -> bool) (f : A -> B) xs :
  All (fun x => p x -> q (f x)) xs ->
  forallb p xs -> forallb q (map f xs).
Proof. induction 1; cbn; [auto|]. move/andP => [hx hxs]. rw (p0 hx) //=. now apply IHX. Qed.

Local Lemma forallb_all {A} (p q : A -> bool) xs :
  All (fun x => p x -> q x) xs -> forallb p xs -> forallb q xs.
Proof. induction 1; cbn; [auto|]. move/andP => [hx hxs]. rw (p0 hx) //=. now apply IHX. Qed.

Local Ltac prove_closed_children :=
  repeat match goal with
  | h : is_true (_ && _) |- _ => let l := fresh in let r := fresh in
    move/andP: h => [l r]
  end;
  repeat match goal with |- is_true (_ && _) => apply/andP; split end;
  first [assumption
    | solve [match goal with H : All _ ?xs, hx : is_true (forallb _ ?xs)
      |- is_true (forallb _ (map _ ?xs)) =>
        eapply forallb_map_all; [eapply All_impl; [exact H|]|exact hx];
        intros x ih hclosed; eapply ih; try eassumption; lia end]
    | solve [match goal with H : All _ ?xs, hx : is_true (forallb _ ?xs)
      |- is_true (forallb _ ?xs) =>
        eapply forallb_all; [eapply All_impl; [exact H|]|exact hx];
        intros x ih hclosed; eapply ih; try eassumption; lia end]
    | solve [match goal with ih : forall _, _ |- _ => eapply ih; try eassumption; lia end]].

Lemma closedn_upwards t k k' :
  closedn k t -> k <= k' -> closedn k' t.
Proof.
  induction t in k, k' |- * using term_nested_ind; cbn; intros hc hle; try exact hc;
    try solve [prove_closed_children].
  - apply Nat.ltb_lt. apply Nat.ltb_lt in hc. lia.
  - destruct primitive as [tag primitive]. destruct primitive; try exact hc.
    destruct a. cbn in *. destruct X as [hty [hdef hterms]]. prove_closed_children.
Qed.

Lemma closedn_lift t n k k' :
  closedn k t -> closedn (n + k) (lift n k' t).
Proof.
  induction t in n, k, k' |- * using term_nested_ind; cbn; intro hc; try exact hc; rw -?Nat.add_succ_r;
    try solve [prove_closed_children].
  - apply Nat.ltb_lt in hc. destruct (Nat.leb_spec k' n0); cbn; apply Nat.ltb_lt; lia.
  - destruct primitive as [tag primitive]. destruct primitive; try exact hc.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [hty [hdef hterms]]. prove_closed_children.
Qed.

Lemma closedn_subst t σ k d :
  forallb (closedn k) σ -> closedn (k + d + #|σ|) t ->
  closedn (k + d) (subst σ d t).
Proof.
  induction t in d |- * using term_nested_ind; cbn; intros hσ ht; try exact ht;
    try replace (S (k + d + #|σ|)) with (k + S d + #|σ|) in ht by lia;
    try replace (S (k + d)) with (k + S d) by lia;
    try solve [prove_closed_children].
  - apply Nat.ltb_lt in ht.
    destruct (Nat.leb_spec d n) as [above|below].
    + destruct (nth_error σ (n-d)) eqn:found.
      * replace (k+d) with (d+k) by lia. apply closedn_lift.
        exact (nth_error_forallb found hσ).
      * apply nth_error_None in found. cbn. apply Nat.ltb_lt. lia.
    + cbn. apply Nat.ltb_lt. lia.
  - destruct primitive as [tag primitive]. destruct primitive; try exact ht.
    destruct a. cbn in *. unfold mapu_array_model. cbn.
    destruct X as [hty [hdef hterms]]. prove_closed_children.
Qed.

Local Lemma forallb_map_eq {A B} (p : A -> bool) (q : B -> bool) (f : A -> B) xs :
  All (fun x => q (f x) = p x) xs -> forallb q (map f xs) = forallb p xs.
Proof. induction 1; cbn; congruence. Qed.

Lemma closedn_subst_instance u k t :
  closedn k (subst_instance u t) = closedn k t.
Proof.
  induction t as
    [i|name|i args IHargs|s|s s' A IHA
    |na sA sB A IHA B IHB |na sA sB A IHA B IHB body IHbody
    |na sA value IHvalue A IHA body IHbody B IHB
    |na sA sB A IHA B IHB f arg IHf IHarg
    |kn v|ind v args IHargs|ind i v args IHargs
    |proj v params s value IHparams IHvalue|ind v s|primitive IHprimitive|T IHT s f IHf|ind value]
    using term_nested_ind in k |- *;
    cbn; try reflexivity; try rewrite ?IHA ?IHT ?IHB ?IHvalue ?IHbody ?IHf ?IHarg; try reflexivity;
    try solve [apply forallb_map_eq; eapply All_impl; [eassumption|]; intros x ih; apply ih].
  - f_equal. apply forallb_map_eq. eapply All_impl; [eassumption|]; intros x ih; apply ih.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
  destruct a. cbn in *. unfold mapu_array_model. cbn.
  destruct IHprimitive as [hty [hdef hterms]]. rw hty hdef.
  f_equal. f_equal. apply forallb_map_eq. eapply All_impl; [exact hterms|].
  intros x ih. apply ih.
Qed.

Lemma closedn_ctx_cons n (d : context_decl) (Γ : context) :
  closedn_ctx n (d :: Γ) = closedn_ctx n Γ && closed_decl (n + #|Γ|) d.
Proof. cbn. now rw Nat.add_comm. Qed.

Lemma closedn_ctx_app n (Γ Δ : context) :
  closedn_ctx n (Γ ,,, Δ) = closedn_ctx n Γ && closedn_ctx (n + #|Γ|) Δ.
Proof.
  induction Δ as [|d Δ ih]; [cbn; now rw andb_true_r|].
  unfold app_context in *. cbn [app].
  rw !closedn_ctx_cons ih length_app.
  replace (n + (#|Δ| + #|Γ|)) with (n + #|Γ| + #|Δ|) by lia.
  now destruct (closedn_ctx n Γ).
Qed.

Lemma subst_instance_context_cons u d (Γ : context) :
  subst_instance u (d :: Γ) = subst_instance u d :: subst_instance u Γ.
Proof. reflexivity. Qed.

Lemma closedn_subst_instance_context k Γ u :
  closedn_ctx k (subst_instance u Γ) = closedn_ctx k Γ.
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih]; [reflexivity|..];
    rw subst_instance_context_cons !closedn_ctx_cons ih subst_instance_length;
    unfold test_decl; cbn; now rw !closedn_subst_instance.
Qed.

Lemma closedn_ctx_upwards k k' (Γ : context) :
  closedn_ctx k Γ -> k <= k' -> closedn_ctx k' Γ.
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih]; [auto|..];
    rw !closedn_ctx_cons; move/andP => [hc hdecl] le;
    rw (ih hc le) /=; move: hdecl; unfold test_decl; cbn;
    try (move/andP => []); intros;
    repeat match goal with |- is_true (_ && _) => apply/andP; split end.
  all: eapply closedn_upwards; [eassumption|lia].
Qed.

Lemma closedn_ctx_lift n k k' (Γ : context) : closedn_ctx k Γ ->
  closedn_ctx (n + k) (lift_context n k' Γ).
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih]; [auto|..];
    unfold lift_context at 1; rw fold_context_k_snoc0;
    fold (lift_context n k' Γ);
    rw !closedn_ctx_cons lift_context_length;
    move/andP => [hc hdecl]; rw (ih hc) /=; move: hdecl;
    unfold test_decl, map_decl; cbn;
    try (move/andP => []); intros;
    rw -Nat.add_assoc;
    repeat match goal with |- is_true (_ && _) => apply/andP; split end.
  all: eapply closedn_lift; eassumption.
Qed.

Lemma closedn_it_mkProd_or_LetIn n (Δ : context) s T :
  closedn n (it_mkProd_or_LetIn Δ s T) =
  closedn_ctx n Δ && closedn (n + #|Δ|) T.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in s, T |- *.
  - cbn. now rw Nat.add_0_r.
  - rw closedn_ctx_cons it_mkProd_or_LetIn_cons ih /test_decl /= Nat.add_succ_r.
    now destruct (closedn_ctx n Δ), (closedn (n + #|Δ|) b),
      (closedn (n + #|Δ|) A), (closedn (S (n + #|Δ|)) T).
  - rw closedn_ctx_cons it_mkProd_or_LetIn_cons ih /test_decl /= Nat.add_succ_r.
    now destruct (closedn_ctx n Δ), (closedn (n + #|Δ|) A),
      (closedn (S (n + #|Δ|)) T).
Qed.

Lemma closedn_to_extended_list Γ :
  forallb (closedn #|Γ|) (to_extended_list Γ).
Proof.
  unfold to_extended_list, to_extended_list_k.
  eapply Forall_forallb; eauto. 2: { intros x H; eapply H. }
  eapply Forall_impl. eapply reln_list_lift_above. constructor.
  intros t [n [-> leq]]. cbn. apply Nat.ltb_lt. lia.
Qed.

Lemma closedn_mkApps k f args :
  closedn k (mkApps f args) = closedn k f && forallb (test_annot_k closedn k) args.
Proof.
  induction args as [|[na sA sB A B a] args ih] in f |- *.
  - now cbn; rw andb_true_r.
  - rw /= ih /test_annot_k /=.
    now destruct (closedn k A), (closedn (S k) B), (closedn k f), (closedn k a).
Qed.

Lemma closedn_subst0 k σ t :
  forallb (closedn k) σ -> closedn (k + #|σ|) t -> closedn k (subst0 σ t).
Proof.
  intros hσ ht. pose proof (closedn_subst t σ k 0 hσ) as hs.
  now rw Nat.add_0_r in hs.
Qed.

Lemma closedn_app_spine_tel k Δt s T σ args :
  forallb (closedn k) σ ->
  closedn_ctx (k + #|σ|) (List.rev Δt) ->
  closedn (k + #|σ| + #|Δt|) T ->
  forallb (closedn k) args ->
  forallb (test_annot_k closedn k) (app_spine_tel Δt s T σ args).
Proof.
  induction Δt as [|d Δt ih] in σ, args |- *; cbn; auto.
  intros clσ clΔ clT clargs.
  change (is_true (closedn_ctx (k + #|σ|) ([d] ,,, List.rev Δt))) in clΔ.
  rewrite closedn_ctx_app in clΔ. move/andP: clΔ => [cld clD].
  rw closedn_ctx_cons /test_decl /= Nat.add_0_r in cld. cbn [length] in clD.
  destruct d as [na [b|] ty ds]; cbn in *.
  - move/andP: cld => [clb clty].
    apply ih; cbn; auto.
    + rw clσ andb_true_r. now eapply closedn_subst0.
    + now replace (k + S #|σ|) with (k + #|σ| + 1) by lia.
    + now replace (k + S #|σ| + #|Δt|) with (k + #|σ| + S #|Δt|) by lia.
  - destruct args as [|a args']; cbn; auto.
    move/andP: clargs => [cla clargs'].
    apply/andP; split.
    + unfold test_annot_k; cbn.
      apply/andP; split; [apply/andP; split|exact cla].
      * now eapply closedn_subst0.
      * replace (S k) with (k + 1) by lia. eapply closedn_subst; [exact clσ|].
        rw closedn_it_mkProd_or_LetIn. apply/andP; split.
        -- now replace (k + 1 + #|σ|) with (k + #|σ| + 1) by lia.
        -- rw List.length_rev. now replace (k + 1 + #|σ| + #|Δt|) with
            (k + #|σ| + S #|Δt|) by lia.
    + apply ih; cbn; auto.
      * now replace (k + S #|σ|) with (k + #|σ| + 1) by lia.
      * now replace (k + S #|σ| + #|Δt|) with (k + #|σ| + S #|Δt|) by lia.
Qed.

Lemma closedn_app_spine k Δ s T args :
  closedn_ctx k Δ -> closedn (k + #|Δ|) T -> forallb (closedn k) args ->
  forallb (test_annot_k closedn k) (app_spine Δ s T args).
Proof.
  intros clΔ clT clargs. unfold app_spine.
  eapply closedn_app_spine_tel; cbn; rw ?Nat.add_0_r ?List.rev_involutive ?List.length_rev; auto.
Qed.

Lemma subst_instance_app_ctx u (Γ Δ : context) :
  subst_instance u (Γ ,,, Δ) = subst_instance u Γ ,,, subst_instance u Δ.
Proof.
  change (map (subst_instance u) (Δ ++ Γ) =
    map (subst_instance u) Δ ++ map (subst_instance u) Γ).
  apply map_app.
Qed.

Lemma subst_closedn σ k t : closedn k t -> subst σ k t = t.
Proof.
  intro closed.
  pose proof (simpl_subst_rec t σ 0 k k ltac:(lia) (Nat.le_refl _)) as identical.
  now rw !lift_closed in identical.
Qed.

Lemma lift_context_closed n k Δ :
  closedn_ctx k Δ -> lift_context n k Δ = Δ.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih]; [reflexivity|..];
    rw closedn_ctx_cons lift_context_cons;
    move/andP => [tail head]; rw (ih tail);
    replace (#|Δ| + k) with (k + #|Δ|) by lia;
    unfold lift_decl, map_decl; cbn;
    move: head; unfold test_decl; cbn.
  - move/andP => [hb hA]. now rw (lift_closed _ _ _ hb) (lift_closed _ _ _ hA).
  - intro hA. now rw (lift_closed _ _ _ hA).
Qed.

Lemma subst_context_closed σ k Δ :
  closedn_ctx k Δ -> subst_context σ k Δ = Δ.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih]; [reflexivity|..];
    rw closedn_ctx_cons subst_context_snoc /snoc;
    move/andP => [tail head]; rw (ih tail);
    replace (#|Δ| + k) with (k + #|Δ|) by lia;
    unfold subst_decl, map_decl; cbn;
    move: head; unfold test_decl; cbn.
  - move/andP => [hb hA]. now rw (subst_closedn _ _ _ hb) (subst_closedn _ _ _ hA).
  - intro hA. now rw (subst_closedn _ _ _ hA).
Qed.

Lemma closedn_ctx_subst k k' σ Γ :
  closedn_ctx (k + k' + #|σ|) Γ ->
  forallb (closedn k) σ ->
  closedn_ctx (k + k') (subst_context σ k' Γ).
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih] in k' |- *; [reflexivity|..];
    rw !closedn_ctx_cons subst_context_snoc /snoc closedn_ctx_cons subst_context_length;
    move/andP => [tail head] values;
    rw (ih _ tail values) /=; move: head;
    unfold test_decl, map_decl, subst_decl; cbn;
    replace (k + k' + #|Γ|) with (k + (#|Γ| + k')) by lia;
    replace (k + k' + #|σ| + #|Γ|) with (k + (#|Γ| + k') + #|σ|) by lia.
  - move/andP => [hb hA]. now rw (closedn_subst _ _ _ _ values hb) (closedn_subst _ _ _ _ values hA).
  - intro hA. now apply closedn_subst.
Qed.

Lemma closedn_extended_subst Γ k k' :
  closedn_ctx k Γ ->
  forallb (closedn (k' + k + context_assumptions Γ)) (extended_subst Γ k').
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih] in k' |- *; [reflexivity|..];
    rw closedn_ctx_cons; move/andP => [tail head].
  - cbn [extended_subst context_assumptions decl_body]. apply/andP. split; [|now apply ih].
    move: head; unfold test_decl; cbn. move/andP => [hb _].
    pose proof (closedn_subst0 (k' + k + context_assumptions Γ)
      (extended_subst Γ k') (lift (context_assumptions Γ + k') #|extended_subst Γ k'| b) (ih _ tail)) as hs.
    apply hs. rw extended_subst_length.
    replace (k' + k + context_assumptions Γ + #|Γ|)
      with ((context_assumptions Γ + k') + (k + #|Γ|)) by lia.
    now apply closedn_lift.
  - cbn [extended_subst context_assumptions decl_body]. apply/andP. split.
    + cbn [closedn]. apply Nat.ltb_lt. lia.
    + replace (k' + k + S (context_assumptions Γ))
        with (S k' + k + context_assumptions Γ) by lia. now apply ih.
Qed.

Lemma closedn_ctx_expand_lets k Γ Δ :
  closedn_ctx k Γ -> closedn_ctx (k + #|Γ|) Δ ->
  closedn_ctx (k + context_assumptions Γ) (expand_lets_ctx Γ Δ).
Proof.
  intros context_closed arguments_closed.
  unfold expand_lets_ctx, expand_lets_k_ctx.
  pose proof (closedn_ctx_subst (k + context_assumptions Γ) 0
    (extended_subst Γ 0) (lift_context (context_assumptions Γ) #|Γ| Δ)) as hs.
  rw Nat.add_0_r in hs. apply hs.
  - rw extended_subst_length.
    replace (k + context_assumptions Γ + #|Γ|)
      with (context_assumptions Γ + (k + #|Γ|)) by lia.
    now apply closedn_ctx_lift.
  - now apply (closedn_extended_subst Γ k 0).
Qed.
