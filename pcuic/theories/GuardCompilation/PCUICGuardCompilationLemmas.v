(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICInduction PCUICRecursionSyntax.
From MetaRocq.PCUIC.GuardCompilation Require Import PCUICGuardCompilation
  PCUICGuardCompilationSpecification.
Import PCUICEnvironment OptionMonadNotation.
Local Open Scope type_scope.

(** * Structural properties of the translation *)

Lemma translate_list_same {A} (f : A -> option A) xs :
  All (fun x => f x = Some x) xs -> translate_list f xs = Some xs.
Proof.
  intros h. apply translate_list_as_All2. induction h; constructor; assumption.
Qed.

Lemma translate_context_same f Γ :
  onctx (fun t => f t = Some t) Γ ->
  translate_context f Γ = Some Γ.
Proof.
  intros h. apply translate_list_same. induction h; constructor; auto.
  destruct x as [na [b|] ty s], p as [hb ht]; cbn in *;
    unfold translate_decl, translate_optional; cbn; now rewrite ht, ?hb.
Qed.

Lemma translate_mfixpoint_same f defs :
  tFixProp (fun t => f t = Some t) (fun t => f t = Some t) defs ->
  translate_mfixpoint f defs = Some defs.
Proof.
  intros h. apply translate_list_same.
  induction h; constructor; auto.
  destruct x, p as [ht hb]. unfold translate_def. cbn in *. now rewrite ht, hb.
Qed.

Lemma translate_fixpoints_identity compile_tFix Σ
    (keep_fix : forall defs i, compile_tFix Σ defs i = Some (tFix defs i)) t :
  translate_fixpoints compile_tFix Σ t = Some t.
Proof.
  set (f := translate_fixpoints compile_tFix Σ).
  apply (term_forall_list_ind (fun t => f t = Some t)); intros;
    cbn [f translate_fixpoints]; try reflexivity;
    fold f in |- *; try fold f in X; try fold f in X0;
    repeat match goal with
    | H : f ?x = Some ?x |- context [f ?x] => rewrite H
    | H : All (fun t => f t = Some t) ?xs |- context [translate_list f ?xs] =>
        rewrite (translate_list_same f xs H)
    | H : tFixProp _ _ ?xs |- context [translate_mfixpoint f ?xs] =>
        rewrite (translate_mfixpoint_same f xs H)
    end; cbn; try reflexivity; try apply keep_fix.
  - destruct X as [hparams [hindices [hctx hret]]].
    destruct p as [params indices ps u ctx ret].
    cbn in hparams, hindices, hctx, hret.
    assert (hp : translate_predicate f
      (mk_predicate params indices ps u ctx ret) =
      Some (mk_predicate params indices ps u ctx ret)).
    { unfold translate_predicate. cbn [pparams pindices pcontext preturn psort puinst].
      rewrite (translate_list_same f _ hparams), (translate_list_same f _ hindices).
      rewrite (translate_context_same f _ hctx). now rewrite hret. }
    assert (hb : translate_branches f l = Some l).
    { apply translate_list_same. induction X0 as [|[ctx' body] bs [hc hb] hbs ih];
        constructor; auto.
      unfold translate_branch. cbn [bcontext bbody] in hc, hb |- *. rewrite (translate_context_same f _ hc).
      cbn. now rewrite hb. }
    rewrite hp. cbn. rewrite hb. reflexivity.
  - destruct p as [u []]; cbn in *; try reflexivity.
    destruct a as [level default ty values]. cbn in X |- *.
    destruct X as [hd [ht hv]]. fold f in |- *; try fold f in X; try fold f in X0.
    pose proof (translate_list_same f _ hv) as hvalues.
    unfold translate_list in hvalues. now rewrite hvalues, hd, ht.
Qed.

Lemma translate_list_app {A B} (f : A -> option B) xs ys xs' ys' :
  translate_list f xs = Some xs' -> translate_list f ys = Some ys' ->
  translate_list f (xs ++ ys) = Some (xs' ++ ys').
Proof.
  intros hx hy. apply translate_list_as_All2 in hx, hy.
  apply translate_list_as_All2. induction hx; cbn; auto.
Qed.

Lemma translate_def_inv f d d' :
  translate_def f d = Some d' ->
  (f d.(dtype) = Some d'.(dtype)) × (f d.(dbody) = Some d'.(dbody))
  × (d.(dname) = d'.(dname)) × (d.(dsort) = d'.(dsort)) × (d.(rarg) = d'.(rarg)).
Proof.
  unfold translate_def. destruct (f (dtype d)), (f (dbody d)); try discriminate.
  intros [= <-]. repeat split.
Qed.

Lemma translate_context_app f Γ Δ Γ' Δ' :
  translate_context f Γ = Some Γ' -> translate_context f Δ = Some Δ' ->
  translate_context f (Γ ,,, Δ) = Some (Γ' ,,, Δ').
Proof. unfold translate_context, app_context. intros; now apply translate_list_app. Qed.

Lemma translate_fixpoints_mkApps compile_tFix Σ t t' args args' :
  let f := translate_fixpoints compile_tFix Σ in
  f t = Some t' ->
  translate_spine f args = Some args' ->
  f (mkApps t args) = Some (mkApps t' args').
Proof.
  cbv zeta. intros ht hargs.
  unfold translate_spine in hargs.
  apply translate_list_as_All2 in hargs.
  induction hargs in t, t', ht |- *; cbn [mkApps]; auto.
  apply IHhargs.
  destruct x as [na sA sB A B u]. unfold translate_annot in r. cbn [aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg] in r.
  destruct (translate_fixpoints compile_tFix Σ A) eqn:hA; try discriminate.
  destruct (translate_fixpoints compile_tFix Σ B) eqn:hB; try discriminate.
  destruct (translate_fixpoints compile_tFix Σ u) eqn:hu; try discriminate.
  injection r as <-. cbn [mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg translate_fixpoints]. now rewrite hA, hB, ht, hu.
Qed.

Lemma translate_list_map {A B} (f : A -> option B) (g : A -> A) (h : B -> B)
    xs ys :
  All (fun x => forall y, f x = Some y -> f (g x) = Some (h y)) xs ->
  translate_list f xs = Some ys ->
  translate_list f (map g xs) = Some (map h ys).
Proof.
  intros hall hrel. apply translate_list_as_All2 in hrel.
  apply translate_list_as_All2.
  induction hrel; cbn; constructor.
  - inversion hall as [|? ? hhead ?]; subst. auto.
  - apply IHhrel. now inversion hall.
Qed.

Lemma translate_list_length {A B} (f : A -> option B) xs ys :
  translate_list f xs = Some ys -> #|xs| = #|ys|.
Proof.
  intros h. apply translate_list_as_All2 in h. exact (All2_length h).
Qed.

(** A declaration is translated against the already compiled declarations
    that preceded it. Record that prefix explicitly at lookup time. *)
Lemma translate_global_declarations_lookup compile univs retro ds ds' kn d :
  translate_global_declarations compile univs retro ds = Some ds' ->
  lookup_global ds kn = Some d ->
  ∑ newer prefix d',
    (ds' = newer ++ (kn, d') :: prefix) ×
    (lookup_global ds' kn = Some d') ×
    (translate_global_decl
      (compile (mk_global_env univs prefix retro, declaration_universes d)) d =
      Some d').
Proof.
  induction ds as [|[key decl] ds ih] in ds' |- *;
    cbn [translate_global_declarations lookup_global fst snd]; try discriminate.
  destruct (translate_global_declarations compile univs retro ds) as [prefix|]
    eqn:ep; try discriminate.
  destruct (translate_global_decl
    (compile (mk_global_env univs prefix retro, declaration_universes decl)) decl)
    as [out|] eqn:et; try discriminate.
  intros [= <-].
  cbn [lookup_global fst snd].
  destruct (kn == key) eqn:ekey.
  - intros [= <-]. exists [], prefix, out.
    assert (kn = key) as -> by (now apply eqb_eq in ekey).
    exact (eq_refl, (eq_refl, et)).
  - intros hd.
    destruct (ih _ eq_refl hd) as [newer [old [out' [splitds [hlookup htrans]]]]].
    exists ((key, out) :: newer), old, out'.
    exact (f_equal (cons (key, out)) splitds, (hlookup, htrans)).
Qed.

Lemma translate_fixpoints_mkApps_inv compile_tFix Σ t args out :
  let f := translate_fixpoints compile_tFix Σ in
  f (mkApps t args) = Some out ->
  ∑ t' args', (f t = Some t') × (translate_spine f args = Some args') ×
    (out = mkApps t' args').
Proof.
  cbv zeta. induction args as [|a args ih] in t, out |- *.
  - intros e. exists out, []. exact (e, (eq_refl, eq_refl)).
  - cbn [mkApps]. intros e.
    destruct (ih _ _ e) as [h [args' [eh [es eo]]]].
    destruct a as [na sA sB A B u].
    cbn [mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg translate_fixpoints] in eh.
    destruct (translate_fixpoints compile_tFix Σ A) as [A'|] eqn:eA,
      (translate_fixpoints compile_tFix Σ B) as [B'|] eqn:eB,
      (translate_fixpoints compile_tFix Σ t) as [t'|] eqn:et,
      (translate_fixpoints compile_tFix Σ u) as [u'|] eqn:eu; try discriminate.
    injection eh as <-.
    exists t', (mk_app_annot na sA sB A' B' u' :: args').
    split; [reflexivity|]. split; [|exact eo].
    unfold translate_spine, translate_list in *. cbn [map map_option_out].
    assert (ea : translate_annot (translate_fixpoints compile_tFix Σ)
      (mk_app_annot na sA sB A B u) = Some (mk_app_annot na sA sB A' B' u')).
    { unfold translate_annot. cbn [aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
      now rewrite eA, eB, eu. }
    now rewrite ea, es.
Qed.

(** * Lifting, substitution and universe instances *)

Local Ltac invert_translation h :=
  repeat lazymatch type of h with
    | (let* x := ?u in _) = Some _ =>
        let e := fresh "e" in destruct u eqn:e; cbv beta iota in h; try discriminate
    | option_map _ ?u = Some _ =>
        let e := fresh "e" in destruct u eqn:e; cbn [option_map] in h; try discriminate
    end.

Section Lift.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ).

Local Definition lift_compatible t :=
  (forall n k out, f t = Some out -> f (lift n k t) = Some (lift n k out)).

Local Lemma translate_lift_list xs n k ys :
  All lift_compatible xs ->
  translate_list f xs = Some ys ->
  translate_list f (map (lift n k) xs) = Some (map (lift n k) ys).
Proof.
  intros hall. apply translate_list_map.
  induction hall; constructor; auto.
Qed.

Local Lemma translate_lift_defs defs defs' n k q :
  tFixProp lift_compatible lift_compatible defs ->
  translate_mfixpoint f defs = Some defs' ->
  translate_mfixpoint f (map (map_def (lift n k) (lift n q)) defs) =
    Some (map (map_def (lift n k) (lift n q)) defs').
Proof.
  intros hall. apply translate_list_map.
  induction hall as [|[na ty body r s] defs [ht hb] hall ih]; constructor; auto.
  intros d' hd. unfold translate_def in *.
  cbn [map_def dtype dbody dname dsort rarg] in *.
  destruct (f ty) eqn:ety, (f body) eqn:eb; try discriminate.
  injection hd as <-. cbn [map_def dtype dbody dname dsort rarg].
  now rewrite (ht n k _ ety), (hb n q _ eb).
Qed.

Local Ltac solve_lift_children :=
  repeat match goal with
    | e : (f ?t = Some ?t'), ih : lift_compatible ?t |-
        context [f (lift ?n ?k ?t)] =>
      rewrite (ih n k t' e)
    | e : translate_list f ?xs = Some ?ys, ih : All ?P ?xs |-
        context [translate_list f (map (lift ?n ?k) ?xs)] =>
      rewrite (translate_lift_list xs n k ys ih e)
    end.

Local Lemma translate_lift_predicate p p' n k :
  tCasePredProp lift_compatible lift_compatible p ->
  translate_predicate f p = Some p' ->
  translate_predicate f (map_predicate_k id (lift n) k p) =
    Some (map_predicate_k id (lift n) k p').
Proof.
  destruct p as [params indices sort univ ctx ret].
  intros [hp [hi [_ hr]]] h.
  unfold translate_predicate in h |- *.
  cbn [map_predicate_k pparams pindices pcontext preturn psort puinst] in *.
  invert_translation h. injection h as <-.
  cbn [map_predicate_k pcontext pparams pindices preturn psort puinst].
  solve_lift_children.
  match goal with
  | e : translate_context f ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rewrite (translate_list_length (translate_decl f) _ _ e)
  end.
  reflexivity.
Qed.

Local Lemma translate_lift_branches branches branches' n k :
  tCaseBrsProp lift_compatible branches ->
  translate_branches f branches = Some branches' ->
  translate_branches f (map_branches_k (lift n) id k branches) =
    Some (map_branches_k (lift n) id k branches').
Proof.
  intros hall. unfold translate_branches, map_branches_k.
  apply translate_list_map.
  induction hall as [|[ctx body] bs [_ hb] hall ih]; constructor; auto.
  intros b' h. unfold translate_branch, map_branch_k in h |- *.
  cbn [bcontext bbody id] in *.
  invert_translation h. injection h as <-.
  cbn [bcontext bbody].
  solve_lift_children.
  match goal with
  | e : translate_context f ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rewrite (translate_list_length (translate_decl f) _ _ e)
  end.
  reflexivity.
Qed.

Lemma translate_fixpoints_lift (compile_lift : compile_tFix_lift compile_tFix Σ) t :
  forall n k out, f t = Some out -> f (lift n k t) = Some (lift n k out).
Proof.
  apply (term_forall_list_ind (fun t => lift_compatible t));
    intros; unfold lift_compatible in |- *; intros n' k out translated;
    cbn [lift translate_fixpoints] in translated |- *;
    try solve [injection translated as <-; reflexivity].
  all: try solve
    [invert_translation translated; injection translated as <-;
     cbn [lift translate_fixpoints]; solve_lift_children; reflexivity].
  all: try solve
    [invert_translation translated;
     match goal with
     | h : translate_mfixpoint f ?defs = Some ?defs',
       ih : tFixProp ?P ?Q ?defs |- _ =>
         pose proof (translate_list_length _ _ _ h) as hlen;
         rewrite (translate_lift_defs _ _ _ _ _ ih h);
         try (unfold compile_tFix_lift, lift_mfixpoint in compile_lift;
              rewrite hlen; exact (compile_lift _ _ _ _ _ translated));
         injection translated as <-; cbn [lift]; now rewrite hlen
     end].
  - invert_translation translated. injection translated as <-.
    cbn [lift].
    match goal with
    | ep : translate_predicate f p = Some ?p',
      eb : translate_branches f l = Some ?l' |- _ =>
        rewrite (translate_lift_predicate _ _ _ _ X ep),
          (translate_lift_branches _ _ _ _ X0 eb)
    end.
    solve_lift_children. reflexivity.
  - destruct p as [tag []]; try (injection translated as <-; reflexivity).
    destruct a as [level default ty values].
    cbn in translated |- *.
    unfold RecursionSyntax.obind in translated |- *.
    unfold option_map in translated.
    change (map_option_out (map f values)) with (translate_list f values) in translated.
    destruct X as [hd [ht hv]]. cbn in hd, ht, hv.
    destruct (f default) eqn:ed, (f ty) eqn:et, (translate_list f values) eqn:ev;
      try discriminate.
    injection translated as <-.
    cbn.
    change (map_option_out (map f (map (lift n' k) values)))
      with (translate_list f (map (lift n' k) values)).
    solve_lift_children. reflexivity.
Qed.
End Lift.

Section Substitution.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ).

Context (compile_subst : compile_tFix_subst compile_tFix Σ)
  (compile_lift : compile_tFix_lift compile_tFix Σ)
  (values values' : list term) (hvalues : translate_list f values = Some values').

Local Definition subst_compatible t :=
  forall k out, f t = Some out -> f (subst values k t) = Some (subst values' k out).

Local Lemma translate_subst_list xs k ys :
  All subst_compatible xs ->
  translate_list f xs = Some ys ->
  translate_list f (map (subst values k) xs) = Some (map (subst values' k) ys).
Proof.
  intros hall. apply translate_list_map.
  induction hall; constructor; auto.
Qed.

Local Lemma translate_subst_defs defs defs' k q :
  tFixProp subst_compatible subst_compatible defs ->
  translate_mfixpoint f defs = Some defs' ->
  translate_mfixpoint f (map (map_def (subst values k) (subst values q)) defs) =
    Some (map (map_def (subst values' k) (subst values' q)) defs').
Proof.
  intros hall. apply translate_list_map.
  induction hall as [|[na ty body r s] defs [ht hb] hall ih]; constructor; auto.
  intros d' hd. unfold translate_def in *.
  cbn [map_def dtype dbody dname dsort rarg] in *.
  destruct (f ty) eqn:ety, (f body) eqn:eb; try discriminate.
  injection hd as <-. cbn [map_def dtype dbody dname dsort rarg].
  now rewrite (ht k _ ety), (hb q _ eb).
Qed.

Local Ltac solve_subst_children :=
  repeat match goal with
    | e : (f ?t = Some ?t'), ih : subst_compatible ?t |-
        context [f (subst values ?k ?t)] =>
      rewrite (ih k t' e)
    | e : translate_list f ?xs = Some ?ys, ih : All ?P ?xs |-
        context [translate_list f (map (subst values ?k) ?xs)] =>
      rewrite (translate_subst_list xs k ys ih e)
    end.

Local Lemma translate_subst_predicate p p' k :
  tCasePredProp subst_compatible subst_compatible p ->
  translate_predicate f p = Some p' ->
  translate_predicate f (map_predicate_k id (subst values) k p) =
    Some (map_predicate_k id (subst values') k p').
Proof.
  destruct p as [params indices sort univ ctx ret].
  intros [hp [hi [_ hr]]] h.
  unfold translate_predicate in h |- *.
  cbn [map_predicate_k pparams pindices pcontext preturn psort puinst] in *.
  invert_translation h. injection h as <-.
  cbn [map_predicate_k pcontext pparams pindices preturn psort puinst].
  solve_subst_children.
  match goal with
  | e : translate_context f ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rewrite (translate_list_length (translate_decl f) _ _ e)
  end.
  reflexivity.
Qed.

Local Lemma translate_subst_branches branches branches' k :
  tCaseBrsProp subst_compatible branches ->
  translate_branches f branches = Some branches' ->
  translate_branches f (map_branches_k (subst values) id k branches) =
    Some (map_branches_k (subst values') id k branches').
Proof.
  intros hall. unfold translate_branches, map_branches_k.
  apply translate_list_map.
  induction hall as [|[ctx body] bs [_ hb] hall ih]; constructor; auto.
  intros b' h. unfold translate_branch, map_branch_k in h |- *.
  cbn [bcontext bbody id] in *.
  invert_translation h. injection h as <-.
  cbn [bcontext bbody].
  solve_subst_children.
  match goal with
  | e : translate_context f ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rewrite (translate_list_length (translate_decl f) _ _ e)
  end.
  reflexivity.
Qed.

Lemma translate_fixpoints_subst t :
  forall k out, f t = Some out -> f (subst values k t) = Some (subst values' k out).
Proof.
  apply (term_forall_list_ind (fun t => subst_compatible t));
    intros; unfold subst_compatible in |- *; intros k out translated;
    cbn [subst translate_fixpoints] in translated |- *;
    try solve [injection translated as <-; reflexivity].
  all: try solve
    [invert_translation translated; injection translated as <-;
     cbn [subst translate_fixpoints]; solve_subst_children; reflexivity].
  all: try solve
    [invert_translation translated;
     match goal with
     | h : translate_mfixpoint f ?defs = Some ?defs',
       ih : tFixProp ?P ?Q ?defs |- _ =>
         pose proof (translate_list_length _ _ _ h) as hlen;
         rewrite (translate_subst_defs _ _ _ _ ih h);
         try (unfold compile_tFix_subst, subst_mfixpoint in compile_subst;
              rewrite hlen; exact (compile_subst _ _ _ _ _ _ hvalues translated));
         injection translated as <-; cbn [subst]; now rewrite hlen
     end].
  - injection translated as <-. cbn [subst].
    destruct (k <=? n)%nat; [|reflexivity].
    destruct (nth_error values (n - k)) as [t0|] eqn:hv.
    + destruct (translate_list_nth_error _ _ _ _ _ hvalues hv) as [t' [ht' htr]].
      rewrite ht'. now apply translate_fixpoints_lift.
    + assert (hn : nth_error values' (n - k) = None).
      { apply nth_error_None in hv. apply nth_error_None.
        now rewrite <- (translate_list_length _ _ _ hvalues). }
      rewrite hn, (translate_list_length _ _ _ hvalues). reflexivity.
  - invert_translation translated. injection translated as <-.
    cbn [subst].
    match goal with
    | ep : translate_predicate f p = Some ?p',
      eb : translate_branches f l = Some ?l' |- _ =>
        rewrite (translate_subst_predicate _ _ _ X ep),
          (translate_subst_branches _ _ _ X0 eb)
    end.
    solve_subst_children. reflexivity.
  - destruct p as [tag []]; try (injection translated as <-; reflexivity).
    destruct a as [level default ty elements].
    cbn in translated |- *.
    unfold RecursionSyntax.obind in translated |- *.
    unfold option_map in translated.
    change (map_option_out (map f elements)) with (translate_list f elements) in translated.
    destruct X as [hd [ht hv]]. cbn in hd, ht, hv.
    destruct (f default) eqn:ed, (f ty) eqn:et, (translate_list f elements) eqn:ev;
      try discriminate.
    injection translated as <-.
    cbn.
    change (map_option_out (map f (map (subst values k) elements)))
      with (translate_list f (map (subst values k) elements)).
    solve_subst_children. reflexivity.
Qed.
End Substitution.

Section UniverseInstance.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ).

Local Definition instance_compatible t :=
  (forall u out, f t = Some out -> f (subst_instance_constr u t) = Some (subst_instance_constr u out)).

Local Lemma translate_instance_list xs u ys :
  All instance_compatible xs ->
  translate_list f xs = Some ys ->
  translate_list f (map (subst_instance_constr u) xs) = Some (map (subst_instance_constr u) ys).
Proof.
  intros hall. apply translate_list_map.
  induction hall; constructor; auto.
Qed.

Local Lemma translate_instance_defs defs defs' u :
  tFixProp instance_compatible instance_compatible defs ->
  translate_mfixpoint f defs = Some defs' ->
  translate_mfixpoint f (map (map_def_su (subst_instance_sort u) (subst_instance_constr u) (subst_instance_constr u)) defs) =
    Some (map (map_def_su (subst_instance_sort u) (subst_instance_constr u) (subst_instance_constr u)) defs').
Proof.
  intros hall. apply translate_list_map.
  induction hall as [|[na ty body r s] defs [ht hb] hall ih]; constructor; auto.
  intros d' hd. unfold translate_def in *.
  cbn [map_def_su dtype dbody dname dsort rarg] in *.
  destruct (f ty) eqn:ety, (f body) eqn:eb; try discriminate.
  injection hd as <-. cbn [map_def_su dtype dbody dname dsort rarg].
  now rewrite (ht u _ ety), (hb u _ eb).
Qed.

Local Ltac solve_instance_children :=
  repeat match goal with
    | e : (f ?t = Some ?t'), ih : instance_compatible ?t |-
        context [f (subst_instance_constr ?u ?t)] =>
      rewrite (ih u t' e)
    | e : translate_list f ?xs = Some ?ys, ih : All ?P ?xs |-
        context [translate_list f (map (subst_instance_constr ?u) ?xs)] =>
      rewrite (translate_instance_list xs u ys ih e)
    end.

Local Lemma translate_instance_predicate p p' u :
  tCasePredProp instance_compatible instance_compatible p ->
  translate_predicate f p = Some p' ->
  translate_predicate f (map_predicate (subst_instance_instance u) (subst_instance_sort u) (subst_instance_constr u) (subst_instance_constr u) id p) =
    Some (map_predicate (subst_instance_instance u) (subst_instance_sort u) (subst_instance_constr u) (subst_instance_constr u) id p').
Proof.
  destruct p as [params indices sort univ ctx ret].
  intros [hp [hi [_ hr]]] h.
  unfold translate_predicate in h |- *.
  cbn [map_predicate pparams pindices pcontext preturn psort puinst id] in *.
  invert_translation h. injection h as <-.
  cbn [map_predicate pcontext pparams pindices preturn psort puinst id].
  solve_instance_children.
  reflexivity.
Qed.

Local Lemma translate_instance_branches branches branches' u :
  tCaseBrsProp instance_compatible branches ->
  translate_branches f branches = Some branches' ->
  translate_branches f (map (map_branch (subst_instance_constr u) id) branches) =
    Some (map (map_branch (subst_instance_constr u) id) branches').
Proof.
  intros hall. unfold translate_branches, map_branches.
  apply translate_list_map.
  induction hall as [|[ctx body] bs [_ hb] hall ih]; constructor; auto.
  intros b' h. unfold translate_branch, map_branch in h |- *.
  cbn [bcontext bbody id] in *.
  invert_translation h. injection h as <-.
  cbn [bcontext bbody].
  solve_instance_children.
  reflexivity.
Qed.

Lemma translate_fixpoints_subst_instance (compile_instance : compile_tFix_instance compile_tFix Σ) t :
  forall u out, f t = Some out -> f (subst_instance_constr u t) = Some (subst_instance_constr u out).
Proof.
  apply (term_forall_list_ind (fun t => instance_compatible t));
    intros; unfold instance_compatible in |- *; intros u' out translated;
    cbn [subst_instance_constr translate_fixpoints] in translated |- *;
    try solve [injection translated as <-; reflexivity].
  all: try solve
    [invert_translation translated; injection translated as <-;
     cbn [subst_instance_constr translate_fixpoints]; solve_instance_children; reflexivity].
  all: try solve
    [invert_translation translated;
     match goal with
     | h : translate_mfixpoint f ?defs = Some ?defs',
       ih : tFixProp ?P ?Q ?defs |- _ =>
         rewrite (translate_instance_defs _ _ _ ih h);
         try (unfold compile_tFix_instance, instance_mfixpoint in compile_instance;
              exact (compile_instance _ _ _ _ translated));
         injection translated as <-; reflexivity
     end].
  - invert_translation translated. injection translated as <-.
    cbn [subst_instance_constr].
    match goal with
    | ep : translate_predicate f p = Some ?p',
      eb : translate_branches f l = Some ?l' |- _ =>
        rewrite (translate_instance_predicate _ _ _ X ep),
          (translate_instance_branches _ _ _ X0 eb)
    end.
    solve_instance_children. reflexivity.
  - destruct p as [tag []]; try (injection translated as <-; reflexivity).
    destruct a as [level default ty values].
    cbn in translated |- *.
    unfold RecursionSyntax.obind in translated |- *.
    unfold option_map in translated.
    change (map_option_out (map f values)) with (translate_list f values) in translated.
    destruct X as [hd [ht hv]]. cbn in hd, ht, hv.
    destruct (f default) eqn:ed, (f ty) eqn:et, (translate_list f values) eqn:ev;
      try discriminate.
    injection translated as <-.
    cbn.
    change (map_option_out (map f (map (subst_instance_constr u') values)))
      with (translate_list f (map (subst_instance_constr u') values)).
    solve_instance_children. reflexivity.
Qed.
End UniverseInstance.

Lemma translate_fix_context compile_tFix Σ defs defs' :
  compile_tFix_lift compile_tFix Σ ->
  let f := translate_fixpoints compile_tFix Σ in
  translate_mfixpoint f defs = Some defs' ->
  translate_context f (fix_context defs) = Some (fix_context defs').
Proof.
  intros lift_ok. cbv zeta. intros h.
  unfold translate_mfixpoint in h. apply translate_list_as_All2 in h.
  unfold translate_context, fix_context, mapi. apply translate_list_as_All2, All2_rev.
  set (to_decl := fun i (d : def sort term) => vass d.(dname) d.(dsort) (lift0 i d.(dtype))).
  change (All2 (fun x y => translate_decl (translate_fixpoints compile_tFix Σ) x = Some y)
    (mapi_rec to_decl defs 0) (mapi_rec to_decl defs' 0)).
  generalize 0. intros j.
  induction h in j |- *; cbn [mapi_rec]; constructor; auto.
  destruct (translate_def_inv _ _ _ r) as [hty [_ [hna [hds _]]]].
  unfold to_decl, translate_decl, translate_optional. cbn.
  rewrite (translate_fixpoints_lift _ _ lift_ok _ _ _ _ hty), hna, hds.
  reflexivity.
Qed.

Lemma translate_decl_map f (g h : term -> term) (su : sort -> sort) d d' :
  (forall t t', f t = Some t' -> f (g t) = Some (h t')) ->
  translate_decl f d = Some d' ->
  translate_decl f (map_decl_su su g d) = Some (map_decl_su su h d').
Proof.
  intros commute. destruct d as [na [b|] A s];
    unfold translate_decl, translate_optional;
    cbn [map_decl_su decl_name decl_body decl_type decl_sort option_map];
    destruct (f A) eqn:eA; try discriminate.
  - destruct (f b) eqn:eb; try discriminate.
    intros [= <-]. cbn [map_decl_su decl_name decl_body decl_type decl_sort option_map].
    now rewrite (commute _ _ eA), (commute _ _ eb).
  - intros [= <-]. cbn [map_decl_su decl_name decl_body decl_type decl_sort option_map].
    now rewrite (commute _ _ eA).
Qed.

Lemma translate_context_rev f Γ Γ' :
  translate_context f Γ = Some Γ' ->
  translate_context f (List.rev Γ) = Some (List.rev Γ').
Proof.
  intros h. apply translate_list_as_All2, All2_rev.
  now apply translate_list_as_All2 in h.
Qed.

Lemma translate_context_map_k f (g h : nat -> term -> term) Γ Γ' :
  (forall k t t', f t = Some t' -> f (g k t) = Some (h k t')) ->
  translate_context f Γ = Some Γ' ->
  translate_context f (mapi (fun k => map_decl (g k)) Γ) =
    Some (mapi (fun k => map_decl (h k)) Γ').
Proof.
  intros commute hctx.
  apply translate_list_as_All2 in hctx. apply translate_list_as_All2.
  unfold mapi. generalize 0. intros k.
  induction hctx in k |- *; cbn [mapi_rec]; constructor; auto.
  exact (translate_decl_map _ _ _ id _ _ (commute k) r).
Qed.

Lemma translate_subst_telescope compile_tFix Σ values values' k Δ Δ' :
  compile_tFix_lift compile_tFix Σ ->
  compile_tFix_subst compile_tFix Σ ->
  let f := translate_fixpoints compile_tFix Σ in
  translate_list f values = Some values' ->
  translate_context f Δ = Some Δ' ->
  translate_context f (subst_telescope values k Δ) =
    Some (subst_telescope values' k Δ').
Proof.
  intros lift_ok subst_ok. cbv zeta. intros hvals hΔ.
  unfold subst_telescope.
  eapply translate_context_map_k; [|exact hΔ].
  intros. eapply translate_fixpoints_subst; eassumption.
Qed.

Lemma translate_subst_instance_context compile_tFix Σ u Δ Δ' :
  compile_tFix_instance compile_tFix Σ ->
  let f := translate_fixpoints compile_tFix Σ in
  translate_context f Δ = Some Δ' ->
  translate_context f (subst_instance u Δ) = Some (subst_instance u Δ').
Proof.
  intros inst_ok. cbv zeta. intros hctx.
  apply translate_list_as_All2 in hctx.
  change (translate_context (translate_fixpoints compile_tFix Σ)
    (map (map_decl_su (subst_instance_sort u) (subst_instance_constr u)) Δ) =
    Some (map (map_decl_su (subst_instance_sort u) (subst_instance_constr u)) Δ')).
  apply translate_list_as_All2.
  induction hctx; cbn [map]; constructor; auto.
  apply translate_decl_map; [|exact r].
  intros t t' e. exact (translate_fixpoints_subst_instance _ _ inst_ok t u t' e).
Qed.

Lemma translate_list_rev {A B} (f : A -> option B) xs ys :
  translate_list f xs = Some ys ->
  translate_list f (List.rev xs) = Some (List.rev ys).
Proof.
  intros h. apply translate_list_as_All2, All2_rev.
  now apply translate_list_as_All2 in h.
Qed.

Lemma translate_list_firstn {A B} (f : A -> option B) xs ys n :
  translate_list f xs = Some ys ->
  translate_list f (firstn n xs) = Some (firstn n ys).
Proof.
  intros h. apply translate_list_as_All2 in h. apply translate_list_as_All2.
  induction h in n |- *; destruct n; cbn; constructor; auto.
Qed.

Lemma translate_list_skipn {A B} (f : A -> option B) xs ys n :
  translate_list f xs = Some ys ->
  translate_list f (skipn n xs) = Some (skipn n ys).
Proof.
  intros h. apply translate_list_as_All2 in h. apply translate_list_as_All2.
  induction h in n |- *; destruct n; cbn; auto; constructor; auto.
Qed.

Lemma translate_context_assumptions f Γ Γ' :
  translate_context f Γ = Some Γ' ->
  context_assumptions Γ = context_assumptions Γ'.
Proof.
  intros h. apply translate_list_as_All2 in h.
  induction h; [reflexivity|].
  destruct x as [na [b|] A s]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (f A); try discriminate;
    try (destruct (f b); try discriminate);
    injection r as <-; cbn; now rewrite IHh.
Qed.

Section ExpandLets.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ).
Context (lift_ok : compile_tFix_lift compile_tFix Σ)
  (subst_ok : compile_tFix_subst compile_tFix Σ).

Lemma translate_extended_subst Γ Γ' n :
  translate_context f Γ = Some Γ' ->
  translate_list f (extended_subst Γ n) = Some (extended_subst Γ' n).
Proof.
  intros h. apply translate_list_as_All2 in h.
  induction h in n |- *; [reflexivity|].
  destruct x as [na [b|] A s]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (f A); try discriminate.
  - destruct (f b) as [b'|] eqn:eb; try discriminate. injection r as <-.
    change (translate_list f
      (subst0 (extended_subst l n)
        (lift (context_assumptions l + n) #|extended_subst l n| b) :: extended_subst l n) =
      Some (subst0 (extended_subst l' n)
        (lift (context_assumptions l' + n) #|extended_subst l' n| b') :: extended_subst l' n)).
    apply translate_list_as_All2. constructor.
    + eapply translate_fixpoints_subst; try eassumption; [apply IHh|].
      assert (ea : context_assumptions l = context_assumptions l').
      { apply (translate_context_assumptions f), translate_list_as_All2. exact h. }
      pose proof (All2_length h) as el.
      rewrite !extended_subst_length, ea, el.
      now apply translate_fixpoints_lift.
    + apply translate_list_as_All2, IHh.
  - injection r as <-. cbn [extended_subst decl_body].
    apply translate_list_as_All2. constructor; [reflexivity|].
    apply translate_list_as_All2, IHh.
Qed.

Lemma translate_expand_lets_k Γ Γ' t t' k :
  translate_context f Γ = Some Γ' -> f t = Some t' ->
  f (expand_lets_k Γ k t) = Some (expand_lets_k Γ' k t').
Proof.
  intros hΓ ht. unfold expand_lets_k.
  eapply translate_fixpoints_subst; try eassumption.
  - now apply translate_extended_subst.
  - rewrite (translate_context_assumptions _ _ _ hΓ), (translate_list_length _ _ _ hΓ).
    now apply translate_fixpoints_lift.
Qed.
End ExpandLets.

Lemma translate_context_fold_k f (g h : nat -> term -> term) Γ Γ' :
  (forall k t t', f t = Some t' -> f (g k t) = Some (h k t')) ->
  translate_context f Γ = Some Γ' ->
  translate_context f (fold_context_k g Γ) = Some (fold_context_k h Γ').
Proof.
  intros commute eΓ. unfold fold_context_k.
  apply translate_context_rev. eapply translate_context_map_k; [exact commute|].
  now apply translate_context_rev.
Qed.

Lemma translate_lift_context compile_tFix Σ n k Γ Γ' :
  compile_tFix_lift compile_tFix Σ ->
  let f := translate_fixpoints compile_tFix Σ in
  translate_context f Γ = Some Γ' ->
  translate_context f (lift_context n k Γ) = Some (lift_context n k Γ').
Proof.
  intros lift_ok. cbv zeta. intros h.
  unfold lift_context. apply translate_context_fold_k; [|exact h].
  intros depth t t' e. exact (translate_fixpoints_lift _ _ lift_ok t n (depth + k) t' e).
Qed.

Lemma translate_subst_context compile_tFix Σ values values' k Γ Γ' :
  compile_tFix_lift compile_tFix Σ ->
  compile_tFix_subst compile_tFix Σ ->
  let f := translate_fixpoints compile_tFix Σ in
  translate_list f values = Some values' ->
  translate_context f Γ = Some Γ' ->
  translate_context f (subst_context values k Γ) = Some (subst_context values' k Γ').
Proof.
  intros lift_ok subst_ok. cbv zeta. intros he h.
  unfold subst_context. apply translate_context_fold_k; [|exact h].
  intros. eapply translate_fixpoints_subst; eassumption.
Qed.

Section MatchContexts.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ).
Context (lift_ok : compile_tFix_lift compile_tFix Σ)
  (subst_ok : compile_tFix_subst compile_tFix Σ).

Lemma translate_expand_lets_ctx Γ Γ' Δ Δ' k :
  translate_context f Γ = Some Γ' ->
  translate_context f Δ = Some Δ' ->
  translate_context f (expand_lets_k_ctx Γ k Δ) =
    Some (expand_lets_k_ctx Γ' k Δ').
Proof.
  intros hΓ hΔ. unfold expand_lets_k_ctx.
  apply translate_subst_context; auto.
  - now apply translate_extended_subst.
  - rewrite (translate_context_assumptions _ _ _ hΓ), (translate_list_length _ _ _ hΓ).
    now apply translate_lift_context.
Qed.

Lemma translate_smash_context Γ Γ' Δ Δ' :
  translate_context f Γ = Some Γ' -> translate_context f Δ = Some Δ' ->
  translate_context f (smash_context Γ Δ) = Some (smash_context Γ' Δ').
Proof.
  intros hΓ hΔ. apply translate_list_as_All2 in hΔ.
  induction hΔ in Γ, Γ', hΓ |- *; [exact hΓ|].
  destruct x as [na [b|] A s]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (f A) as [A'|] eqn:eA; try discriminate.
  - destruct (f b) as [b'|] eqn:eb; try discriminate. injection r as <-.
    cbn [smash_context]. apply IHhΔ.
    apply translate_subst_context; auto.
    unfold translate_list. cbn [map map_option_out]. now rewrite eb.
  - injection r as <-. cbn [smash_context]. apply IHhΔ.
    apply translate_list_app; [exact hΓ|].
    unfold translate_list. cbn [map map_option_out].
    unfold translate_decl, translate_optional. cbn. now rewrite eA.
Qed.

Lemma translate_inst_case_context (inst_ok : compile_tFix_instance compile_tFix Σ)
    params params' u Γ Γ' :
  translate_list f params = Some params' -> translate_context f Γ = Some Γ' ->
  translate_context f (inst_case_context params u Γ) =
    Some (inst_case_context params' u Γ').
Proof.
  intros hp hΓ. unfold inst_case_context.
  apply translate_subst_context; auto.
  - now apply translate_list_rev.
  - now apply translate_subst_instance_context.
Qed.

End MatchContexts.

Lemma translate_reln f Γ Γ' xs n :
  translate_context f Γ = Some Γ' ->
  reln xs n Γ = reln xs n Γ'.
Proof.
  intros h. apply translate_list_as_All2 in h.
  induction h in xs, n |- *; [reflexivity|].
  destruct x as [na [b|] A s]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (f A); try discriminate;
    try (destruct (f b); try discriminate);
    injection r as <-; cbn [reln decl_body]; apply IHh.
Qed.

Lemma translate_forget_types f Γ Γ' :
  translate_context f Γ = Some Γ' -> forget_types Γ = forget_types Γ'.
Proof.
  intros h. apply translate_list_as_All2 in h.
  induction h; [reflexivity|].
  destruct x as [na [b|] A s]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (f A); try discriminate;
    try (destruct (f b); try discriminate);
    injection r as <-; unfold forget_types in *; cbn; now rewrite IHh.
Qed.

Lemma translate_set_binder_names f names Γ Γ' :
  translate_context f Γ = Some Γ' ->
  translate_context f (map2 set_binder_name names Γ) =
    Some (map2 set_binder_name names Γ').
Proof.
  intros h. apply translate_list_as_All2 in h. apply translate_list_as_All2.
  induction h in names |- *; destruct names; cbn [map2]; constructor; auto.
  destruct x as [na [b|] A s]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (f A) eqn:eA; try discriminate;
    try (destruct (f b) eqn:eb; try discriminate);
    injection r as <-; unfold translate_decl, translate_optional, set_binder_name;
    cbn; now rewrite eA, ?eb.
Qed.

Lemma translate_it_sort_of_prod f Γ Γ' s :
  translate_context f Γ = Some Γ' ->
  it_sort_of_prod Γ s = it_sort_of_prod Γ' s.
Proof.
  intros h. apply translate_list_as_All2 in h.
  unfold it_sort_of_prod.
  induction h in s |- *; cbn [fold_left]; auto.
  destruct x as [na [b|] A ds]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (f A); try discriminate;
    try (destruct (f b); try discriminate);
    injection r as <-; apply IHh.
Qed.

Section ComputedSpines.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ).
Context (lift_ok : compile_tFix_lift compile_tFix Σ)
  (subst_ok : compile_tFix_subst compile_tFix Σ).

Lemma translate_it_mkProd_or_LetIn Γ Γ' s T T' :
  translate_context f Γ = Some Γ' -> f T = Some T' ->
  f (it_mkProd_or_LetIn Γ s T) = Some (it_mkProd_or_LetIn Γ' s T').
Proof.
  intros hctx hT. apply translate_list_as_All2 in hctx.
  unfold it_mkProd_or_LetIn.
  induction hctx in s, T, T', hT |- *; cbn [fold_left fst snd]; auto.
  destruct x as [na [b|] A ds]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (f A) eqn:eA; try discriminate;
    try (destruct (f b) eqn:eb; try discriminate);
    injection r as <-; apply IHhctx;
    cbn [mkProd_or_LetIn decl_body decl_name decl_sort decl_type translate_fixpoints];
    now rewrite eA, hT, ?eb.
Qed.

Lemma translate_it_mkLambda_or_LetIn Γ Γ' s T T' t t' :
  translate_context f Γ = Some Γ' -> f T = Some T' -> f t = Some t' ->
  f (it_mkLambda_or_LetIn Γ T s t) = Some (it_mkLambda_or_LetIn Γ' T' s t').
Proof.
  intros hctx hT ht. apply translate_list_as_All2 in hctx.
  unfold it_mkLambda_or_LetIn.
  induction hctx in s, T, T', t, t', hT, ht |- *; cbn [fold_left fst snd]; auto.
  destruct x as [na [b|] A ds]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (f A) eqn:eA; try discriminate;
    try (destruct (f b) eqn:eb; try discriminate);
    injection r as <-;
    cbn [mkLambda_or_LetIn type_of_lambda_or_LetIn decl_body decl_name decl_sort decl_type fst snd].
  - apply IHhctx.
    + eapply translate_fixpoints_subst; try eassumption.
      unfold translate_list. cbn [map map_option_out]. now rewrite eb.
    + cbn [translate_fixpoints]. now rewrite eb, eA, ht, hT.
  - apply IHhctx.
    + cbn [translate_fixpoints]. now rewrite eA, hT.
    + cbn [translate_fixpoints]. now rewrite eA, hT, ht.
Qed.

Lemma translate_app_spine_tel Δ Δ' s T T' subs subs' args args' :
  translate_context f Δ = Some Δ' -> f T = Some T' ->
  translate_list f subs = Some subs' -> translate_list f args = Some args' ->
  translate_spine f (app_spine_tel Δ s T subs args) =
    Some (app_spine_tel Δ' s T' subs' args').
Proof.
  intros hctx hT hsubs hargs. apply translate_list_as_All2 in hctx.
  induction hctx in subs, subs', args, args', hsubs, hargs |- *.
  - reflexivity.
  - destruct x as [na [b|] A ds]; unfold translate_decl, translate_optional in r;
      cbn in r; destruct (f A) as [A'|] eqn:eA; try discriminate.
    + destruct (f b) as [b'|] eqn:eb; try discriminate. injection r as <-.
      cbn [app_spine_tel decl_body]. apply IHhctx; [|exact hargs].
      apply translate_list_as_All2. constructor.
      * eapply translate_fixpoints_subst; eassumption.
      * now apply translate_list_as_All2.
    + injection r as <-.
      destruct args as [|a args]; [now destruct args'|].
      destruct args' as [|a' args']; unfold translate_list in hargs;
        cbn [map map_option_out] in hargs.
      { destruct (f a), (map_option_out (map f args)); discriminate. }
      destruct (f a) as [av|] eqn:ea, (map_option_out (map f args)) eqn:eargs;
        try discriminate. injection hargs as <- <-.
      cbn [app_spine_tel decl_body decl_name decl_sort decl_type].
      apply translate_list_as_All2. constructor.
      * unfold translate_annot. cbn [aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
        assert (esort : it_sort_of_prod (List.rev l) s = it_sort_of_prod (List.rev l') s).
        { apply (translate_it_sort_of_prod f). apply translate_context_rev, translate_list_as_All2. exact hctx. }
        assert (edom : f (subst0 subs A) = Some (subst0 subs' A')).
        { eapply translate_fixpoints_subst; eassumption. }
        assert (ecod : f (subst subs 1 (it_mkProd_or_LetIn (List.rev l) s T)) =
            Some (subst subs' 1 (it_mkProd_or_LetIn (List.rev l') s T'))).
        { eapply translate_fixpoints_subst; try eassumption.
          apply translate_it_mkProd_or_LetIn; [|exact hT].
          apply translate_context_rev, translate_list_as_All2. exact hctx. }
        now rewrite edom, ecod, ea, esort.
      * apply translate_list_as_All2, IHhctx; [|exact eargs].
        apply translate_list_as_All2. constructor; [exact ea|].
        now apply translate_list_as_All2.
Qed.

Lemma translate_app_spine Δ Δ' s T T' args args' :
  translate_context f Δ = Some Δ' -> f T = Some T' ->
  translate_list f args = Some args' ->
  translate_spine f (app_spine Δ s T args) = Some (app_spine Δ' s T' args').
Proof.
  intros hΔ hT hargs. unfold app_spine.
  apply translate_app_spine_tel; auto using translate_context_rev.
Qed.
End ComputedSpines.

(** * Declaration lookup in the translated environment *)

(** Term preservation consumes corresponding declarations. Environment
    preservation must establish this relation in the ambient universe context. *)
Record translated_declarations (compile : guard_compiler) (Σ Σ' : global_env_ext) : Type := {
  compilation_global_universes : Σ'.1.(universes) = Σ.1.(universes);
  compilation_local_universes : Σ'.2 = Σ.2;
  compilation_retroknowledge : Σ'.1.(retroknowledge) = Σ.1.(retroknowledge);
  compilation_lookup : forall kn d,
    lookup_env Σ.1 kn = Some d ->
    ∑ d', (lookup_env Σ'.1 kn = Some d') ×
      (translate_global_decl (compile Σ') d = Some d')
}.

(** The target compiler may accept more inputs. A successful result in a
    declaration's prefix must remain the result in the ambient environment. *)
Local Definition preserves_result {A B} (f g : A -> option B) (source : A) :=
  forall target, f source = Some target -> g source = Some target.

Local Lemma translate_list_preserves_result {A B} (f g : A -> option B) xs :
  All (preserves_result f g) xs ->
  preserves_result (translate_list f) (translate_list g) xs.
Proof.
  intros hall ys hys.
  apply translate_list_as_All2 in hys.
  apply translate_list_as_All2.
  induction hys; constructor.
  - inversion hall as [|? ? hhead ?]; subst. exact (hhead _ r).
  - apply IHhys. now inversion hall.
Qed.

Local Ltac solve_translation :=
  unfold preserves_result in *;
  intros; cbn [decl_type decl_body decl_name decl_sort option_default] in *;
  repeat match goal with
  | [ h : (let* x := option_map _ ?a in _) = Some _ |- _ ] =>
    let e := fresh "e" in destruct a eqn:e; cbn [option_map] in h; try discriminate
  | [ h : (let* x := ?a in _) = Some _ |- _ ] =>
    let e := fresh "e" in destruct a eqn:e; cbv beta iota in h; try discriminate
  | [ h : option_map _ (let* x := ?a in _) = Some _ |- _ ] =>
    let e := fresh "e" in destruct a eqn:e; cbv beta iota in h; try discriminate
  | [ h : option_map _ ?a = Some _ |- _ ] =>
    let e := fresh "e" in destruct a eqn:e; cbn [option_map] in h; try discriminate
  end;
  repeat match goal with
  | [ p : forall _, Some ?v = Some _ -> ?rhs = Some _ |- context [?rhs] ] =>
      rewrite (p v eq_refl)
  | [ h : ?lhs = Some ?y, p : forall _, ?lhs = Some _ -> ?rhs = Some _ |- context [?rhs] ] =>
      rewrite (p _ h)
  end;
  repeat match goal with
  | [ h : Some _ = Some _ |- _ ] => injection h as <-
  end;
  try reflexivity.

Local Lemma translate_decl_preserves_result f g d :
  ondecl (preserves_result f g) d ->
  preserves_result (translate_decl f) (translate_decl g) d.
Proof.
  destruct d as [na [b|] A s]; intros [hb hA];
    unfold translate_decl, translate_optional;
    cbn [decl_type decl_body decl_name decl_sort] in *; solve_translation.
Qed.

Local Lemma translate_context_preserves_result f g Γ :
  onctx (preserves_result f g) Γ ->
  preserves_result (translate_context f) (translate_context g) Γ.
Proof.
  intros h. apply translate_list_preserves_result.
  eapply All_impl; [exact h|]. apply translate_decl_preserves_result.
Qed.

Local Lemma translate_mfixpoint_preserves_result f g defs :
  tFixProp (preserves_result f g) (preserves_result f g) defs ->
  preserves_result (translate_mfixpoint f) (translate_mfixpoint g) defs.
Proof.
  intros h. apply translate_list_preserves_result.
  eapply All_impl; [exact h|].
  intros d [ht hb]. unfold translate_def. solve_translation.
Qed.

Local Lemma translate_predicate_preserves_result f g p :
  tCasePredProp (preserves_result f g) (preserves_result f g) p ->
  preserves_result (translate_predicate f) (translate_predicate g) p.
Proof.
  intros [hparams [hindices [hctx hret]]].
  pose proof (translate_list_preserves_result f g _ hparams).
  pose proof (translate_list_preserves_result f g _ hindices).
  pose proof (translate_context_preserves_result f g _ hctx).
  unfold translate_predicate. solve_translation.
Qed.

Local Lemma translate_branches_preserves_result f g bs :
  tCaseBrsProp (preserves_result f g) bs ->
  preserves_result (translate_branches f) (translate_branches g) bs.
Proof.
  intros h. apply translate_list_preserves_result.
  eapply All_impl; [exact h|].
  intros b [hctx hb].
  pose proof (translate_context_preserves_result f g _ hctx).
  unfold translate_branch. solve_translation.
Qed.

Lemma translate_fixpoints_preserves_result compile_tFix Σ Σ' t t' :
  (forall defs i compiled, compile_tFix Σ defs i = Some compiled ->
    compile_tFix Σ' defs i = Some compiled) ->
  translate_fixpoints compile_tFix Σ t = Some t' ->
  translate_fixpoints compile_tFix Σ' t = Some t'.
Proof.
  intros hcompile. revert t'.
  set (f_prefix := translate_fixpoints compile_tFix Σ).
  set (f_ambient := translate_fixpoints compile_tFix Σ').
  change (preserves_result f_prefix f_ambient t).
  apply (term_forall_list_ind (preserves_result f_prefix f_ambient)).
  all: intros; try unfold preserves_result;
    cbn [f_prefix f_ambient translate_fixpoints] in *; fold f_prefix f_ambient; try fold f_prefix in H.
  all: repeat match goal with
  | [ h : All _ ?xs |- _ ] =>
      pose proof (translate_list_preserves_result f_prefix f_ambient xs h); clear h
  | [ h : tFixProp _ _ ?ds |- _ ] =>
      pose proof (translate_mfixpoint_preserves_result f_prefix f_ambient ds h); clear h
  | [ h : tCasePredProp _ _ ?p |- _ ] =>
      pose proof (translate_predicate_preserves_result f_prefix f_ambient p h); clear h
  | [ h : tCaseBrsProp _ ?bs |- _ ] =>
      pose proof (translate_branches_preserves_result f_prefix f_ambient bs h); clear h
  end.
  all: try solve [solve_translation | solve_translation; now apply hcompile].
  - destruct p as [? []]; cbn in *; try solve [solve_translation].
    destruct a as [level default ty values].
    cbn in X |- *. fold f_prefix f_ambient in X |- *.
    destruct X as [hd [ht hv]].
    pose proof (translate_list_preserves_result f_prefix f_ambient _ hv) as hvalues.
    unfold preserves_result, translate_list in hvalues.
    unfold RecursionSyntax.obind.
    solve_translation.
Qed.

Local Lemma translate_global_decl_preserves_result f g d :
  (forall t, preserves_result f g t) ->
  preserves_result (translate_global_decl f) (translate_global_decl g) d.
Proof.
  intros h.
  assert (hlist : forall xs, preserves_result (translate_list f) (translate_list g) xs)
    by (intros xs; apply translate_list_preserves_result; induction xs; constructor; auto).
  assert (hctx : forall Γ, preserves_result (translate_context f) (translate_context g) Γ).
  { intros Γ. apply translate_context_preserves_result.
    induction Γ as [|[na [b|] A s] Γ ih]; constructor; auto;
      split; first [exact (h b) | exact tt | exact (h A)]. }
  assert (hoptional : forall b, preserves_result (translate_optional f) (translate_optional g) b).
  { intros [b|].
    - specialize (h b). unfold translate_optional. solve_translation.
    - unfold translate_optional. solve_translation. }
  assert (hctor : forall c, preserves_result (translate_constructor_body f) (translate_constructor_body g) c).
  { intros c. specialize (hctx c.(cstr_args)).
    specialize (hlist c.(cstr_indices)). specialize (h c.(cstr_type)).
    unfold translate_constructor_body. solve_translation. }
  assert (hproj : forall p, preserves_result (translate_projection_body f) (translate_projection_body g) p).
  { intros p. specialize (h p.(proj_type)). unfold translate_projection_body. solve_translation. }
  assert (hcomponent : forall b,
    preserves_result (translate_one_inductive_body f) (translate_one_inductive_body g) b).
  { intros b. specialize (hctx b.(ind_indices)). specialize (h b.(ind_type)).
    assert (e_ind_ctors : preserves_result
      (translate_list (translate_constructor_body f))
      (translate_list (translate_constructor_body g)) b.(ind_ctors)).
    { apply translate_list_preserves_result. induction (ind_ctors b); constructor; auto. }
    assert (e_ind_projs : preserves_result
      (translate_list (translate_projection_body f))
      (translate_list (translate_projection_body g)) b.(ind_projs)).
    { apply translate_list_preserves_result. induction (ind_projs b); constructor; auto. }
    unfold translate_one_inductive_body. solve_translation. }
  destruct d as [c|m]; unfold preserves_result; cbn [translate_global_decl].
  - specialize (h c.(cst_type)). specialize (hoptional c.(cst_body)).
    assert (hc : preserves_result (translate_constant_body f) (translate_constant_body g) c).
    { unfold translate_constant_body. solve_translation. }
    solve_translation.
  - specialize (hctx m.(ind_params)).
    assert (e_ind_bodies : preserves_result
      (translate_list (translate_one_inductive_body f))
      (translate_list (translate_one_inductive_body g)) m.(ind_bodies)).
    { apply translate_list_preserves_result. induction (ind_bodies m); constructor; auto. }
    assert (hm : preserves_result (translate_mutual_inductive_body f) (translate_mutual_inductive_body g) m).
    { unfold translate_mutual_inductive_body. solve_translation. }
    solve_translation.
Qed.

Lemma translate_environment_declarations compile_tFix Σ Σ' :
  compile_tFix_prefix_coherent compile_tFix ->
  translate_environment (translate_fixpoints compile_tFix) Σ = Some Σ' ->
  NoDup (map fst Σ'.1.(declarations)) ->
  translated_declarations (translate_fixpoints compile_tFix) Σ Σ'.
Proof.
  intros coherent henvironment hnames.
  destruct Σ as [[univs source retro] ambient_univs].
  unfold translate_environment, translate_global_env in henvironment.
  cbn [fst snd universes retroknowledge declarations] in henvironment.
  destruct (translate_global_declarations (translate_fixpoints compile_tFix) univs retro source)
    as [target|] eqn:et; try discriminate.
  injection henvironment as <-. constructor; try reflexivity.
  intros kn decl hlookup.
  unfold lookup_env in hlookup |- *. cbn [fst declarations] in hlookup |- *.
  destruct (translate_global_declarations_lookup _ _ _ _ _ _ _ et hlookup)
    as [newer [older [decl' [hext [hdecl' hprefix]]]]].
  exists decl'. split; [exact hdecl'|].
  eapply translate_global_decl_preserves_result; [|exact hprefix].
  intros t t' ht. eapply translate_fixpoints_preserves_result; [|exact ht].
  rewrite hext.
  change (forall defs index compiled,
    compile_tFix (mk_global_env univs older retro, declaration_universes decl) defs index = Some compiled ->
    compile_tFix (mk_global_env univs (newer ++ ([(kn, decl')] ++ older)) retro, ambient_univs)
      defs index = Some compiled).
  assert (hprefix_names : NoDup (map fst ((newer ++ [(kn, decl')]) ++ older))).
  { rewrite <- app_assoc.
    change (NoDup (map fst (newer ++ (kn, decl') :: older))).
    now rewrite <- hext. }
  rewrite app_assoc.
  intros defs index compiled.
  exact (coherent univs retro older (newer ++ [(kn, decl')])
    (declaration_universes decl) ambient_univs defs index compiled hprefix_names).
Qed.
