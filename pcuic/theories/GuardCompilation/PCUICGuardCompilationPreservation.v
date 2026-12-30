(* Distributed under the terms of the MIT license. *)
From Stdlib Require ssreflect ssrbool.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICInduction PCUICRecursionSyntax
  PCUICSize PCUICTyping PCUICCumulativitySpec PCUICCtxInst PCUICClosedTyp PCUICAstUtils
  PCUICConversionBoundary PCUICSigmaCalculus PCUICInstConv PCUICLiftSubst
  PCUICGuardSpecification PCUICAlphaAdmissible PCUICUnivSubst PCUICAnnotatedSmash
  PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICEquality PCUICCumulSize PCUICWeakeningTyp
  PCUICNatLiteralShape PCUICNatRegistration PCUICEraseAnnotations PCUICWfUniverses
  PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.GuardCompilation Require Import PCUICGuardCompilationSpecification.
From Stdlib Require Import Lia.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound.
From Equations.Prop Require Import DepElim.
Import PCUICEnvironment OptionMonadNotation.
Local Open Scope type_scope.

(** * Translation of mutual definitions and recursive substitutions *)

Lemma translate_list_as_All2 {A B} (f : A -> option B) xs ys :
  translate_list f xs = Some ys <~> All2 (fun x y => f x = Some y) xs ys.
Proof.
  split.
  - apply map_option_out_map_Some.
  - unfold translate_list. intros h. induction h as [|x y xs ys hxy hxs ih]; cbn; [reflexivity|now rewrite hxy, ih].
Defined.

Lemma translate_list_nth_error {A B} (f : A -> option B) xs ys n x :
  translate_list f xs = Some ys ->
  nth_error xs n = Some x ->
  ∑ y, (nth_error ys n = Some y) × (f x = Some y).
Proof.
  intros h hx. apply translate_list_as_All2 in h.
  destruct (All2_nth_error_Some n x h hx) as [y [hy hf]].
  exists y. exact (hy, hf).
Defined.

Lemma translate_mfixpoint_nth f defs defs' i d :
  translate_mfixpoint f defs = Some defs' ->
  nth_error defs i = Some d ->
  ∑ d', (nth_error defs' i = Some d') × (translate_def f d = Some d').
Proof. apply translate_list_nth_error. Defined.

Lemma translate_term_tFix translate_tFix Σ defs defs' i :
  translate_mfixpoint (translate_term translate_tFix Σ) defs = Some defs' ->
  translate_term translate_tFix Σ (tFix defs i) = translate_tFix Σ defs' i.
Proof. cbn [translate_term]. now intros ->. Qed.

Lemma translate_term_fix_subst translate_tFix Σ defs defs' :
  let translate := translate_term translate_tFix Σ in
  translate_mfixpoint translate defs = Some defs' ->
  (forall i, i < #|defs| -> ∑ t, translate_tFix Σ defs' i = Some t) ->
  ∑ values, translate_list translate (fix_subst defs) = Some values.
Proof.
  cbv zeta. intros hdefs hcompile.
  unfold fix_subst.
  assert (aux : forall n, n <= #|defs| ->
    ∑ values, translate_list (translate_term translate_tFix Σ)
      ((fix aux n := match n with
       | 0 => [] | S k => tFix defs k :: aux k end) n) = Some values).
  { induction n; intros hn; [exists []; reflexivity|].
    destruct (IHn (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) hn)) as [values hvalues].
    destruct (hcompile n hn) as [t ht].
    exists (t :: values).
    unfold translate_list in *. cbn [map map_option_out].
    rewrite (translate_term_tFix _ _ _ _ _ hdefs), ht, hvalues.
    reflexivity. }
  apply aux, Nat.le_refl.
Qed.

Lemma translate_term_false_impredicative translate_tFix Σ na s :
  translate_term translate_tFix Σ (False_impredicative na s) =
    Some (False_impredicative na s).
Proof. reflexivity. Qed.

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

Lemma translate_term_identity translate_tFix Σ
    (keep_fix : forall defs i, translate_tFix Σ defs i = Some (tFix defs i)) t :
  translate_term translate_tFix Σ t = Some t.
Proof.
  set (f := translate_term translate_tFix Σ).
  apply (term_forall_list_ind (fun t => f t = Some t)); intros;
    cbn [f translate_term]; try reflexivity;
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

Lemma translate_term_mkApps translate_tFix Σ t t' args args' :
  let translate := translate_term translate_tFix Σ in
  translate t = Some t' ->
  translate_spine translate args = Some args' ->
  translate (mkApps t args) = Some (mkApps t' args').
Proof.
  cbv zeta. intros ht hargs.
  unfold translate_spine in hargs.
  apply translate_list_as_All2 in hargs.
  induction hargs in t, t', ht |- *; cbn [mkApps]; auto.
  apply IHhargs.
  destruct x as [na sA sB A B u]. unfold translate_annot in r. cbn [aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg] in r.
  destruct (translate_term translate_tFix Σ A) eqn:hA; try discriminate.
  destruct (translate_term translate_tFix Σ B) eqn:hB; try discriminate.
  destruct (translate_term translate_tFix Σ u) eqn:hu; try discriminate.
  injection r as <-. cbn [mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg translate_term]. now rewrite hA, hB, ht, hu.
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

Lemma translate_term_mkApps_inv translate_tFix Σ t args out :
  let translate := translate_term translate_tFix Σ in
  translate (mkApps t args) = Some out ->
  ∑ t' args', (translate t = Some t') × (translate_spine translate args = Some args') ×
    (out = mkApps t' args').
Proof.
  cbv zeta. induction args as [|a args ih] in t, out |- *.
  - intros e. exists out, []. exact (e, (eq_refl, eq_refl)).
  - cbn [mkApps]. intros e.
    destruct (ih _ _ e) as [h [args' [eh [es eo]]]].
    destruct a as [na sA sB A B u].
    cbn [mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg translate_term] in eh.
    destruct (translate_term translate_tFix Σ A) as [A'|] eqn:eA,
      (translate_term translate_tFix Σ B) as [B'|] eqn:eB,
      (translate_term translate_tFix Σ t) as [t'|] eqn:et,
      (translate_term translate_tFix Σ u) as [u'|] eqn:eu; try discriminate.
    injection eh as <-.
    exists t', (mk_app_annot na sA sB A' B' u' :: args').
    split; [reflexivity|]. split; [|exact eo].
    unfold translate_spine, translate_list in *. cbn [map map_option_out].
    assert (ea : translate_annot (translate_term translate_tFix Σ)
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
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ).

Local Definition lift_compatible t :=
  (forall n k out, translate t = Some out -> translate (lift n k t) = Some (lift n k out)).

Local Lemma translate_lift_list xs n k ys :
  All lift_compatible xs ->
  translate_list translate xs = Some ys ->
  translate_list translate (map (lift n k) xs) = Some (map (lift n k) ys).
Proof.
  intros hall. apply translate_list_map.
  induction hall; constructor; auto.
Qed.

Local Lemma translate_lift_defs defs defs' n k q :
  tFixProp lift_compatible lift_compatible defs ->
  translate_mfixpoint translate defs = Some defs' ->
  translate_mfixpoint translate (map (map_def (lift n k) (lift n q)) defs) =
    Some (map (map_def (lift n k) (lift n q)) defs').
Proof.
  intros hall. apply translate_list_map.
  induction hall as [|[na ty body r s] defs [ht hb] hall ih]; constructor; auto.
  intros d' hd. unfold translate_def in *.
  cbn [map_def dtype dbody dname dsort rarg] in *.
  destruct (translate ty) eqn:ety, (translate body) eqn:eb; try discriminate.
  injection hd as <-. cbn [map_def dtype dbody dname dsort rarg].
  now rewrite (ht n k _ ety), (hb n q _ eb).
Qed.

Local Ltac solve_lift_children :=
  repeat match goal with
    | e : (translate ?t = Some ?t'), ih : lift_compatible ?t |-
        context [translate (lift ?n ?k ?t)] =>
      rewrite (ih n k t' e)
    | e : translate_list translate ?xs = Some ?ys, ih : All ?P ?xs |-
        context [translate_list translate (map (lift ?n ?k) ?xs)] =>
      rewrite (translate_lift_list xs n k ys ih e)
    end.

Local Lemma translate_lift_predicate p p' n k :
  tCasePredProp lift_compatible lift_compatible p ->
  translate_predicate translate p = Some p' ->
  translate_predicate translate (map_predicate_k id (lift n) k p) =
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
  | e : translate_context translate ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rewrite (translate_list_length (translate_decl translate) _ _ e)
  end.
  reflexivity.
Qed.

Local Lemma translate_lift_branches branches branches' n k :
  tCaseBrsProp lift_compatible branches ->
  translate_branches translate branches = Some branches' ->
  translate_branches translate (map_branches_k (lift n) id k branches) =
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
  | e : translate_context translate ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rewrite (translate_list_length (translate_decl translate) _ _ e)
  end.
  reflexivity.
Qed.

Lemma translate_term_lift (compile_lift : raw_tFix_lift translate_tFix Σ) t :
  forall n k out, translate t = Some out -> translate (lift n k t) = Some (lift n k out).
Proof.
  apply (term_forall_list_ind (fun t => lift_compatible t));
    intros; unfold lift_compatible in |- *; intros n' k out translated;
    cbn [lift translate_term] in translated |- *;
    try solve [injection translated as <-; reflexivity].
  all: try solve
    [invert_translation translated; injection translated as <-;
     cbn [lift translate_term]; solve_lift_children; reflexivity].
  all: try solve
    [invert_translation translated;
     match goal with
     | h : translate_mfixpoint translate ?defs = Some ?defs',
       ih : tFixProp ?P ?Q ?defs |- _ =>
         pose proof (translate_list_length _ _ _ h) as hlen;
         rewrite (translate_lift_defs _ _ _ _ _ ih h);
         try (unfold raw_tFix_lift, lift_mfixpoint in compile_lift;
              rewrite hlen; exact (compile_lift _ _ _ _ _ translated));
         injection translated as <-; cbn [lift]; now rewrite hlen
     end].
  - invert_translation translated. injection translated as <-.
    cbn [lift].
    match goal with
    | ep : translate_predicate translate p = Some ?p',
      eb : translate_branches translate l = Some ?l' |- _ =>
        rewrite (translate_lift_predicate _ _ _ _ X ep),
          (translate_lift_branches _ _ _ _ X0 eb)
    end.
    solve_lift_children. reflexivity.
  - destruct p as [tag []]; try (injection translated as <-; reflexivity).
    destruct a as [level default ty values].
    cbn in translated |- *.
    unfold RecursionSyntax.obind in translated |- *.
    unfold option_map in translated.
    change (map_option_out (map translate values)) with (translate_list translate values) in translated.
    destruct X as [hd [ht hv]]. cbn in hd, ht, hv.
    destruct (translate default) eqn:ed, (translate ty) eqn:et, (translate_list translate values) eqn:ev;
      try discriminate.
    injection translated as <-.
    cbn.
    change (map_option_out (map translate (map (lift n' k) values)))
      with (translate_list translate (map (lift n' k) values)).
    solve_lift_children. reflexivity.
Qed.
End Lift.

Section Substitution.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ).

Context (compile_subst : raw_tFix_subst translate_tFix Σ)
  (compile_lift : raw_tFix_lift translate_tFix Σ)
  (values values' : list term) (hvalues : translate_list translate values = Some values').

Local Definition subst_compatible t :=
  forall k out, translate t = Some out -> translate (subst values k t) = Some (subst values' k out).

Local Lemma translate_subst_list xs k ys :
  All subst_compatible xs ->
  translate_list translate xs = Some ys ->
  translate_list translate (map (subst values k) xs) = Some (map (subst values' k) ys).
Proof.
  intros hall. apply translate_list_map.
  induction hall; constructor; auto.
Qed.

Local Lemma translate_subst_defs defs defs' k q :
  tFixProp subst_compatible subst_compatible defs ->
  translate_mfixpoint translate defs = Some defs' ->
  translate_mfixpoint translate (map (map_def (subst values k) (subst values q)) defs) =
    Some (map (map_def (subst values' k) (subst values' q)) defs').
Proof.
  intros hall. apply translate_list_map.
  induction hall as [|[na ty body r s] defs [ht hb] hall ih]; constructor; auto.
  intros d' hd. unfold translate_def in *.
  cbn [map_def dtype dbody dname dsort rarg] in *.
  destruct (translate ty) eqn:ety, (translate body) eqn:eb; try discriminate.
  injection hd as <-. cbn [map_def dtype dbody dname dsort rarg].
  now rewrite (ht k _ ety), (hb q _ eb).
Qed.

Local Ltac solve_subst_children :=
  repeat match goal with
    | e : (translate ?t = Some ?t'), ih : subst_compatible ?t |-
        context [translate (subst values ?k ?t)] =>
      rewrite (ih k t' e)
    | e : translate_list translate ?xs = Some ?ys, ih : All ?P ?xs |-
        context [translate_list translate (map (subst values ?k) ?xs)] =>
      rewrite (translate_subst_list xs k ys ih e)
    end.

Local Lemma translate_subst_predicate p p' k :
  tCasePredProp subst_compatible subst_compatible p ->
  translate_predicate translate p = Some p' ->
  translate_predicate translate (map_predicate_k id (subst values) k p) =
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
  | e : translate_context translate ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rewrite (translate_list_length (translate_decl translate) _ _ e)
  end.
  reflexivity.
Qed.

Local Lemma translate_subst_branches branches branches' k :
  tCaseBrsProp subst_compatible branches ->
  translate_branches translate branches = Some branches' ->
  translate_branches translate (map_branches_k (subst values) id k branches) =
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
  | e : translate_context translate ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rewrite (translate_list_length (translate_decl translate) _ _ e)
  end.
  reflexivity.
Qed.

Lemma translate_term_subst t :
  forall k out, translate t = Some out -> translate (subst values k t) = Some (subst values' k out).
Proof.
  apply (term_forall_list_ind (fun t => subst_compatible t));
    intros; unfold subst_compatible in |- *; intros k out translated;
    cbn [subst translate_term] in translated |- *;
    try solve [injection translated as <-; reflexivity].
  all: try solve
    [invert_translation translated; injection translated as <-;
     cbn [subst translate_term]; solve_subst_children; reflexivity].
  all: try solve
    [invert_translation translated;
     match goal with
     | h : translate_mfixpoint translate ?defs = Some ?defs',
       ih : tFixProp ?P ?Q ?defs |- _ =>
         pose proof (translate_list_length _ _ _ h) as hlen;
         rewrite (translate_subst_defs _ _ _ _ ih h);
         try (unfold raw_tFix_subst, subst_mfixpoint in compile_subst;
              rewrite hlen; exact (compile_subst _ _ _ _ _ _ hvalues translated));
         injection translated as <-; cbn [subst]; now rewrite hlen
     end].
  - injection translated as <-. cbn [subst].
    destruct (k <=? n)%nat; [|reflexivity].
    destruct (nth_error values (n - k)) as [t0|] eqn:hv.
    + destruct (translate_list_nth_error _ _ _ _ _ hvalues hv) as [t' [ht' htr]].
      rewrite ht'. now apply translate_term_lift.
    + assert (hn : nth_error values' (n - k) = None).
      { apply nth_error_None in hv. apply nth_error_None.
        now rewrite <- (translate_list_length _ _ _ hvalues). }
      rewrite hn, (translate_list_length _ _ _ hvalues). reflexivity.
  - invert_translation translated. injection translated as <-.
    cbn [subst].
    match goal with
    | ep : translate_predicate translate p = Some ?p',
      eb : translate_branches translate l = Some ?l' |- _ =>
        rewrite (translate_subst_predicate _ _ _ X ep),
          (translate_subst_branches _ _ _ X0 eb)
    end.
    solve_subst_children. reflexivity.
  - destruct p as [tag []]; try (injection translated as <-; reflexivity).
    destruct a as [level default ty elements].
    cbn in translated |- *.
    unfold RecursionSyntax.obind in translated |- *.
    unfold option_map in translated.
    change (map_option_out (map translate elements)) with (translate_list translate elements) in translated.
    destruct X as [hd [ht hv]]. cbn in hd, ht, hv.
    destruct (translate default) eqn:ed, (translate ty) eqn:et, (translate_list translate elements) eqn:ev;
      try discriminate.
    injection translated as <-.
    cbn.
    change (map_option_out (map translate (map (subst values k) elements)))
      with (translate_list translate (map (subst values k) elements)).
    solve_subst_children. reflexivity.
Qed.
End Substitution.

Section UniverseInstance.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ).

Local Definition instance_compatible t :=
  (forall u out, translate t = Some out -> translate (subst_instance_constr u t) = Some (subst_instance_constr u out)).

Local Lemma translate_instance_list xs u ys :
  All instance_compatible xs ->
  translate_list translate xs = Some ys ->
  translate_list translate (map (subst_instance_constr u) xs) = Some (map (subst_instance_constr u) ys).
Proof.
  intros hall. apply translate_list_map.
  induction hall; constructor; auto.
Qed.

Local Lemma translate_instance_defs defs defs' u :
  tFixProp instance_compatible instance_compatible defs ->
  translate_mfixpoint translate defs = Some defs' ->
  translate_mfixpoint translate (map (map_def_su (subst_instance_sort u) (subst_instance_constr u) (subst_instance_constr u)) defs) =
    Some (map (map_def_su (subst_instance_sort u) (subst_instance_constr u) (subst_instance_constr u)) defs').
Proof.
  intros hall. apply translate_list_map.
  induction hall as [|[na ty body r s] defs [ht hb] hall ih]; constructor; auto.
  intros d' hd. unfold translate_def in *.
  cbn [map_def_su dtype dbody dname dsort rarg] in *.
  destruct (translate ty) eqn:ety, (translate body) eqn:eb; try discriminate.
  injection hd as <-. cbn [map_def_su dtype dbody dname dsort rarg].
  now rewrite (ht u _ ety), (hb u _ eb).
Qed.

Local Ltac solve_instance_children :=
  repeat match goal with
    | e : (translate ?t = Some ?t'), ih : instance_compatible ?t |-
        context [translate (subst_instance_constr ?u ?t)] =>
      rewrite (ih u t' e)
    | e : translate_list translate ?xs = Some ?ys, ih : All ?P ?xs |-
        context [translate_list translate (map (subst_instance_constr ?u) ?xs)] =>
      rewrite (translate_instance_list xs u ys ih e)
    end.

Local Lemma translate_instance_predicate p p' u :
  tCasePredProp instance_compatible instance_compatible p ->
  translate_predicate translate p = Some p' ->
  translate_predicate translate (map_predicate (subst_instance_instance u) (subst_instance_sort u) (subst_instance_constr u) (subst_instance_constr u) id p) =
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
  translate_branches translate branches = Some branches' ->
  translate_branches translate (map (map_branch (subst_instance_constr u) id) branches) =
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

Lemma translate_term_subst_instance (compile_instance : compile_tFix_instance translate_tFix Σ) t :
  forall u out, translate t = Some out -> translate (subst_instance_constr u t) = Some (subst_instance_constr u out).
Proof.
  apply (term_forall_list_ind (fun t => instance_compatible t));
    intros; unfold instance_compatible in |- *; intros u' out translated;
    cbn [subst_instance_constr translate_term] in translated |- *;
    try solve [injection translated as <-; reflexivity].
  all: try solve
    [invert_translation translated; injection translated as <-;
     cbn [subst_instance_constr translate_term]; solve_instance_children; reflexivity].
  all: try solve
    [invert_translation translated;
     match goal with
     | h : translate_mfixpoint translate ?defs = Some ?defs',
       ih : tFixProp ?P ?Q ?defs |- _ =>
         rewrite (translate_instance_defs _ _ _ ih h);
         try (unfold compile_tFix_instance, instance_mfixpoint in compile_instance;
              exact (compile_instance _ _ _ _ translated));
         injection translated as <-; reflexivity
     end].
  - invert_translation translated. injection translated as <-.
    cbn [subst_instance_constr].
    match goal with
    | ep : translate_predicate translate p = Some ?p',
      eb : translate_branches translate l = Some ?l' |- _ =>
        rewrite (translate_instance_predicate _ _ _ X ep),
          (translate_instance_branches _ _ _ X0 eb)
    end.
    solve_instance_children. reflexivity.
  - destruct p as [tag []]; try (injection translated as <-; reflexivity).
    destruct a as [level default ty values].
    cbn in translated |- *.
    unfold RecursionSyntax.obind in translated |- *.
    unfold option_map in translated.
    change (map_option_out (map translate values)) with (translate_list translate values) in translated.
    destruct X as [hd [ht hv]]. cbn in hd, ht, hv.
    destruct (translate default) eqn:ed, (translate ty) eqn:et, (translate_list translate values) eqn:ev;
      try discriminate.
    injection translated as <-.
    cbn.
    change (map_option_out (map translate (map (subst_instance_constr u') values)))
      with (translate_list translate (map (subst_instance_constr u') values)).
    solve_instance_children. reflexivity.
Qed.
End UniverseInstance.

Definition signatures_lift translate_tFix Σ (mfix : mfixpoint) :=
  All (fun d => lift_compatible translate_tFix Σ d.(dtype)) mfix.

Lemma translate_fix_context translate_tFix Σ defs defs' :
  signatures_lift translate_tFix Σ defs ->
  let translate := translate_term translate_tFix Σ in
  translate_mfixpoint translate defs = Some defs' ->
  translate_context translate (fix_context defs) = Some (fix_context defs').
Proof.
  intros lift_ok. cbv zeta. intros h.
  unfold translate_mfixpoint in h. apply translate_list_as_All2 in h.
  unfold translate_context, fix_context, mapi. apply translate_list_as_All2, All2_rev.
  set (to_decl := fun i (d : def sort term) => vass d.(dname) d.(dsort) (lift0 i d.(dtype))).
  change (All2 (fun x y => translate_decl (translate_term translate_tFix Σ) x = Some y)
    (mapi_rec to_decl defs 0) (mapi_rec to_decl defs' 0)).
  generalize 0. intros j.
  induction h in j, lift_ok |- *; cbn [mapi_rec]; constructor.
  2: { inversion lift_ok; subst. now apply IHh. }
  inversion lift_ok as [|? ? head tail]; subst.
  destruct (translate_def_inv _ _ _ r) as [hty [_ [hna [hds _]]]].
  unfold to_decl, translate_decl, translate_optional. cbn.
  rewrite (head _ _ _ hty), hna, hds.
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

Lemma translate_subst_telescope translate_tFix Σ values values' k Δ Δ' :
  raw_tFix_lift translate_tFix Σ ->
  raw_tFix_subst translate_tFix Σ ->
  let translate := translate_term translate_tFix Σ in
  translate_list translate values = Some values' ->
  translate_context translate Δ = Some Δ' ->
  translate_context translate (subst_telescope values k Δ) =
    Some (subst_telescope values' k Δ').
Proof.
  intros lift_ok subst_ok. cbv zeta. intros hvals hΔ.
  unfold subst_telescope.
  eapply translate_context_map_k; [|exact hΔ].
  intros. eapply translate_term_subst; eassumption.
Qed.

Lemma translate_subst_instance_context translate_tFix Σ u Δ Δ' :
  compile_tFix_instance translate_tFix Σ ->
  let translate := translate_term translate_tFix Σ in
  translate_context translate Δ = Some Δ' ->
  translate_context translate (subst_instance u Δ) = Some (subst_instance u Δ').
Proof.
  intros inst_ok. cbv zeta. intros hctx.
  apply translate_list_as_All2 in hctx.
  change (translate_context (translate_term translate_tFix Σ)
    (map (map_decl_su (subst_instance_sort u) (subst_instance_constr u)) Δ) =
    Some (map (map_decl_su (subst_instance_sort u) (subst_instance_constr u)) Δ')).
  apply translate_list_as_All2.
  induction hctx; cbn [map]; constructor; auto.
  apply translate_decl_map; [|exact r].
  intros t t' e. exact (translate_term_subst_instance _ _ inst_ok t u t' e).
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
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ).
Context (lift_ok : raw_tFix_lift translate_tFix Σ)
  (subst_ok : raw_tFix_subst translate_tFix Σ).

Lemma translate_extended_subst Γ Γ' n :
  translate_context translate Γ = Some Γ' ->
  translate_list translate (extended_subst Γ n) = Some (extended_subst Γ' n).
Proof.
  intros h. apply translate_list_as_All2 in h.
  induction h in n |- *; [reflexivity|].
  destruct x as [na [b|] A s]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (translate A); try discriminate.
  - destruct (translate b) as [b'|] eqn:eb; try discriminate. injection r as <-.
    change (translate_list translate
      (subst0 (extended_subst l n)
        (lift (context_assumptions l + n) #|extended_subst l n| b) :: extended_subst l n) =
      Some (subst0 (extended_subst l' n)
        (lift (context_assumptions l' + n) #|extended_subst l' n| b') :: extended_subst l' n)).
    apply translate_list_as_All2. constructor.
    + eapply translate_term_subst; try eassumption; [apply IHh|].
      assert (ea : context_assumptions l = context_assumptions l').
      { apply (translate_context_assumptions translate), translate_list_as_All2. exact h. }
      pose proof (All2_length h) as el.
      rewrite !extended_subst_length, ea, el.
      now apply translate_term_lift.
    + apply translate_list_as_All2, IHh.
  - injection r as <-. cbn [extended_subst decl_body].
    apply translate_list_as_All2. constructor; [reflexivity|].
    apply translate_list_as_All2, IHh.
Qed.

Lemma translate_expand_lets_k Γ Γ' t t' k :
  translate_context translate Γ = Some Γ' -> translate t = Some t' ->
  translate (expand_lets_k Γ k t) = Some (expand_lets_k Γ' k t').
Proof.
  intros hΓ ht. unfold expand_lets_k.
  eapply translate_term_subst; try eassumption.
  - now apply translate_extended_subst.
  - rewrite (translate_context_assumptions _ _ _ hΓ), (translate_list_length _ _ _ hΓ).
    now apply translate_term_lift.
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

Lemma translate_lift_context translate_tFix Σ n k Γ Γ' :
  raw_tFix_lift translate_tFix Σ ->
  let translate := translate_term translate_tFix Σ in
  translate_context translate Γ = Some Γ' ->
  translate_context translate (lift_context n k Γ) = Some (lift_context n k Γ').
Proof.
  intros lift_ok. cbv zeta. intros h.
  unfold lift_context. apply translate_context_fold_k; [|exact h].
  intros depth t t' e. exact (translate_term_lift _ _ lift_ok t n (depth + k) t' e).
Qed.

Lemma translate_subst_context translate_tFix Σ values values' k Γ Γ' :
  raw_tFix_lift translate_tFix Σ ->
  raw_tFix_subst translate_tFix Σ ->
  let translate := translate_term translate_tFix Σ in
  translate_list translate values = Some values' ->
  translate_context translate Γ = Some Γ' ->
  translate_context translate (subst_context values k Γ) = Some (subst_context values' k Γ').
Proof.
  intros lift_ok subst_ok. cbv zeta. intros he h.
  unfold subst_context. apply translate_context_fold_k; [|exact h].
  intros. eapply translate_term_subst; eassumption.
Qed.

Section MatchContexts.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ).
Context (lift_ok : raw_tFix_lift translate_tFix Σ)
  (subst_ok : raw_tFix_subst translate_tFix Σ).

Lemma translate_expand_lets_ctx Γ Γ' Δ Δ' k :
  translate_context translate Γ = Some Γ' ->
  translate_context translate Δ = Some Δ' ->
  translate_context translate (expand_lets_k_ctx Γ k Δ) =
    Some (expand_lets_k_ctx Γ' k Δ').
Proof.
  intros hΓ hΔ. unfold expand_lets_k_ctx.
  apply translate_subst_context; auto.
  - now apply translate_extended_subst.
  - rewrite (translate_context_assumptions _ _ _ hΓ), (translate_list_length _ _ _ hΓ).
    now apply translate_lift_context.
Qed.

Lemma translate_smash_context Γ Γ' Δ Δ' :
  translate_context translate Γ = Some Γ' -> translate_context translate Δ = Some Δ' ->
  translate_context translate (smash_context Γ Δ) = Some (smash_context Γ' Δ').
Proof.
  intros hΓ hΔ. apply translate_list_as_All2 in hΔ.
  induction hΔ in Γ, Γ', hΓ |- *; [exact hΓ|].
  destruct x as [na [b|] A s]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (translate A) as [A'|] eqn:eA; try discriminate.
  - destruct (translate b) as [b'|] eqn:eb; try discriminate. injection r as <-.
    cbn [smash_context]. apply IHhΔ.
    apply translate_subst_context; auto.
    unfold translate_list. cbn [map map_option_out]. now rewrite eb.
  - injection r as <-. cbn [smash_context]. apply IHhΔ.
    apply translate_list_app; [exact hΓ|].
    unfold translate_list. cbn [map map_option_out].
    unfold translate_decl, translate_optional. cbn. now rewrite eA.
Qed.

Lemma translate_inst_case_context (inst_ok : compile_tFix_instance translate_tFix Σ)
    params params' u Γ Γ' :
  translate_list translate params = Some params' -> translate_context translate Γ = Some Γ' ->
  translate_context translate (inst_case_context params u Γ) =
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
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ).
Context (lift_ok : raw_tFix_lift translate_tFix Σ)
  (subst_ok : raw_tFix_subst translate_tFix Σ).

Lemma translate_it_mkProd_or_LetIn Γ Γ' s T T' :
  translate_context translate Γ = Some Γ' -> translate T = Some T' ->
  translate (it_mkProd_or_LetIn Γ s T) = Some (it_mkProd_or_LetIn Γ' s T').
Proof.
  intros hctx hT. apply translate_list_as_All2 in hctx.
  unfold it_mkProd_or_LetIn.
  induction hctx in s, T, T', hT |- *; cbn [fold_left fst snd]; auto.
  destruct x as [na [b|] A ds]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (translate A) eqn:eA; try discriminate;
    try (destruct (translate b) eqn:eb; try discriminate);
    injection r as <-; apply IHhctx;
    cbn [mkProd_or_LetIn decl_body decl_name decl_sort decl_type translate_term];
    now rewrite eA, hT, ?eb.
Qed.

Lemma translate_it_mkLambda_or_LetIn Γ Γ' s T T' t t' :
  translate_context translate Γ = Some Γ' -> translate T = Some T' -> translate t = Some t' ->
  translate (it_mkLambda_or_LetIn Γ T s t) = Some (it_mkLambda_or_LetIn Γ' T' s t').
Proof.
  intros hctx hT ht. apply translate_list_as_All2 in hctx.
  unfold it_mkLambda_or_LetIn.
  induction hctx in s, T, T', t, t', hT, ht |- *; cbn [fold_left fst snd]; auto.
  destruct x as [na [b|] A ds]; unfold translate_decl, translate_optional in r;
    cbn in r; destruct (translate A) eqn:eA; try discriminate;
    try (destruct (translate b) eqn:eb; try discriminate);
    injection r as <-;
    cbn [mkLambda_or_LetIn type_of_lambda_or_LetIn decl_body decl_name decl_sort decl_type fst snd].
  - apply IHhctx.
    + eapply translate_term_subst; try eassumption.
      unfold translate_list. cbn [map map_option_out]. now rewrite eb.
    + cbn [translate_term]. now rewrite eb, eA, ht, hT.
  - apply IHhctx.
    + cbn [translate_term]. now rewrite eA, hT.
    + cbn [translate_term]. now rewrite eA, hT, ht.
Qed.

Lemma translate_app_spine_tel Δ Δ' s T T' subs subs' args args' :
  translate_context translate Δ = Some Δ' -> translate T = Some T' ->
  translate_list translate subs = Some subs' -> translate_list translate args = Some args' ->
  translate_spine translate (app_spine_tel Δ s T subs args) =
    Some (app_spine_tel Δ' s T' subs' args').
Proof.
  intros hctx hT hsubs hargs. apply translate_list_as_All2 in hctx.
  induction hctx in subs, subs', args, args', hsubs, hargs |- *.
  - reflexivity.
  - destruct x as [na [b|] A ds]; unfold translate_decl, translate_optional in r;
      cbn in r; destruct (translate A) as [A'|] eqn:eA; try discriminate.
    + destruct (translate b) as [b'|] eqn:eb; try discriminate. injection r as <-.
      cbn [app_spine_tel decl_body]. apply IHhctx; [|exact hargs].
      apply translate_list_as_All2. constructor.
      * eapply translate_term_subst; eassumption.
      * now apply translate_list_as_All2.
    + injection r as <-.
      destruct args as [|a args]; [now destruct args'|].
      destruct args' as [|a' args']; unfold translate_list in hargs;
        cbn [map map_option_out] in hargs.
      { destruct (translate a), (map_option_out (map translate args)); discriminate. }
      destruct (translate a) as [av|] eqn:ea, (map_option_out (map translate args)) eqn:eargs;
        try discriminate. injection hargs as <- <-.
      cbn [app_spine_tel decl_body decl_name decl_sort decl_type].
      apply translate_list_as_All2. constructor.
      * unfold translate_annot. cbn [aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
        assert (esort : it_sort_of_prod (List.rev l) s = it_sort_of_prod (List.rev l') s).
        { apply (translate_it_sort_of_prod translate). apply translate_context_rev, translate_list_as_All2. exact hctx. }
        assert (edom : translate (subst0 subs A) = Some (subst0 subs' A')).
        { eapply translate_term_subst; eassumption. }
        assert (ecod : translate (subst subs 1 (it_mkProd_or_LetIn (List.rev l) s T)) =
            Some (subst subs' 1 (it_mkProd_or_LetIn (List.rev l') s T'))).
        { eapply translate_term_subst; try eassumption.
          apply translate_it_mkProd_or_LetIn; [|exact hT].
          apply translate_context_rev, translate_list_as_All2. exact hctx. }
        now rewrite edom, ecod, ea, esort.
      * apply translate_list_as_All2, IHhctx; [|exact eargs].
        apply translate_list_as_All2. constructor; [exact ea|].
        now apply translate_list_as_All2.
Qed.

Lemma translate_app_spine Δ Δ' s T T' args args' :
  translate_context translate Δ = Some Δ' -> translate T = Some T' ->
  translate_list translate args = Some args' ->
  translate_spine translate (app_spine Δ s T args) = Some (app_spine Δ' s T' args').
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

Lemma translate_term_preserves_result translate_tFix Σ Σ' t t' :
  (forall defs i compiled, translate_tFix Σ defs i = Some compiled ->
    translate_tFix Σ' defs i = Some compiled) ->
  translate_term translate_tFix Σ t = Some t' ->
  translate_term translate_tFix Σ' t = Some t'.
Proof.
  intros hcompile. revert t'.
  set (f_prefix := translate_term translate_tFix Σ).
  set (f_ambient := translate_term translate_tFix Σ').
  change (preserves_result f_prefix f_ambient t).
  apply (term_forall_list_ind (preserves_result f_prefix f_ambient)).
  all: intros; try unfold preserves_result;
    cbn [f_prefix f_ambient translate_term] in *; fold f_prefix f_ambient; try fold f_prefix in H.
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

Lemma translate_environment_declarations translate_tFix Σ Σ' :
  compile_tFix_prefix_coherent translate_tFix ->
  translate_environment (translate_term translate_tFix) Σ = Some Σ' ->
  NoDup (map fst Σ'.1.(declarations)) ->
  translated_declarations (translate_term translate_tFix) Σ Σ'.
Proof.
  intros coherent henvironment hnames.
  destruct Σ as [[univs source retro] ambient_univs].
  unfold translate_environment, translate_global_env in henvironment.
  cbn [fst snd universes retroknowledge declarations] in henvironment.
  destruct (translate_global_declarations (translate_term translate_tFix) univs retro source)
    as [target|] eqn:et; try discriminate.
  injection henvironment as <-. constructor; try reflexivity.
  intros kn decl hlookup.
  unfold lookup_env in hlookup |- *. cbn [fst declarations] in hlookup |- *.
  destruct (translate_global_declarations_lookup _ _ _ _ _ _ _ et hlookup)
    as [newer [older [decl' [hext [hdecl' hprefix]]]]].
  exists decl'. split; [exact hdecl'|].
  eapply translate_global_decl_preserves_result; [|exact hprefix].
  intros t t' ht. eapply translate_term_preserves_result; [|exact ht].
  rewrite hext.
  change (forall defs index compiled,
    translate_tFix (mk_global_env univs older retro, declaration_universes decl) defs index = Some compiled ->
    translate_tFix (mk_global_env univs (newer ++ ([(kn, decl')] ++ older)) retro, ambient_univs)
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

(** Typed stability. The bound lets an encoder invoke this result on strict
    subterms while proving its own lift equation. *)
Import RecursionSyntax.
Set Default Goal Selector "!".
Module TypedTermLift.
Import ssreflect ssrbool.

Fixpoint compilation_term_size t : nat :=
  match t with
  | tRel i => 1
  | tEvar ev args => S (list_size compilation_term_size args)
  | tUp _ _ A => S (compilation_term_size A)
  | tUpA T _ f => S (compilation_term_size T + compilation_term_size f)
  | tLambda na _ _ T C M => S (compilation_term_size T + compilation_term_size C + compilation_term_size M)
  | tApp _ _ _ A B u v => S (compilation_term_size A + compilation_term_size B + compilation_term_size u + compilation_term_size v)
  | tProd na _ _ A B => S (compilation_term_size A + compilation_term_size B)
  | tLetIn na _ b t b' T => S (compilation_term_size b + compilation_term_size t + compilation_term_size b' + compilation_term_size T)
  | tCase ind p c brs => S (predicate_size compilation_term_size p +
    compilation_term_size c + list_size (branch_size compilation_term_size) brs)
  | tInd _ _ args => S (list_size compilation_term_size args)
  | tConstruct _ _ _ args => S (list_size compilation_term_size args)
  | tProj p _ pars _ c => S (list_size compilation_term_size pars + compilation_term_size c)
  | tFix mfix idx => S (mfixpoint_size compilation_term_size mfix)
  | tCoFix mfix idx => S (mfixpoint_size compilation_term_size mfix)
  | tStr _ _ expansion => S (compilation_term_size expansion)
  | tPrim p => S (prim_size compilation_term_size p)
  | _ => 1
  end.

Section TypedLift.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext) (bound : nat).
Local Abbreviation translate := (translate_term translate_tFix Σ').

Definition compile_typed_fixpoint_lift_below (Σ : global_env_ext) : Type :=
  forall Γ defs defs' focus compiled n k,
    compilation_term_size (tFix defs focus) < bound ->
    @typed_fixpoint_block cf gc Σ Γ defs ->
    translate_mfixpoint translate defs = Some defs' ->
    translate_tFix Σ' defs' focus = Some compiled ->
    translate_tFix Σ' (lift_mfixpoint n k defs') focus = Some (lift n k compiled).

Local Definition lift_compatible t :=
  forall n k out, translate t = Some out -> translate (lift n k t) = Some (lift n k out).

Local Definition typed_lift_compatible Σ t :=
  compilation_term_size t < bound -> compile_typed_fixpoint_lift_below Σ -> lift_compatible t.

Local Lemma all_lift_compatible Σ xs :
  list_size compilation_term_size xs <= bound ->
  All (typed_lift_compatible Σ) xs ->
  compile_typed_fixpoint_lift_below Σ ->
  All lift_compatible xs.
Proof.
  intros bound_xs ih compile_lift.
  induction ih as [|a xs ha hs ih]; constructor.
  - apply ha; [cbn [list_size] in bound_xs; lia|exact compile_lift].
  - apply ih. cbn [list_size] in bound_xs. lia.
Qed.

Local Ltac typed_lift_children :=
  repeat match goal with
    | e : (translate ?t = Some ?t'), ih : lift_compatible ?t |-
        context [translate (lift ?n ?k ?t)] =>
      rw (ih n k t' e)
    | e : translate_list translate ?xs = Some ?ys, ih : All lift_compatible ?xs |-
        context [translate_list translate (map (lift ?n ?k) ?xs)] =>
      rw (translate_lift_list translate_tFix Σ' xs n k ys ih e)
    | e : (translate ?t = Some ?t'), ih : typed_lift_compatible ?Σ ?t,
      compile_lift : compile_typed_fixpoint_lift_below ?Σ |-
        context [translate (lift ?n ?k ?t)] =>
      rw (ih ltac:(cbn [compilation_term_size] in *; lia) compile_lift n k t' e)
    | e : translate_list translate ?xs = Some ?ys, ih : All (typed_lift_compatible ?Σ) ?xs,
      compile_lift : compile_typed_fixpoint_lift_below ?Σ |-
        context [translate_list translate (map (lift ?n ?k) ?xs)] =>
      rw (translate_lift_list translate_tFix Σ' xs n k ys
        (all_lift_compatible Σ xs ltac:(cbn [compilation_term_size] in *; lia) ih compile_lift) e)
    end.

Local Ltac unpack_translation h :=
  repeat lazymatch type of h with
    | (let* x := ?u in _) = Some _ =>
        let e := fresh "e" in destruct u eqn:e; cbv beta iota in h; try discriminate
    | option_map _ ?u = Some _ =>
        let e := fresh "e" in destruct u eqn:e; cbn [option_map] in h; try discriminate
    end.

Local Lemma ctx_inst_typed_lift Σ Γ args Δ :
  ctx_inst (Prop_conj typing (fun Σ _ t _ => typed_lift_compatible Σ t) Σ) Γ args Δ ->
  All (typed_lift_compatible Σ) args.
Proof.
  intro h; induction h as [|na s t i args Δ [typed ih] inst tail|na s b t args Δ inst tail].
  - constructor.
  - now constructor.
  - exact tail.
Qed.

Local Lemma translate_lift_predicate_bodies p p' n k :
  (All lift_compatible p.(pparams) × All lift_compatible p.(pindices) × lift_compatible p.(preturn)) ->
  translate_predicate translate p = Some p' ->
  translate_predicate translate (map_predicate_k id (lift n) k p) =
    Some (map_predicate_k id (lift n) k p').
Proof.
  destruct p as [params indices sort univ ctx ret].
  intros [hp [hi hr]] h.
  unfold translate_predicate in h |- *.
  cbn [map_predicate_k pparams pindices pcontext preturn psort puinst] in *.
  unpack_translation h. injection h as <-.
  cbn [map_predicate_k pcontext pparams pindices preturn psort puinst].
  typed_lift_children.
  match goal with
  | e : translate_context translate ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rw (translate_list_length (translate_decl translate) _ _ e)
  end.
  reflexivity.
Qed.

Local Lemma translate_lift_branch_bodies branches branches' n k :
  All (fun br => lift_compatible br.(bbody)) branches ->
  translate_branches translate branches = Some branches' ->
  translate_branches translate (map_branches_k (lift n) id k branches) =
    Some (map_branches_k (lift n) id k branches').
Proof.
  intros hall. unfold translate_branches, map_branches_k.
  apply translate_list_map.
  induction hall as [|[ctx body] bs hb hall ih]; constructor; auto.
  intros b' h. unfold translate_branch, map_branch_k in h |- *.
  cbn [bcontext bbody id] in *.
  unpack_translation h. injection h as <-.
  cbn [bcontext bbody].
  typed_lift_children.
  match goal with
  | e : translate_context translate ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rw (translate_list_length (translate_decl translate) _ _ e)
  end.
  reflexivity.
Qed.

Lemma translate_typed_term_lift_below :
  forall Σ, wf Σ.1 -> forall Γ t T, @typing cf gc Σ Γ t T -> typed_lift_compatible Σ t.
Proof.
  apply (typing_ind_env
    (fun Σ _ t _ => typed_lift_compatible Σ t)
    (fun Σ _ => lift_wf_term (typed_lift_compatible Σ))
    (fun _ _ => unit)).
  1: { intros Σ wfΣ Γ [tm ty su rel] [tm_ih [s [[ty_ty ty_ih] _]]].
    cbn [lift_wf_term j_term j_typ]. split; [|exact ty_ih].
    destruct tm as [tm|]; [exact tm_ih.2|exact tt]. }
  1: intros; exact tt.
  all: repeat lazymatch goal with |- typed_lift_compatible _ _ => idtac | |- forall _, _ => intro | |- let _ := _ in _ => intro end.
  all: repeat match goal with
    | h : lift_wf_term _ _ |- _ => destruct h as [term_ih type_ih]; cbn [j_term j_typ option_default] in term_ih, type_ih
    | h : PCUICTyping.ctx_inst _ _ _ _ |- _ =>
        apply ctx_inst_typed_lift in h
    end.
  all: try solve [contradiction].
  all: try assumption.
  all: unfold typed_lift_compatible, lift_compatible at 1.
  all: intros small compile_lift amount cutoff out translated.
  all: cbn [lift translate_term] in translated |- *.
  all: try solve [injection translated as <-; reflexivity].
  all: try solve [
    unpack_translation translated; injection translated as <-; cbn [lift];
    typed_lift_children; reflexivity].
  - rw -H11 in X2.
    change (S (predicate_size compilation_term_size p + compilation_term_size c + list_size (branch_size compilation_term_size) brs) < bound) in small.
    destruct (All_app X2) as [params indices_ih].
    have raw_branches : All (fun br => typed_lift_compatible Σ br.(bbody)) brs.
    { eapply All2i_All_right; [exact X4|]. intros i ctor br [_ [_ [[_ ih] _]]]. exact ih. }
    have branches : All (fun br => lift_compatible br.(bbody)) brs.
    { apply In_All. intros br member.
      destruct (In_nth_error _ _ member) as [i at_i].
      pose proof (nth_error_all at_i raw_branches) as ih.
      pose proof (nth_error_size (branch_size compilation_term_size) at_i) as measure.
      unfold branch_size at 1 in measure. apply ih; [lia|exact compile_lift]. }
    have predicate :
      All lift_compatible p.(pparams) × All lift_compatible p.(pindices) × lift_compatible p.(preturn).
    { split; [|split].
      - eapply (all_lift_compatible Σ p.(pparams)); [|exact params|exact compile_lift]. unfold predicate_size in small. lia.
      - eapply (all_lift_compatible Σ p.(pindices)); [|exact indices_ih|exact compile_lift]. unfold predicate_size in small. lia.
      - apply H3; [unfold predicate_size in small; lia|exact compile_lift]. }
    unpack_translation translated. injection translated as <-. cbn [lift].
    match goal with
    | ep : translate_predicate translate p = Some ?p',
      eb : translate_branches translate brs = Some ?brs' |- _ =>
      rw (translate_lift_predicate_bodies _ _ _ _ predicate ep)
         (translate_lift_branch_bodies _ _ _ _ branches eb)
    end.
    typed_lift_children. reflexivity.
  - destruct (translate_mfixpoint translate mfix) as [defs'|] eqn:members;
      cbn [bind] in translated; [|discriminate].
    have compatible : tFixProp lift_compatible lift_compatible mfix.
    { apply In_All. intros d member.
      destruct (In_nth_error _ _ member) as [i at_i].
      destruct (nth_error_all at_i X0) as [_ hty].
      destruct (nth_error_all at_i X2) as [hb _].
      change (typed_lift_compatible Σ d.(dtype)) in hty.
      change (typed_lift_compatible Σ d.(dbody)) in hb.
      pose proof (nth_error_size (def_size compilation_term_size) at_i) as measure.
      change (S (mfixpoint_size compilation_term_size mfix) < bound) in small.
      unfold mfixpoint_size in small. unfold def_size at 1 in measure.
      split; [apply hty|apply hb]; try lia; exact compile_lift. }
    rw (translate_lift_defs translate_tFix Σ' _ _ _ _ _
      compatible members).
    cbn [bind].
    have block : @typed_fixpoint_block cf gc Σ Γ mfix.
    { constructor; [exact wfΓ|exact H|now apply All_def_type_c_of|
        now apply All_def_body_c_of|exact H2]. }
    have lifted := compile_lift Γ mfix defs' n out amount cutoff small block members translated.
    unfold lift_mfixpoint in lifted.
    unfold translate_mfixpoint in members.
    rw -(translate_list_length _ _ _ members) in lifted.
    exact lifted.
  - destruct (translate_mfixpoint translate mfix) as [defs'|] eqn:members;
      cbn [bind] in translated; [|discriminate].
    have compatible : tFixProp lift_compatible lift_compatible mfix.
    { apply In_All. intros d member.
      destruct (In_nth_error _ _ member) as [i at_i].
      destruct (nth_error_all at_i X0) as [_ hty].
      destruct (nth_error_all at_i X2) as [hb _].
      change (typed_lift_compatible Σ d.(dtype)) in hty.
      change (typed_lift_compatible Σ d.(dbody)) in hb.
      pose proof (nth_error_size (def_size compilation_term_size) at_i) as measure.
      change (S (mfixpoint_size compilation_term_size mfix) < bound) in small.
      unfold mfixpoint_size in small. unfold def_size at 1 in measure.
      split; [apply hty|apply hb]; try lia; exact compile_lift. }
    rw (translate_lift_defs translate_tFix Σ' _ _ _ _ _
      compatible members).
    injection translated as <-. cbn [lift].
    now rw (translate_list_length _ _ _ members).
  - destruct p as [tag []]; try (injection translated as <-; reflexivity).
    destruct a as [level default ty values].
    match goal with
    | hyp : primitive_typing_hyps _ _ _ _ |- _ =>
      inversion hyp; subst; clear hyp
    end.
    cbn [array_type array_default array_value] in *.
    cbn in translated |- *.
    unfold RecursionSyntax.obind in translated |- *.
    unfold option_map in translated.
    change (map_option_out (map translate values)) with (translate_list translate values) in translated.
    destruct (translate default) eqn:ed, (translate ty) eqn:et,
      (translate_list translate values) eqn:ev; try discriminate.
    injection translated as <-.
    cbn.
    change (map_option_out (map translate (map (lift amount cutoff) values)))
      with (translate_list translate (map (lift amount cutoff) values)).
    change (S (compilation_term_size default + compilation_term_size ty + list_size compilation_term_size values) < bound) in small.
    change (All (typed_lift_compatible Σ) values) in hvalue.
    typed_lift_children. reflexivity.
  - change ((let* ty' := translate (tProd na sA sB A B) in
        option_map (tUpA ty' s') (translate f)) = Some out) in translated.
    change ((let* ty' := translate (lift amount cutoff (tProd na sA sB A B)) in
        option_map (tUpA ty' s') (translate (lift amount cutoff f))) = Some (lift amount cutoff out)).
    unpack_translation translated. injection translated as <-. cbn [lift].
    match goal with
    | ih : typed_lift_compatible Σ (tProd na sA sB A B),
      arity_at : translate (tProd na sA sB A B) = Some ?arity' |- _ =>
        have arity_lifted := ih ltac:(cbn [compilation_term_size] in *; lia)
          compile_lift amount cutoff arity' arity_at;
        cbn [lift] in arity_lifted; rw arity_lifted
    end.
    typed_lift_children. reflexivity.
Qed.
End TypedLift.

End TypedTermLift.

Section TypedStability.
Import ssreflect ssrbool.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').

Lemma translate_typed_term_lift Σ Γ t T :
  @wf pc cf gc Σ.1 ->
  @FixpointCompilationIsStableUnderLift cf gc translate_tFix Σ Σ' ->
  @typing cf gc Σ Γ t T ->
  forall n k t', translate t = Some t' ->
    translate (lift n k t) = Some (lift n k t').
Proof.
  intros wfΣ stable typed.
  refine (@TypedTermLift.translate_typed_term_lift_below pc cf gc translate_tFix Σ'
    (S (TypedTermLift.compilation_term_size t)) Σ wfΣ Γ t T typed
    (Nat.lt_succ_diag_r _) _).
  intros Δ mfix translated_mfix focus out n k _.
  exact (stable Δ mfix translated_mfix focus out n k).
Qed.

(** At a variable, substitution lifts a replacement through the intervening
    binders. We need lift stability only for entries of this substitution. *)
Context (values values' : list term)
  (hvalues : translate_list translate values = Some values')
  (compatible : All (fun t => forall n k t', translate t = Some t' ->
    translate (lift n k t) = Some (lift n k t')) values).

Local Definition substitution_compatible t :=
  forall k out, translate t = Some out ->
    translate (subst values k t) = Some (subst values' k out).

Local Definition typed_substitution_compatible Σ t :=
  @FixpointCompilationIsStableUnderSubstitution cf gc translate_tFix Σ Σ' ->
  substitution_compatible t.

Local Lemma apply_stability Σ xs :
  @FixpointCompilationIsStableUnderSubstitution cf gc translate_tFix Σ Σ' ->
  All (typed_substitution_compatible Σ) xs -> All substitution_compatible xs.
Proof.
  intros stable ih. induction ih; constructor; auto.
Qed.

Local Ltac subst_children :=
  repeat match goal with
    | e : (translate ?t = Some ?t'), ih : substitution_compatible ?t |-
        context [translate (subst values ?k ?t)] =>
      rw (ih k t' e)
    | e : translate_list translate ?xs = Some ?ys, ih : All substitution_compatible ?xs |-
        context [translate_list translate (map (subst values ?k) ?xs)] =>
      rw (translate_subst_list translate_tFix Σ' values values' xs k ys ih e)
    | e : (translate ?t = Some ?t'), ih : typed_substitution_compatible ?Σ ?t,
      stable : @FixpointCompilationIsStableUnderSubstitution cf gc translate_tFix ?Σ Σ' |-
        context [translate (subst values ?k ?t)] =>
      rw (ih stable k t' e)
    | e : translate_list translate ?xs = Some ?ys, ih : All (typed_substitution_compatible ?Σ) ?xs,
      stable : @FixpointCompilationIsStableUnderSubstitution cf gc translate_tFix ?Σ Σ' |-
        context [translate_list translate (map (subst values ?k) ?xs)] =>
      rw (translate_subst_list translate_tFix Σ' values values' xs k ys
        (apply_stability _ _ stable ih) e)
    end.

Local Lemma ctx_inst_typed_subst Σ Γ args Δ :
  ctx_inst (Prop_conj typing (fun Σ _ t _ => typed_substitution_compatible Σ t) Σ) Γ args Δ ->
  All (typed_substitution_compatible Σ) args.
Proof.
  intro h; induction h as [|na s t i args Δ [typed ih] inst tail|na s b t args Δ inst tail].
  - constructor.
  - now constructor.
  - exact tail.
Qed.

Local Lemma translate_subst_predicate_bodies p p' k :
  (All substitution_compatible p.(pparams) × All substitution_compatible p.(pindices) × substitution_compatible p.(preturn)) ->
  translate_predicate translate p = Some p' ->
  translate_predicate translate (map_predicate_k id (subst values) k p) =
    Some (map_predicate_k id (subst values') k p').
Proof.
  destruct p as [params indices sort univ ctx ret].
  intros [hp [hi hr]] h.
  unfold translate_predicate in h |- *.
  cbn [map_predicate_k pparams pindices pcontext preturn psort puinst] in *.
  invert_translation h. injection h as <-.
  cbn [map_predicate_k pcontext pparams pindices preturn psort puinst].
  subst_children.
  match goal with
  | e : translate_context translate ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rw (translate_list_length (translate_decl translate) _ _ e)
  end.
  reflexivity.
Qed.

Local Lemma translate_subst_branch_bodies branches branches' k :
  All (fun br => substitution_compatible br.(bbody)) branches ->
  translate_branches translate branches = Some branches' ->
  translate_branches translate (map_branches_k (subst values) id k branches) =
    Some (map_branches_k (subst values') id k branches').
Proof.
  intros hall. unfold translate_branches, map_branches_k.
  apply translate_list_map.
  induction hall as [|[ctx body] bs hb hall ih]; constructor; auto.
  intros b' h. unfold translate_branch, map_branch_k in h |- *.
  cbn [bcontext bbody id] in *.
  invert_translation h. injection h as <-.
  cbn [bcontext bbody].
  subst_children.
  match goal with
  | e : translate_context translate ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rw (translate_list_length (translate_decl translate) _ _ e)
  end.
  reflexivity.
Qed.

Local Lemma typed_substitution_induction :
  forall Σ, wf Σ.1 -> forall Γ t T, @typing cf gc Σ Γ t T -> typed_substitution_compatible Σ t.
Proof.
  apply (typing_ind_env
    (fun Σ _ t _ => typed_substitution_compatible Σ t)
    (fun Σ _ => lift_wf_term (typed_substitution_compatible Σ))
    (fun _ _ => unit)).
  1: { intros Σ wfΣ Γ [tm ty su rel] [tm_ih [s [[ty_ty ty_ih] _]]].
    cbn [lift_wf_term j_term j_typ]. split; [|exact ty_ih].
    destruct tm as [tm|]; [exact tm_ih.2|exact tt]. }
  1: intros; exact tt.
  all: repeat lazymatch goal with |- typed_substitution_compatible _ _ => idtac | |- forall _, _ => intro | |- let _ := _ in _ => intro end.
  all: repeat match goal with
    | h : lift_wf_term _ _ |- _ => destruct h as [term_ih type_ih]; cbn [j_term j_typ option_default] in term_ih, type_ih
    | h : PCUICTyping.ctx_inst _ _ _ _ |- _ =>
        apply ctx_inst_typed_subst in h
    end.
  all: try solve [contradiction].
  all: try assumption.
  all: unfold typed_substitution_compatible, substitution_compatible at 1.
  all: intros stable k out translated.
  all: cbn [subst translate_term] in translated |- *.
  all: try solve [injection translated as <-; reflexivity].
  all: try solve [
    invert_translation translated; injection translated as <-; cbn [subst];
    subst_children; reflexivity].
  - injection translated as <-. cbn [subst].
    destruct (k <=? n)%nat; [|reflexivity].
    destruct (nth_error values (n - k)) as [t0|] eqn:hv.
    + destruct (translate_list_nth_error _ _ _ _ _ hvalues hv) as [t' [ht' htr]].
      rw ht'. exact (nth_error_all hv compatible _ _ _ htr).
    + assert (hn : nth_error values' (n - k) = None).
      { apply nth_error_None in hv. apply nth_error_None.
        now rw - (translate_list_length _ _ _ hvalues). }
      rw hn (translate_list_length _ _ _ hvalues). reflexivity.
  - rw -H11 in X2.
    destruct (All_app X2) as [params indices_ih].
    have branches : All (fun br => substitution_compatible br.(bbody)) brs.
    { eapply All2i_All_right; [exact X4|]. intros i ctor br [_ [_ [[_ ih] _]]]. exact (ih stable). }
    have predicate :
      All substitution_compatible p.(pparams) × All substitution_compatible p.(pindices) × substitution_compatible p.(preturn).
    { split; [|split]; [exact (apply_stability _ _ stable params)|
        exact (apply_stability _ _ stable indices_ih)|exact (H3 stable)]. }
    invert_translation translated. injection translated as <-. cbn [subst].
    match goal with
    | ep : translate_predicate translate p = Some ?p',
      eb : translate_branches translate brs = Some ?brs' |- _ =>
      rw (translate_subst_predicate_bodies _ _ _ predicate ep)
         (translate_subst_branch_bodies _ _ _ branches eb)
    end.
    subst_children. reflexivity.
  - destruct (translate_mfixpoint translate mfix) as [defs'|] eqn:members;
      cbn [bind] in translated; [|discriminate].
    have members_ok : tFixProp substitution_compatible substitution_compatible mfix.
    { apply In_All. intros d member.
      destruct (In_nth_error _ _ member) as [i at_i].
      destruct (nth_error_all at_i X0) as [_ hty].
      destruct (nth_error_all at_i X2) as [hb _].
      change (typed_substitution_compatible Σ d.(dtype)) in hty.
      change (typed_substitution_compatible Σ d.(dbody)) in hb.
      split; [exact (hty stable)|exact (hb stable)]. }
    rw (translate_subst_defs translate_tFix Σ' values values' _ _ _ _
      members_ok members).
    cbn [bind].
    have block : @typed_fixpoint_block cf gc Σ Γ mfix.
    { constructor; [exact wfΓ|exact H|now apply All_def_type_c_of|
        now apply All_def_body_c_of|exact H2]. }
    have substituted := stable Γ mfix defs' n out values values' k block members hvalues translated.
    unfold subst_mfixpoint in substituted.
    unfold translate_mfixpoint in members.
    rw -(translate_list_length _ _ _ members) in substituted.
    exact substituted.
  - destruct (translate_mfixpoint translate mfix) as [defs'|] eqn:members;
      cbn [bind] in translated; [|discriminate].
    have members_ok : tFixProp substitution_compatible substitution_compatible mfix.
    { apply In_All. intros d member.
      destruct (In_nth_error _ _ member) as [i at_i].
      destruct (nth_error_all at_i X0) as [_ hty].
      destruct (nth_error_all at_i X2) as [hb _].
      change (typed_substitution_compatible Σ d.(dtype)) in hty.
      change (typed_substitution_compatible Σ d.(dbody)) in hb.
      split; [exact (hty stable)|exact (hb stable)]. }
    rw (translate_subst_defs translate_tFix Σ' values values' _ _ _ _
      members_ok members).
    injection translated as <-. cbn [subst].
    now rw (translate_list_length _ _ _ members).
  - destruct p as [tag []]; try (injection translated as <-; reflexivity).
    destruct a as [level default ty elements].
    match goal with
    | hyp : primitive_typing_hyps _ _ _ _ |- _ =>
      inversion hyp; subst; clear hyp
    end.
    cbn [array_type array_default array_value] in *.
    cbn in translated |- *.
    unfold RecursionSyntax.obind in translated |- *.
    unfold option_map in translated.
    change (map_option_out (map translate elements)) with (translate_list translate elements) in translated.
    destruct (translate default) eqn:ed, (translate ty) eqn:et,
      (translate_list translate elements) eqn:ev; try discriminate.
    injection translated as <-.
    cbn.
    change (map_option_out (map translate (map (subst values k) elements)))
      with (translate_list translate (map (subst values k) elements)).
    change (All (typed_substitution_compatible Σ) elements) in hvalue.
    subst_children. reflexivity.
  - change ((let* ty' := translate (tProd na sA sB A B) in
        option_map (tUpA ty' s') (translate f)) = Some out) in translated.
    change ((let* ty' := translate (subst values k (tProd na sA sB A B)) in
        option_map (tUpA ty' s') (translate (subst values k f))) = Some (subst values' k out)).
    invert_translation translated. injection translated as <-. cbn [subst].
    match goal with
    | ih : typed_substitution_compatible Σ (tProd na sA sB A B),
      arity_at : translate (tProd na sA sB A B) = Some ?arity' |- _ =>
        have arity_substituted := ih
          stable k arity' arity_at;
        cbn [subst] in arity_substituted; rw arity_substituted
    end.
    subst_children. reflexivity.
Qed.
Lemma translate_typed_substitution Σ :
  @wf pc cf gc Σ.1 ->
  forall Γ t T, @typing cf gc Σ Γ t T ->
    @FixpointCompilationIsStableUnderSubstitution cf gc translate_tFix Σ Σ' ->
    forall k t', translate t = Some t' ->
      translate (subst values k t) = Some (subst values' k t').
Proof. exact (typed_substitution_induction Σ). Qed.
End TypedStability.

Set Default Goal Selector "1".

(** * Stability of translation *)

(** ** Finite support of substitutions *)
Section FiniteSupport.
Local Open Scope nat_scope.
Import ssreflect ssrbool.
Local Open Scope sigma_scope.

(** The bound follows substitution's traversal. Cached case contexts are
    preserved by [inst], so their indices need no bound here. *)
Fixpoint inst_support_bound (t : term) : nat :=
  match t with
  | tRel n => S n
  | tEvar _ args | tInd _ _ args | tConstruct _ _ _ args => list_size inst_support_bound args
  | tUp _ _ A | tStr _ _ A => inst_support_bound A
  | tUpA A _ f => inst_support_bound A + inst_support_bound f
  | tProd _ _ _ A B => inst_support_bound A + inst_support_bound B
  | tLambda _ _ _ A B body => inst_support_bound A + inst_support_bound B + inst_support_bound body
  | tApp _ _ _ A B f arg => inst_support_bound A + inst_support_bound B + inst_support_bound f + inst_support_bound arg
  | tLetIn _ _ body A t B => inst_support_bound body + inst_support_bound A + inst_support_bound t + inst_support_bound B
  | tCase _ p c branches =>
      list_size inst_support_bound p.(pparams) + list_size inst_support_bound p.(pindices) +
      inst_support_bound p.(preturn) + inst_support_bound c +
      list_size (fun br => inst_support_bound br.(bbody)) branches
  | tProj _ _ pars _ c => list_size inst_support_bound pars + inst_support_bound c
  | tFix mfix _ | tCoFix mfix _ =>
      list_size (fun d => inst_support_bound d.(dtype) + inst_support_bound d.(dbody)) mfix
  | tPrim p => prim_size inst_support_bound p
  | _ => 0
  end.

Definition substitutions_agree_below k (σ τ : nat -> term) :=
  forall i, i < k -> σ i = τ i.

Lemma substitutions_agree_below_up n k k' σ τ :
  k' <= n + k -> substitutions_agree_below k σ τ ->
  substitutions_agree_below k' (up n σ) (up n τ).
Proof.
  intros bound agree i below. unfold up. destruct (Nat.leb_spec n i); [|reflexivity].
  now rw (agree (i-n) ltac:(lia)).
Qed.

Lemma substitutions_agree_below_mono k k' σ τ :
  k' <= k -> substitutions_agree_below k σ τ -> substitutions_agree_below k' σ τ.
Proof. intros bound agree i below. apply agree. lia. Qed.

Local Definition has_inst_support t :=
  forall σ τ, substitutions_agree_below (inst_support_bound t) σ τ -> inst σ t = inst τ t.

Local Lemma inst_support_list xs k σ τ :
  All has_inst_support xs -> list_size inst_support_bound xs <= k ->
  substitutions_agree_below k σ τ -> map (inst σ) xs = map (inst τ) xs.
Proof.
  intros ih bound agree. induction ih; cbn [map]; [reflexivity|].
  cbn [list_size] in bound. f_equal.
  - apply p. eapply substitutions_agree_below_mono; [|exact agree]; lia.
  - apply IHih. lia.
Qed.

Local Ltac support_child :=
  match goal with
  | ih : forall σ τ, substitutions_agree_below ?k σ τ -> inst σ ?t = inst τ ?t
    |- inst ?σ ?t = inst ?τ ?t =>
    apply ih; first [eapply substitutions_agree_below_mono; [|eassumption]; lia
      |eapply substitutions_agree_below_up; [|eassumption]; lia]
  end.

Local Lemma primitive_support p :
  tPrimProp (fun t => forall σ τ, substitutions_agree_below (inst_support_bound t) σ τ -> inst σ t = inst τ t) p ->
  forall σ τ, substitutions_agree_below (prim_size inst_support_bound p) σ τ ->
  inst σ (tPrim p) = inst τ (tPrim p).
Proof.
  intros ih σ τ agree.
  destruct p as [tag []]; try reflexivity.
  destruct a as [level default ty values].
  cbn [tPrimProp] in ih.
  destruct ih as [type_ih [default_ih values_ih]].
  cbn [array_type array_default array_value] in type_ih, default_ih, values_ih.
  change (substitutions_agree_below (inst_support_bound default + inst_support_bound ty + list_size inst_support_bound values) σ τ) in agree.
  have type_eq : inst σ default = inst τ default.
  { apply type_ih. eapply substitutions_agree_below_mono; [|exact agree]. lia. }
  have default_eq : inst σ ty = inst τ ty.
  { apply default_ih. eapply substitutions_agree_below_mono; [|exact agree]. lia. }
  have values_eq : map (inst σ) values = map (inst τ) values.
  { eapply inst_support_list; [exact values_ih| |exact agree]. lia. }
  cbn [inst map_prim mapu_prim map_array_model mapu_array_model].
  have array_eq : map_array_model (inst σ)
      (Build_array_model term level default ty values) =
    map_array_model (inst τ) (Build_array_model term level default ty values).
  { unfold mapu_array_model. cbn. now rw type_eq default_eq values_eq. }
  now rw array_eq.
Qed.

Lemma inst_support_bound_correct t :
  forall σ τ, substitutions_agree_below (inst_support_bound t) σ τ ->
    inst σ t = inst τ t.
Proof.
  induction t using term_forall_list_ind; intros σ τ agree; cbn [inst inst_support_bound] in *;
    try reflexivity.
  all: try solve [apply agree; lia].
  all: try solve [f_equal; support_child].
  all: try solve [f_equal; eapply inst_support_list; [eassumption| |exact agree]; lia].
  all: try solve [f_equal; first [support_child | eapply inst_support_list; [eassumption| |exact agree]; lia]].
- destruct X as [params [indices ret]].
    f_equal.
    + unfold map_predicate_shift. f_equal.
      * eapply inst_support_list; [exact params| |exact agree]; lia.
      * eapply inst_support_list; [exact indices| |exact agree]; lia.
      * apply ret. eapply substitutions_agree_below_up; [|exact agree]. lia.
    + support_child.
    + unfold inst_branches. apply map_ext_in. intros br member.
      destruct (In_nth_error _ _ member) as [i hi].
      pose proof (nth_error_size (fun br => inst_support_bound br.(bbody)) hi) as bound. cbn beta in bound.
      destruct (nth_error_all hi X0) as [_ body].
      unfold map_branch_shift. f_equal. apply body.
      eapply substitutions_agree_below_up; [|exact agree]. lia.
  - f_equal. apply map_ext_in. intros d member.
    destruct (In_nth_error _ _ member) as [i hi].
    pose proof (nth_error_size (fun d => inst_support_bound d.(dtype) + inst_support_bound d.(dbody)) hi) as bound. cbn beta in bound.
    destruct (nth_error_all hi X) as [ty body].
    unfold map_def. f_equal.
    + apply ty. eapply substitutions_agree_below_mono; [|exact agree]. lia.
    + apply body. eapply substitutions_agree_below_up; [|exact agree]. lia.
  - f_equal. apply map_ext_in. intros d member.
    destruct (In_nth_error _ _ member) as [i hi].
    pose proof (nth_error_size (fun d => inst_support_bound d.(dtype) + inst_support_bound d.(dbody)) hi) as bound. cbn beta in bound.
    destruct (nth_error_all hi X) as [ty body].
    unfold map_def. f_equal.
    + apply ty. eapply substitutions_agree_below_mono; [|exact agree]. lia.
    + apply body. eapply substitutions_agree_below_up; [|exact agree]. lia.
  - apply primitive_support; assumption.
Qed.

Lemma inst_as_subst_prefix σ n t :
  inst_support_bound t <= n ->
  inst σ t = subst0 (map σ (seq 0 n)) t.
Proof.
  intros bound. rewrite subst_inst_aux. cbn [up].
  apply inst_support_bound_correct. intros i below.
  unfold up, subst_fn. cbn. rw Nat.sub_0_r rename_ren_id. rw nth_error_map.
  assert (at_i : nth_error (seq 0 n) i = Some i).
  { rw nth_error_seq. destruct (Nat.ltb_spec i n); [reflexivity|lia]. }
  rewrite at_i. reflexivity.
Qed.

End FiniteSupport.

(** ** Stability under renaming and substitution *)

Section Stability.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').

Definition translation_stable_under_renaming t t' : Type :=
  forall ρ, translate (rename ρ t) = Some (rename ρ t').

Definition stable_translation t t' : Type :=
  forall σ σ',
    (forall n, translation_stable_under_renaming (σ n) (σ' n)) ->
    translate (inst σ t) = Some (inst σ' t').

Lemma translation_stable_rel n : translation_stable_under_renaming (tRel n) (tRel n).
Proof. intros ρ. reflexivity. Qed.

Lemma stable_translation_rel n : stable_translation (tRel n) (tRel n).
Proof.
  intros σ σ' compatible. cbn [inst].
  specialize (compatible n id).
  now rewrite !rename_ren_id in compatible.
Qed.

Lemma stable_translation_renaming t t' :
  stable_translation t t' -> translation_stable_under_renaming t t'.
Proof.
  intros stable ρ. rewrite !rename_inst.
  apply stable. intros n. apply translation_stable_rel.
Qed.

Lemma stable_translation_result t t' :
  stable_translation t t' -> translate t = Some t'.
Proof.
  intros stable.
  pose proof (stable_translation_renaming _ _ stable id) as result.
  now rewrite !rename_ren_id in result.
Qed.

Lemma stable_translation_inst σ σ' t t' :
  stable_translation t t' ->
  (forall n, stable_translation (σ n) (σ' n)) ->
  stable_translation (inst σ t) (inst σ' t').
Proof.
  intros stable entries τ τ' compatible.
  rewrite !inst_assoc. apply stable. intros n ρ.
  unfold subst_compose. rewrite !rename_inst, !inst_rename_assoc.
  apply entries. intros i ψ.
  unfold subst_compose. rewrite <- !rename_inst.
  rewrite !rename_compose. apply compatible.
Qed.

Lemma stable_translation_rename ρ t t' :
  stable_translation t t' -> stable_translation (rename ρ t) (rename ρ t').
Proof.
  intros stable. rewrite !rename_inst.
  apply stable_translation_inst; [exact stable|]. intros n. apply stable_translation_rel.
Qed.

Lemma stable_translation_lift n k t t' :
  stable_translation t t' -> stable_translation (lift n k t) (lift n k t').
Proof. rewrite !lift_rename. apply stable_translation_rename. Qed.

Lemma renaming_entries_translate (σ σ' : nat -> term) (xs : list nat) :
  (forall n, translation_stable_under_renaming (σ n) (σ' n)) ->
  translate_list translate (map σ xs) = Some (map σ' xs).
Proof.
  intros compatible. induction xs as [|n xs ih]; [reflexivity|].
  specialize (compatible n id) as head.
  rewrite !rename_ren_id in head. change (translate (σ n) = Some (σ' n)) in head.
  unfold translate_list in *. cbn [map map_option_out]. now rewrite head, ih.
Qed.

Lemma renaming_entries_lift (σ σ' : nat -> term) (xs : list nat) :
  (forall n, translation_stable_under_renaming (σ n) (σ' n)) ->
  All (fun t => forall n k t', translate t = Some t' ->
    translate (lift n k t) = Some (lift n k t')) (map σ xs).
Proof.
  intros compatible. induction xs as [|i xs ih]; constructor; [|exact ih].
  intros n k t' translated.
  specialize (compatible i id) as head. rewrite !rename_ren_id in head. change (translate (σ i) = Some (σ' i)) in head.
  rewrite head in translated. injection translated as <-.
  rewrite !lift_rename. apply compatible.
Qed.
Lemma stable_translation_intro {pc : PositivityCriterion} {cf : checker_flags}
    {gc_source : GuardChecker} (Σ : global_env_ext)
    (wfΣ : @wf pc cf gc_source Σ.1)
    (subst_ok : @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix Σ Σ')
    Γ t T t' :
  @typing cf gc_source Σ Γ t T ->
  translate t = Some t' -> stable_translation t t'.
Proof.
  intros typed translated σ σ' compatible.
  set (n := Nat.max (inst_support_bound t) (inst_support_bound t')).
  rewrite (inst_as_subst_prefix σ n t), (inst_as_subst_prefix σ' n t').
  2-3: unfold n; lia.
  exact (@translate_typed_substitution pc cf gc_source translate_tFix Σ'
    (map σ (seq 0 n)) (map σ' (seq 0 n))
    (renaming_entries_translate _ _ _ compatible)
    (renaming_entries_lift _ _ _ compatible)
    Σ wfΣ Γ t T typed subst_ok 0 t' translated).
Qed.
End Stability.

(** ** Closure of stability *)

Section StabilityClosure.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation stable := (stable_translation translate_tFix Σ').

Lemma stable_translation_up k σ σ' :
  (forall n, stable (σ n) (σ' n)) ->
  forall n, stable (up k σ n) (up k σ' n).
Proof.
  intros entries n. unfold up.
  destruct (k <=? n)%nat.
  - apply stable_translation_rename. apply entries.
  - apply stable_translation_rel.
Qed.

Lemma stable_translation_subst_fn values values' :
  All2 stable values values' ->
  forall n, stable (subst_fn values n) (subst_fn values' n).
Proof.
  intros entries n. unfold subst_fn.
  destruct (nth_error values n) as [t|] eqn:lookup.
  - destruct (All2_nth_error_Some _ _ entries lookup) as [t' [lookup' entry]].
    now rewrite lookup'.
  - rewrite (All2_nth_error_None _ entries lookup), (All2_length entries).
    apply stable_translation_rel.
Qed.

Lemma stable_translation_subst values values' k t t' :
  stable t t' -> All2 stable values values' ->
  stable (subst values k t) (subst values' k t').
Proof.
  intros term entries. rewrite !subst_inst_aux.
  apply stable_translation_inst; [exact term|].
  apply stable_translation_up. now apply stable_translation_subst_fn.
Qed.

Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation renaming_stable := (translation_stable_under_renaming translate_tFix Σ').

Lemma translation_stable_under_renaming_rename ρ t t' :
  renaming_stable t t' -> renaming_stable (rename ρ t) (rename ρ t').
Proof.
  intros compatible ψ. rewrite !rename_compose. apply compatible.
Qed.

Lemma translation_stable_under_renaming_up k σ σ' :
  (forall n, renaming_stable (σ n) (σ' n)) ->
  forall n, renaming_stable (up k σ n) (up k σ' n).
Proof.
  intros compatible n. unfold up. destruct (k <=? n)%nat.
  - apply translation_stable_under_renaming_rename. apply compatible.
  - apply translation_stable_rel.
Qed.

Lemma stable_translation_list_inst xs xs' σ σ' :
  All2 stable xs xs' ->
  (forall n, renaming_stable (σ n) (σ' n)) ->
  translate_list translate (map (inst σ) xs) = Some (map (inst σ') xs').
Proof.
  intros entries compatible. induction entries.
  - reflexivity.
  - unfold translate_list in *. cbn [map map_option_out].
    now rewrite (r σ σ' compatible), IHentries.
Qed.

Lemma stable_translation_sort s : stable (tSort s) (tSort s).
Proof. intros σ σ' compatible. reflexivity. Qed.

Lemma stable_translation_prod na sa sb A A' B B' :
  stable A A' -> stable B B' ->
  stable (tProd na sa sb A B) (tProd na sa sb A' B').
Proof.
  intros domain codomain σ σ' compatible. cbn [inst translate_term].
  rewrite (domain σ σ' compatible).
  rewrite (codomain (up 1 σ) (up 1 σ')
    (translation_stable_under_renaming_up 1 σ σ' compatible)). reflexivity.
Qed.

Lemma stable_translation_lambda na sa sb A A' B B' t t' :
  stable A A' -> stable B B' -> stable t t' ->
  stable (tLambda na sa sb A B t) (tLambda na sa sb A' B' t').
Proof.
  intros domain codomain body σ σ' compatible. cbn [inst translate_term].
  pose proof (translation_stable_under_renaming_up 1 σ σ' compatible) as under_binder.
  now rewrite (domain σ σ' compatible),
    (codomain (up 1 σ) (up 1 σ') under_binder),
    (body (up 1 σ) (up 1 σ') under_binder).
Qed.

Lemma stable_translation_app na sa sb A A' B B' t t' u u' :
  stable A A' -> stable B B' -> stable t t' -> stable u u' ->
  stable (tApp na sa sb A B t u) (tApp na sa sb A' B' t' u').
Proof.
  intros domain codomain head arg σ σ' compatible. cbn [inst translate_term].
  now rewrite (domain σ σ' compatible),
    (codomain (up 1 σ) (up 1 σ') (translation_stable_under_renaming_up 1 σ σ' compatible)),
    (head σ σ' compatible), (arg σ σ' compatible).
Qed.

Lemma stable_translation_letin na s b b' A A' t t' B B' :
  stable b b' -> stable A A' -> stable t t' -> stable B B' ->
  stable (tLetIn na s b A t B) (tLetIn na s b' A' t' B').
Proof.
  intros value domain body codomain σ σ' compatible. cbn [inst translate_term].
  pose proof (translation_stable_under_renaming_up 1 σ σ' compatible) as under_binder.
  now rewrite (value σ σ' compatible), (domain σ σ' compatible),
    (body (up 1 σ) (up 1 σ') under_binder),
    (codomain (up 1 σ) (up 1 σ') under_binder).
Qed.

Lemma stable_translation_ind ind u args args' :
  All2 stable args args' -> stable (tInd ind u args) (tInd ind u args').
Proof.
  intros entries σ σ' compatible. cbn [inst translate_term].
  now rewrite (stable_translation_list_inst _ _ _ _ entries compatible).
Qed.

Lemma stable_translation_construct ind k u args args' :
  All2 stable args args' -> stable (tConstruct ind k u args) (tConstruct ind k u args').
Proof.
  intros entries σ σ' compatible. cbn [inst translate_term].
  now rewrite (stable_translation_list_inst _ _ _ _ entries compatible).
Qed.

Lemma stable_translation_proj p u pars pars' s c c' :
  All2 stable pars pars' -> stable c c' ->
  stable (tProj p u pars s c) (tProj p u pars' s c').
Proof.
  intros params record σ σ' compatible. cbn [inst translate_term].
  now rewrite (stable_translation_list_inst _ _ _ _ params compatible),
    (record σ σ' compatible).
Qed.

End StabilityClosure.

(** ** Stable contexts *)

Section ContextStability.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation stable := (stable_translation translate_tFix Σ').

Record stable_decl (d d' : context_decl) : Type := {
  stable_decl_name : d.(decl_name) = d'.(decl_name);
  stable_decl_sort : d.(decl_sort) = d'.(decl_sort);
  stable_decl_type : stable d.(decl_type) d'.(decl_type);
  stable_decl_body : match d.(decl_body), d'.(decl_body) with
    | None, None => unit
    | Some b, Some b' => stable b b'
    | _, _ => Empty_set
    end
}.
Definition stable_context := All2 stable_decl.

Lemma stable_decl_ass na s A A' :
  stable A A' -> stable_decl (vass na s A) (vass na s A').
Proof. intro typed. constructor; [reflexivity|reflexivity|exact typed|exact tt]. Qed.

Lemma stable_decl_def na s b b' A A' :
  stable b b' -> stable A A' ->
  stable_decl (vdef na s b A) (vdef na s b' A').
Proof. intros body typed. constructor; [reflexivity|reflexivity|exact typed|exact body]. Qed.

Lemma stable_context_length Γ Γ' : stable_context Γ Γ' -> #|Γ| = #|Γ'|.
Proof. apply All2_length. Qed.

Lemma stable_context_app Γ Γ' Δ Δ' :
  stable_context Γ Γ' -> stable_context Δ Δ' -> stable_context (Γ ++ Δ) (Γ' ++ Δ').
Proof. apply All2_app. Qed.

Lemma stable_context_rev Γ Γ' :
  stable_context Γ Γ' -> stable_context (List.rev Γ) (List.rev Γ').
Proof. apply All2_rev. Qed.

Lemma stable_decl_lift n k d d' :
  stable_decl d d' -> stable_decl (lift_decl n k d) (lift_decl n k d').
Proof.
  destruct d as [na [b|] A s], d' as [na' [b'|] A' s'];
    intros [name sort typed body]; cbn in *; try contradiction;
    subst na' s'; constructor; cbn; auto using stable_translation_lift.
Qed.

Lemma stable_decl_subst values values' k d d' :
  All2 stable values values' -> stable_decl d d' ->
  stable_decl (map_decl (subst values k) d) (map_decl (subst values' k) d').
Proof.
  intros entries.
  destruct d as [na [b|] A s], d' as [na' [b'|] A' s'];
    intros [name sort typed body]; cbn in *; try contradiction;
    subst na' s'; constructor; cbn; eauto using stable_translation_subst.
Qed.

Lemma stable_decl_result d d' :
  stable_decl d d' -> translate_decl (translate_term translate_tFix Σ') d = Some d'.
Proof.
  destruct d as [na [b|] A s], d' as [na' [b'|] A' s'];
    intros [name sort typed body]; cbn in *; try contradiction;
    subst na' s'; unfold translate_decl, translate_optional; cbn;
    rewrite (stable_translation_result _ _ _ _ typed);
    try rewrite (stable_translation_result _ _ _ _ body); reflexivity.
Qed.

Lemma stable_context_result Γ Γ' :
  stable_context Γ Γ' -> translate_context (translate_term translate_tFix Σ') Γ = Some Γ'.
Proof.
  intros stable. apply translate_list_as_All2.
  induction stable; constructor; auto using stable_decl_result.
Qed.

Lemma stable_context_assumptions Γ Γ' :
  stable_context Γ Γ' -> context_assumptions Γ = context_assumptions Γ'.
Proof.
  intros stable. apply (translate_context_assumptions (translate_term translate_tFix Σ')).
  now apply stable_context_result.
Qed.

Lemma stable_context_lift n k Γ Γ' :
  stable_context Γ Γ' -> stable_context (lift_context n k Γ) (lift_context n k Γ').
Proof.
  intros stable. induction stable.
  - constructor.
  - rewrite !lift_context_snoc0. rewrite (All2_length stable).
    constructor; [now apply stable_decl_lift|exact IHstable].
Qed.

Lemma stable_context_subst values values' k Γ Γ' :
  All2 stable values values' -> stable_context Γ Γ' ->
  stable_context (subst_context values k Γ) (subst_context values' k Γ').
Proof.
  intros entries ctx. induction ctx.
  - constructor.
  - rewrite !subst_context_snoc. rewrite (All2_length ctx).
    constructor; [eapply stable_decl_subst; eassumption|exact IHctx].
Qed.

Lemma stable_context_subst_telescope values values' k Γ Γ' :
  All2 stable values values' -> stable_context Γ Γ' ->
  stable_context (subst_telescope values k Γ) (subst_telescope values' k Γ').
Proof.
  intros entries ctx. unfold subst_telescope. apply All2_mapi.
  induction ctx; constructor; auto.
  intros i. eapply stable_decl_subst; eassumption.
Qed.

Section TypedContextStability.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc_source : GuardChecker}.
Context (Σ : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (subst_ok : @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix Σ Σ').

Lemma stable_decl_intro Γ d d' :
  on_local_decl (lift_typing1 (@typing cf gc_source Σ)) Γ d ->
  translate_decl (translate_term translate_tFix Σ') d = Some d' -> stable_decl d d'.
Proof.
  destruct d as [na [b|] A ds]; intros source translated;
    unfold translate_decl, translate_optional in translated; cbn in translated;
    destruct (translate_term translate_tFix Σ' A) as [A'|] eqn:type_at; try discriminate.
  - destruct (translate_term translate_tFix Σ' b) as [b'|] eqn:body_at; try discriminate.
    injection translated as <-.
    destruct source as [body [s [typed _]]]. cbn in body, typed. apply stable_decl_def;
      eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ subst_ok); eassumption.
  - injection translated as <-.
    destruct source as [_ [s [typed _]]]. cbn in typed. apply stable_decl_ass.
    eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ subst_ok); eassumption.
Qed.

Lemma stable_context_intro Γ Γ' :
  All_local_env (lift_typing1 (@typing cf gc_source Σ)) Γ ->
  translate_context (translate_term translate_tFix Σ') Γ = Some Γ' -> stable_context Γ Γ'.
Proof.
  intros source translated. apply translate_list_as_All2 in translated.
  induction translated.
  - constructor.
  - destruct (All_local_env_tip source) as [tail head].
    constructor; [eapply stable_decl_intro; eassumption|now apply IHtranslated].
Qed.

End TypedContextStability.
End ContextStability.

(** ** Operations on stable contexts *)

Section ContextOperations.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation stable := (stable_translation translate_tFix Σ').
Local Abbreviation contexts := (stable_context translate_tFix Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').

Lemma stable_extended_subst Γ Γ' n :
  contexts Γ Γ' -> All2 stable (extended_subst Γ n) (extended_subst Γ' n).
Proof.
  intros context. induction context as [|d d' Γ Γ' decl context ih] in n |- *;
    [constructor|].
  pose proof (stable_context_assumptions _ _ _ _ context) as assumptions.
  pose proof (stable_context_length _ _ _ _ context) as length.
  destruct d as [na [b|] A s], d' as [na' [b'|] A' s'];
    destruct decl as [name sort typed body]; cbn in *; try contradiction;
    subst na' s'.
  - change (All2 stable
      (subst0 (extended_subst Γ n) (lift (context_assumptions Γ + n) #|extended_subst Γ n| b) :: extended_subst Γ n)
      (subst0 (extended_subst Γ' n) (lift (context_assumptions Γ' + n) #|extended_subst Γ' n| b') :: extended_subst Γ' n)).
    constructor; [|exact (ih n)].
    rewrite !extended_subst_length, <- assumptions, <- length.
    apply stable_translation_subst; [now apply stable_translation_lift|exact (ih n)].
  - cbn [extended_subst decl_body].
    constructor; [apply stable_translation_rel|exact (ih (S n))].
Qed.

Lemma stable_expand_lets_k Γ Γ' t t' k :
  contexts Γ Γ' -> stable t t' ->
  stable (expand_lets_k Γ k t) (expand_lets_k Γ' k t').
Proof.
  intros context term. unfold expand_lets_k.
  rewrite <- (stable_context_assumptions _ _ _ _ context),
    <- (stable_context_length _ _ _ _ context).
  apply stable_translation_subst; [now apply stable_translation_lift|].
  now apply stable_extended_subst.
Qed.

Lemma stable_expand_lets_k_ctx Γ Γ' Δ Δ' k :
  contexts Γ Γ' -> contexts Δ Δ' ->
  contexts (expand_lets_k_ctx Γ k Δ) (expand_lets_k_ctx Γ' k Δ').
Proof.
  intros context tail. unfold expand_lets_k_ctx.
  rewrite <- (stable_context_assumptions _ _ _ _ context),
    <- (stable_context_length _ _ _ _ context).
  apply stable_context_subst; [now apply stable_extended_subst|].
  now apply stable_context_lift.
Qed.

Lemma stable_smash_context Γ Γ' Δ Δ' :
  contexts Γ Γ' -> contexts Δ Δ' ->
  contexts (smash_context Γ Δ) (smash_context Γ' Δ').
Proof.
  intros context tail. induction tail as [|d d' Δ Δ' decl tail ih] in Γ, Γ', context |- *;
    [exact context|].
  destruct d as [na [b|] A s], d' as [na' [b'|] A' s'];
    destruct decl as [name sort typed body]; cbn in *; try contradiction;
    subst na' s'.
  - cbn [smash_context decl_body]. apply ih. apply stable_context_subst; [|exact context].
    constructor; [exact body|constructor].
  - cbn [smash_context decl_body]. apply ih. apply stable_context_app; [exact context|].
    constructor; [now apply stable_decl_ass|constructor].
Qed.

(** The instantiated context's stability is established from source typing
    at the selected universe instance before using this lemma. *)
Lemma stable_inst_case_context params params' u Γ Γ' :
  All2 stable params params' ->
  contexts (subst_instance u Γ) (subst_instance u Γ') ->
  contexts (inst_case_context params u Γ) (inst_case_context params' u Γ').
Proof.
  intros entries context. unfold inst_case_context.
  apply stable_context_subst; [now apply All2_rev|exact context].
Qed.

Lemma translate_stable_expand_lets_k Γ Γ' t t' k :
  contexts Γ Γ' -> stable t t' ->
  translate (expand_lets_k Γ k t) = Some (expand_lets_k Γ' k t').
Proof.
  intros context term. apply stable_translation_result.
  now apply stable_expand_lets_k.
Qed.

Lemma translate_stable_expand_lets_k_ctx Γ Γ' Δ Δ' k :
  contexts Γ Γ' -> contexts Δ Δ' ->
  translate_context translate (expand_lets_k_ctx Γ k Δ) =
    Some (expand_lets_k_ctx Γ' k Δ').
Proof.
  intros context tail. apply stable_context_result.
  now apply stable_expand_lets_k_ctx.
Qed.

Lemma translate_stable_smash_context Γ Γ' Δ Δ' :
  contexts Γ Γ' -> contexts Δ Δ' ->
  translate_context translate (smash_context Γ Δ) = Some (smash_context Γ' Δ').
Proof.
  intros context tail. apply stable_context_result. now apply stable_smash_context.
Qed.

Lemma translate_stable_extended_subst Γ Γ' n :
  contexts Γ Γ' ->
  translate_list translate (extended_subst Γ n) = Some (extended_subst Γ' n).
Proof.
  intro context. apply translate_list_as_All2.
  eapply All2_impl; [exact (stable_extended_subst _ _ n context)|].
  intros t t' stable_term. now apply stable_translation_result.
Qed.

Lemma translate_stable_inst_case_context params params' u Γ Γ' :
  All2 stable params params' ->
  contexts (subst_instance u Γ) (subst_instance u Γ') ->
  translate_context translate (inst_case_context params u Γ) =
    Some (inst_case_context params' u Γ').
Proof.
  intros entries context. apply stable_context_result.
  now apply stable_inst_case_context.
Qed.

End ContextOperations.

(** ** Stable application spines *)

Section StableSpines.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation stable := (stable_translation translate_tFix Σ').
Local Abbreviation stable_declaration := (stable_decl translate_tFix Σ').
Local Abbreviation stable_contexts := (stable_context translate_tFix Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').

Lemma stable_it_sort_of_prod Γ Γ' s :
  stable_contexts Γ Γ' -> it_sort_of_prod Γ s = it_sort_of_prod Γ' s.
Proof.
  intros declarations. induction declarations in s |- *; cbn [it_sort_of_prod fold_left]; auto.
  destruct x as [na [b|] A ds], y as [na' [b'|] A' ds'];
    destruct r as [names sorts types bodies]; cbn in *; subst na' ds'; try contradiction;
    apply IHdeclarations.
Qed.

Lemma stable_it_mkProd_or_LetIn Γ Γ' s T T' :
  stable_contexts Γ Γ' -> stable T T' ->
  stable (it_mkProd_or_LetIn Γ s T) (it_mkProd_or_LetIn Γ' s T').
Proof.
  intros declarations. induction declarations in s, T, T' |- *;
    intros result; cbn [it_mkProd_or_LetIn fold_left fst snd]; auto.
  destruct x as [na [b|] A ds], y as [na' [b'|] A' ds'];
    destruct r as [names sorts types bodies]; cbn in *; subst na' ds'; try contradiction;
    cbn [mkProd_or_LetIn sort_of_prod_or_LetIn decl_body decl_name decl_type decl_sort];
    apply IHdeclarations.
  - apply stable_translation_letin; auto. apply stable_translation_sort.
  - now apply stable_translation_prod.
Qed.

Lemma stable_it_mkLambda_or_LetIn Γ Γ' s T T' t t' :
  stable_contexts Γ Γ' -> stable T T' -> stable t t' ->
  stable (it_mkLambda_or_LetIn Γ T s t) (it_mkLambda_or_LetIn Γ' T' s t').
Proof.
  intros declarations. induction declarations in s, T, T', t, t' |- *;
    intros result body; cbn [it_mkLambda_or_LetIn fold_left fst snd]; auto.
  destruct x as [na [b|] A ds], y as [na' [b'|] A' ds'];
    destruct r as [names sorts types bodies]; cbn in *; subst na' ds'; try contradiction;
    cbn [mkLambda_or_LetIn type_of_lambda_or_LetIn decl_body decl_name decl_type decl_sort fst snd].
  - apply IHdeclarations.
    + apply stable_translation_subst; [exact result|]. constructor; [exact bodies|constructor].
    + now apply stable_translation_letin.
  - apply IHdeclarations.
    + now apply stable_translation_prod.
    + now apply stable_translation_lambda.
Qed.

Record stable_annot (a a' : app_annot) : Type := {
  stable_annot_name : a.(aa_name) = a'.(aa_name);
  stable_annot_sdom : a.(aa_sdom) = a'.(aa_sdom);
  stable_annot_scod : a.(aa_scod) = a'.(aa_scod);
  stable_annot_dom : stable a.(aa_dom) a'.(aa_dom);
  stable_annot_cod : stable a.(aa_cod) a'.(aa_cod);
  stable_annot_arg : stable a.(aa_arg) a'.(aa_arg)
}.

Definition stable_spine := All2 stable_annot.

Lemma stable_spine_result args args' :
  stable_spine args args' -> translate_spine translate args = Some args'.
Proof.
  intros spine. unfold translate_spine. apply translate_list_as_All2.
  induction spine; constructor; auto.
  destruct x as [na sa sb A B a], y as [na' sa' sb' A' B' a'];
    destruct r as [name domsort codsort domain codomain arg].
  cbn in *. subst na' sa' sb'. unfold translate_annot. cbn.
  now rewrite (stable_translation_result _ _ _ _ domain),
    (stable_translation_result _ _ _ _ codomain),
    (stable_translation_result _ _ _ _ arg).
Qed.

Lemma stable_mkApps t t' args args' :
  stable t t' -> stable_spine args args' ->
  stable (mkApps t args) (mkApps t' args').
Proof.
  intros head spine. induction spine in t, t', head |- *;
    cbn [mkApps fold_left]; [exact head|].
  destruct x as [na sa sb A B a], y as [na' sa' sb' A' B' a'];
    destruct r as [name domsort codsort domain codomain arg].
  cbn in *. subst na' sa' sb'.
  apply IHspine. now apply stable_translation_app.
Qed.

Lemma stable_app_spine_tel Δ Δ' s T T' subs subs' args args' :
  stable_contexts Δ Δ' -> stable T T' ->
  All2 stable subs subs' -> All2 stable args args' ->
  stable_spine (app_spine_tel Δ s T subs args)
    (app_spine_tel Δ' s T' subs' args').
Proof.
  intros declarations result.
  induction declarations as [|x y l l' r remaining IHdeclarations] in subs, subs', args, args' |- *; intros values actual;
    [constructor|].
  destruct x as [na [b|] A ds], y as [na' [b'|] A' ds'];
    destruct r as [names sorts types bodies]; cbn in *; subst na' ds'; try contradiction;
    cbn [app_spine_tel decl_body decl_name decl_sort decl_type].
  - apply IHdeclarations; [|exact actual]. constructor; [|exact values].
    now apply stable_translation_subst.
  - destruct actual as [|a a' args args' arg actual].
    + constructor.
    + constructor.
      * constructor; cbn; try reflexivity.
        -- apply stable_it_sort_of_prod. apply All2_rev. exact remaining.
        -- now apply stable_translation_subst.
        -- apply stable_translation_subst; [|exact values].
           apply stable_it_mkProd_or_LetIn; [|exact result].
           apply All2_rev. exact remaining.
        -- exact arg.
      * apply IHdeclarations; [constructor; assumption|exact actual].
Qed.

Lemma stable_app_spine Δ Δ' s T T' args args' :
  stable_contexts Δ Δ' -> stable T T' -> All2 stable args args' ->
  stable_spine (app_spine Δ s T args) (app_spine Δ' s T' args').
Proof.
  intros declarations result args_stable. unfold app_spine.
  apply stable_app_spine_tel.
  - apply All2_rev. exact declarations.
  - exact result.
  - constructor.
  - exact args_stable.
Qed.

End StableSpines.

(** ** Substitution in declarations *)

Lemma lookup_on_udecl {pc : PositivityCriterion} {cf : checker_flags}
    {gc : GuardChecker} (Σ : global_env) kn decl :
  @wf pc cf gc Σ -> lookup_env Σ kn = Some decl ->
  on_udecl Σ.(universes) (universes_decl_of_decl decl).
Proof.
  intros [_ declarations] lookup.
  destruct Σ as [univs entries retro]. cbn in *.
  induction declarations; [discriminate|].
  cbn in lookup. destruct (eqb_spec kn kn0).
  - subst kn0. injection lookup as <-. destruct o as [fresh udecl on_univs on_decl]. exact on_univs.
  - now apply IHdeclarations.
Qed.

Lemma declared_universes_wf_ext {pc : PositivityCriterion} {cf : checker_flags}
    {gc : GuardChecker} (Σ : global_env) kn decl :
  @wf pc cf gc Σ -> lookup_env Σ kn = Some decl ->
  @wf_ext pc cf gc (Σ, universes_decl_of_decl decl).
Proof.
  intros wfΣ lookup. split; [exact wfΣ|]. constructor.
  exact (lookup_on_udecl Σ kn decl wfΣ lookup).
Qed.

Lemma translate_environment_universes (compile : guard_compiler) Σ Σ' univs :
  translate_environment compile Σ = Some Σ' ->
  translate_environment compile (Σ.1, univs) = Some (Σ'.1, univs).
Proof.
  destruct Σ as [Σ local], Σ' as [Σ' local'];
    unfold translate_environment; cbn;
    destruct (translate_global_env compile Σ); try discriminate.
  now intros [= <- <-].
Qed.

Section UniverseTranslation.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (coherent : compile_tFix_prefix_coherent translate_tFix).

Lemma translate_tFix_universes Σ univs univs' mfix focus t :
  NoDup (map fst Σ.(declarations)) ->
  translate_tFix (Σ, univs) mfix focus = Some t ->
  translate_tFix (Σ, univs') mfix focus = Some t.
Proof.
  destruct Σ as [levels entries retro]. intros names translated.
  exact (coherent levels retro entries [] univs univs' mfix focus t names translated).
Qed.

Lemma translate_term_universes Σ univs univs' t t' :
  NoDup (map fst Σ.(declarations)) ->
  translate_term translate_tFix (Σ, univs) t = Some t' ->
  translate_term translate_tFix (Σ, univs') t = Some t'.
Proof.
  intros names translated.
  eapply translate_term_preserves_result; [|exact translated].
  intros mfix focus out. apply translate_tFix_universes. exact names.
Qed.

End UniverseTranslation.
Section DeclarationSpecification.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (coherent : compile_tFix_prefix_coherent translate_tFix).
Local Abbreviation compile := (translate_term translate_tFix).
Context (local_spec : forall Σ Σ',
  @wf_ext pc cf gc_source Σ -> @wf_ext pc cf gc_target Σ' ->
  translate_environment compile Σ = Some Σ' ->
  translated_declarations compile Σ Σ' ->
  FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').

Lemma declaration_local_specification Σ Σ' kn decl :
  @wf pc cf gc_source Σ.1 -> @wf pc cf gc_target Σ'.1 ->
  translate_environment compile Σ = Some Σ' ->
  lookup_env Σ.1 kn = Some decl ->
  FixpointCompilationSpecification cf gc_source gc_target translate_tFix
    (Σ.1, universes_decl_of_decl decl) (Σ'.1, universes_decl_of_decl decl).
Proof.
  intros source target translated lookup.
  assert (names : NoDup (map fst Σ'.1.(declarations))).
  { destruct target as [_ declarations]. now eapply NoDup_on_global_decls. }
  pose proof (translate_environment_declarations _ _ _ coherent translated names) as env.
  pose proof (declared_universes_wf_ext Σ.1 kn decl source lookup) as source_local.
  assert (target_local : @wf_ext pc cf gc_target (Σ'.1, universes_decl_of_decl decl)).
  { split; [exact target|]. constructor.
    cbn. rewrite (compilation_global_universes _ _ _ env).
    exact (lookup_on_udecl Σ.1 kn decl source lookup). }
  pose proof (translate_environment_universes compile Σ Σ' (universes_decl_of_decl decl)
    translated) as translated_local.
  apply local_spec; [exact source_local|exact target_local|exact translated_local|].
  exact (translate_environment_declarations _ _ _ coherent translated_local names).
Qed.

End DeclarationSpecification.
Section SubstitutionUniverseTranslation.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (coherent : compile_tFix_prefix_coherent translate_tFix).

Lemma translate_mfixpoint_universes Σ univs univs' mfix translated :
  NoDup (map fst Σ.(declarations)) ->
  translate_mfixpoint (translate_term translate_tFix (Σ, univs)) mfix = Some translated ->
  translate_mfixpoint (translate_term translate_tFix (Σ, univs')) mfix = Some translated.
Proof.
  intros names result.
  eapply translate_mfixpoint_preserves_result; [|exact result].
  apply In_All. intros d member. split; intros out success;
    eapply (translate_term_universes translate_tFix coherent); eassumption.
Qed.

Lemma translate_list_universes Σ univs univs' ts translated :
  NoDup (map fst Σ.(declarations)) ->
  translate_list (translate_term translate_tFix (Σ, univs)) ts = Some translated ->
  translate_list (translate_term translate_tFix (Σ, univs')) ts = Some translated.
Proof.
  intros names result.
  eapply translate_list_preserves_result; [|exact result].
  apply In_All. intros t member out success.
  eapply (translate_term_universes translate_tFix coherent); eassumption.
Qed.

Lemma substitution_law_universes {cf : checker_flags} {gc_source : GuardChecker}
    Σ_source Σ_target univs univs' :
  NoDup (map fst Σ_target.(declarations)) ->
  @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix
    Σ_source (Σ_target, univs) ->
  @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix
    Σ_source (Σ_target, univs').
Proof.
  intros names stable Γ mfix translated focus t values values' k
    source definitions substitution encoded.
  apply (translate_tFix_universes translate_tFix coherent Σ_target univs univs'); [exact names|].
  eapply stable; [exact source| | |].
  - eapply translate_mfixpoint_universes; [exact names|exact definitions].
  - eapply translate_list_universes; [exact names|exact substitution].
  - eapply (translate_tFix_universes translate_tFix coherent); [exact names|exact encoded].
Qed.
End SubstitutionUniverseTranslation.
Section DeclarationSubstitution.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (coherent : compile_tFix_prefix_coherent translate_tFix).
Local Abbreviation compile := (translate_term translate_tFix).
Context (local_spec : forall Σ Σ',
  @wf_ext pc cf gc_source Σ -> @wf_ext pc cf gc_target Σ' ->
  translate_environment compile Σ = Some Σ' ->
  translated_declarations compile Σ Σ' ->
  FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').

Lemma declaration_substitution_law Σ Σ' kn decl :
  @wf pc cf gc_source Σ.1 -> @wf pc cf gc_target Σ'.1 ->
  translate_environment compile Σ = Some Σ' ->
  lookup_env Σ.1 kn = Some decl ->
  @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix
    (Σ.1, universes_decl_of_decl decl) Σ'.
Proof.
  intros source target translated lookup.
  pose proof (declaration_local_specification translate_tFix coherent local_spec
    Σ Σ' kn decl source target translated lookup) as specification.
  destruct Σ' as [target_env target_univs].
  apply (substitution_law_universes translate_tFix coherent _ _
    (universes_decl_of_decl decl) target_univs).
  - destruct target as [_ declarations]. now eapply NoDup_on_global_decls.
  - exact (compilation_fixpoint_substitution _ _ _ specification).
Qed.
End DeclarationSubstitution.

(** ** Inductive declarations *)

Section InstantiatedDeclarations.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc_source : GuardChecker}
  {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (subst_ok : @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix Σ Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation stable := (stable_translation translate_tFix Σ').
Local Abbreviation contexts := (stable_context translate_tFix Σ').

Lemma stable_context_intro_under Γ Δ Δ' :
  All_local_env (lift_typing1 Src) (Γ ,,, Δ) ->
  translate_context translate Δ = Some Δ' -> contexts Δ Δ'.
Proof.
  intros source translated. apply translate_list_as_All2 in translated.
  induction translated.
  - constructor.
  - destruct (All_local_env_tip source) as [tail head].
    constructor; [|now apply IHtranslated].
    eapply (@stable_decl_intro _ _ pc cf gc_source Σ wfΣ subst_ok); eassumption.
Qed.

Lemma stable_ind_telescope Γ ind md idecl u telescope' :
  All_local_env (lift_typing1 Src) Γ ->
  declared_inductive Σ.1 ind md idecl ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  translate_context translate (ind_telescope md idecl u) = Some telescope' ->
  contexts (ind_telescope md idecl u) telescope'.
Proof.
  intros context declared instance translated. eapply stable_context_intro_under; [|exact translated].
  exact (conv_boundary_ind_telescope (wfΣ:=wfΣ) context declared instance).1.
Qed.

Lemma stable_cstr_telescope Γ ind k md idecl cd u telescope' :
  All_local_env (lift_typing1 Src) Γ ->
  declared_constructor Σ.1 (ind,k) md idecl cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  translate_context translate (cstr_telescope ind md cd u) = Some telescope' ->
  contexts (cstr_telescope ind md cd u) telescope'.
Proof.
  intros context declared instance translated. eapply stable_context_intro_under; [|exact translated].
  exact (conv_boundary_cstr_telescope (wfΣ:=wfΣ) context declared instance).
Qed.

Lemma stable_cstr_conclusion Γ ind k md idecl cd u conclusion' :
  All_local_env (lift_typing1 Src) Γ ->
  declared_constructor Σ.1 (ind,k) md idecl cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  translate ((cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[u]) = Some conclusion' ->
  stable ((cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[u]) conclusion'.
Proof.
  intros context declared instance translated.
  eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ subst_ok);
    [exact (conv_boundary_cstr_conclusion (wfΣ:=wfΣ) context declared instance)|exact translated].
Qed.

Lemma ctx_inst_arguments_are_typable Γ args telescope :
  ctx_inst Src Γ args telescope -> All (fun t => ∑ T, Src Γ t T) args.
Proof.
  intros source. induction source as [|na s t i args Δ arg rest ih|na s b t args Δ rest ih].
  - constructor.
  - constructor; [now exists t|exact ih].
  - exact ih.
Qed.

Lemma stable_typed_arguments Γ args args' :
  All (fun t => ∑ T, Src Γ t T) args ->
  translate_list translate args = Some args' -> All2 stable args args'.
Proof.
  intros typed translated. apply translate_list_as_All2 in translated.
  induction translated.
  - constructor.
  - inversion typed as [|? ? [T head] tail]; subst. constructor.
    + eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ subst_ok); eassumption.
    + now apply IHtranslated.
Qed.

Lemma stable_ctx_inst_arguments Γ args telescope args' :
  ctx_inst Src Γ args telescope -> translate_list translate args = Some args' ->
  All2 stable args args'.
Proof.
  intros source translated. eapply stable_typed_arguments; [|exact translated].
  now apply ctx_inst_arguments_are_typable in source.
Qed.

Lemma stable_cstr_node_type Γ ind k md idecl cd u args result' :
  All_local_env (lift_typing1 Src) Γ ->
  declared_constructor Σ.1 (ind,k) md idecl cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst Src Γ args (List.rev (cstr_telescope ind md cd u)) ->
  translate (cstr_node_type ind md cd u args) = Some result' ->
  stable (cstr_node_type ind md cd u args) result'.
Proof.
  intros context declared instance args_typed translated.
  eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ subst_ok);
    [exact (conv_boundary_cstr_type_sorting (wfΣ:=wfΣ) context declared instance args_typed)|exact translated].
Qed.

Lemma stable_cstr_indices Γ ind k md idecl cd u indices' :
  All_local_env (lift_typing1 Src) Γ ->
  declared_constructor Σ.1 (ind,k) md idecl cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  translate_list translate (map (subst_instance_constr u) cd.(cstr_indices)) = Some indices' ->
  All2 stable (map (subst_instance_constr u) cd.(cstr_indices)) indices'.
Proof.
  intros context declared instance translated.
  pose proof (conv_boundary_cstr_conclusion (wfΣ:=wfΣ) context declared instance) as conclusion.
  unfold cstr_concl in conclusion.
  cbn [subst_instance_constr subst_instance_list] in conclusion.
  destruct (inversion_tInd conclusion) as [md0 [id0 [_ [_ [_ args]]]]].
  pose proof (ctx_inst_arguments_are_typable _ _ _ args) as typed.
  rewrite map_app in typed.
  eapply stable_typed_arguments; [exact (All_app typed).2|exact translated].
Qed.

End InstantiatedDeclarations.

(** ** Projection declarations *)

Section ProjectionDeclarations.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation stable := (stable_translation translate_tFix Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').

Lemma stable_reln Γ acc k :
  All2 stable acc acc -> All2 stable (reln acc k Γ) (reln acc k Γ).
Proof.
  induction Γ as [|[na [b|] A s] Γ ih] in acc, k |- *;
    intros entries; cbn [reln]; auto.
  apply ih. constructor; [apply stable_translation_rel|exact entries].
Qed.

Lemma stable_to_extended_list_k Γ k :
  All2 stable (to_extended_list_k Γ k) (to_extended_list_k Γ k).
Proof. unfold to_extended_list_k. apply stable_reln. constructor. Qed.

Lemma stable_projs ind npars u params params' sorts k :
  All2 stable params params' ->
  All2 stable (projs ind npars u params sorts k) (projs ind npars u params' sorts k).
Proof.
  intros entries. induction k; cbn [projs]; constructor; auto.
  apply stable_translation_proj; [exact entries|apply stable_translation_rel].
Qed.

Lemma stable_instantiated_projs ind npars ui params sorts k u :
  All2 stable (map (subst_instance_constr u) params) (map (subst_instance_constr u) params) ->
  All2 stable (map (subst_instance_constr u) (projs ind npars ui params sorts k))
    (map (subst_instance_constr u) (projs ind npars ui params sorts k)).
Proof.
  intros entries. induction k; cbn [projs map subst_instance_constr]; constructor; auto.
  apply stable_translation_proj; [exact entries|apply stable_translation_rel].
Qed.

(** The field context is instantiated before recovering its stability. *)
Lemma stable_projection_type_from_field md idecl mind i k pd d u field_type' translated_type :
  on_proj md idecl mind i k pd d ->
  stable (subst_instance_constr u d.(decl_type)) field_type' ->
  translate (subst_instance_constr u pd.(proj_type)) = Some translated_type ->
  stable (subst_instance_constr u pd.(proj_type)) translated_type.
Proof.
  intros projection field translated.
  pose proof (on_proj_type _ _ _ _ _ _ _ projection) as shape.
  cbn zeta in shape. rewrite shape, subst_instance_subst, subst_instance_lift in translated |- *.
  set (params := to_extended_list_k (smash_context [] md.(ind_params)) 1).
  set (calls := projs (mkInd mind i) md.(ind_npars) (abstract_ind_instance md)
    params (map proj_sort idecl.(ind_projs)) k).
  assert (calls_stable : All2 stable
    (map (subst_instance_constr u) calls) (map (subst_instance_constr u) calls)).
  { unfold calls. apply stable_instantiated_projs.
    change (All2 stable (map (subst_instance u) params) (map (subst_instance u) params)).
    unfold params. rewrite map_subst_instance_to_extended_list_k.
    apply stable_to_extended_list_k. }
  pose proof (stable_translation_subst translate_tFix Σ'
    (map (subst_instance_constr u) calls) (map (subst_instance_constr u) calls)
    0 _ _ (stable_translation_lift translate_tFix Σ' 1 k _ _ field) calls_stable) as computed.
  pose proof (stable_translation_result _ _ _ _ computed) as equation.
  change (translate (subst (map (subst_instance_constr u) calls) 0
    (lift 1 k (subst_instance_constr u d.(decl_type)))) = Some translated_type) in translated.
  rewrite equation in translated. injection translated as <-. exact computed.
Qed.

Lemma stable_projection_type_from_fields md idecl mind i cd k pd u fields' translated_type :
  on_projection md idecl mind i cd k pd ->
  stable_context translate_tFix Σ'
    (subst_instance u (smash_context [] (cd.(cstr_args) ++ md.(ind_params)))) fields' ->
  translate (subst_instance_constr u pd.(proj_type)) = Some translated_type ->
  stable (subst_instance_constr u pd.(proj_type)) translated_type.
Proof.
  unfold on_projection. intros projection fields translated.
  destruct (nth_error (smash_context [] (cd.(cstr_args) ++ md.(ind_params)))
    (context_assumptions cd.(cstr_args) - S k)) as [d|] eqn:lookup;
    [|contradiction].
  assert (instantiated_lookup : nth_error
    (subst_instance u (smash_context [] (cd.(cstr_args) ++ md.(ind_params))))
    (context_assumptions cd.(cstr_args) - S k) = Some (subst_instance u d)).
  { change (nth_error (map (subst_instance u)
      (smash_context [] (cd.(cstr_args) ++ md.(ind_params))))
      (context_assumptions cd.(cstr_args) - S k) = Some (subst_instance u d)).
    now rewrite nth_error_map, lookup. }
  destruct (All2_nth_error_Some _ _ fields instantiated_lookup) as [d' [_ declaration]].
  apply (stable_projection_type_from_field md idecl mind i k pd d u d'.(decl_type));
    [exact projection|exact (stable_decl_type _ _ _ _ declaration)|exact translated].
Qed.

Section TypedProjections.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc_source : GuardChecker}
  {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Context (Σ : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (subst_ok : @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix Σ Σ').

Lemma stable_declared_projection_type p md idecl cd pd u fields' translated_type :
  declared_projection Σ.1 p md idecl cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  translate_context translate
    (subst_instance u (smash_context [] (cd.(cstr_args) ++ md.(ind_params)))) = Some fields' ->
  translate (subst_instance_constr u pd.(proj_type)) = Some translated_type ->
  stable (subst_instance_constr u pd.(proj_type)) translated_type.
Proof.
  intros declared instance fields translated.
  destruct (on_declared_projection declared) as [_ [projection _]].
  eapply stable_projection_type_from_fields; [exact projection| |exact translated].
  eapply (@stable_context_intro translate_tFix Σ' pc cf gc_source Σ wfΣ subst_ok);
    [|exact fields].
  rewrite annotated_smash_instance.
  change (All_local_env (lift_typing1 (@typing cf gc_source Σ))
    (smash_context [] (subst_instance u (md.(ind_params) ,,, cd.(cstr_args))))).
  rewrite subst_instance_app_ctx.
  assert (original : All_local_env (lift_typing1 (@typing cf gc_source Σ))
    ([] ,,, cstr_telescope p.(proj_ind) md cd u)).
  { eapply (conv_boundary_cstr_telescope (wfΣ := wfΣ)); [exact localenv_nil|exact (proj1 declared)|exact instance]. }
  pose proof (annotated_wf_smash (wfΣ := wfΣ) original) as smashed.
  rewrite app_context_nil_l in smashed. exact smashed.
Qed.

End TypedProjections.
End ProjectionDeclarations.

(** ** Case analysis *)

Section CaseStability.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation stable := (stable_translation translate_tFix Σ').
Local Abbreviation contexts := (stable_context translate_tFix Σ').

Lemma stable_context_to_extended_list Γ Γ' k :
  contexts Γ Γ' ->
  All2 stable (to_extended_list_k Γ k) (to_extended_list_k Γ' k).
Proof.
  intro context.
  assert (same : to_extended_list_k Γ k = to_extended_list_k Γ' k).
  { unfold to_extended_list_k. eapply translate_reln. now apply stable_context_result. }
  rewrite same. apply stable_to_extended_list_k.
Qed.

Lemma stable_context_set_binder_names names Γ Γ' :
  contexts Γ Γ' -> contexts (map2 set_binder_name names Γ) (map2 set_binder_name names Γ').
Proof.
  intros context. induction context in names |- *; destruct names; cbn [map2]; constructor; try apply IHcontext.
  destruct x as [na [b|] A s], y as [na' [b'|] A' s'];
    destruct r as [name sort typed body]; cbn in *; try contradiction;
    subst na' s'; unfold set_binder_name; constructor; cbn; auto.
Qed.

Lemma stable_ind_predicate_context ind md md' idecl idecl' :
  contexts md.(ind_params) md'.(ind_params) ->
  contexts idecl.(ind_indices) idecl'.(ind_indices) ->
  md.(ind_universes) = md'.(ind_universes) ->
  idecl.(ind_name) = idecl'.(ind_name) ->
  idecl.(ind_sort) = idecl'.(ind_sort) ->
  idecl.(ind_relevance) = idecl'.(ind_relevance) ->
  contexts (ind_predicate_context ind md idecl) (ind_predicate_context ind md' idecl').
Proof.
  intros params indices universes name sort relevance.
  pose proof (stable_expand_lets_k_ctx _ _ _ _ _ _ 0 params indices) as expanded.
  change (contexts (expand_lets_ctx (ind_params md) (ind_indices idecl))
    (expand_lets_ctx (ind_params md') (ind_indices idecl'))) in expanded.
  unfold ind_predicate_context. constructor; [|exact expanded].
  rewrite <- name, <- sort, <- relevance, <- universes. apply stable_decl_ass.
  apply stable_translation_ind.
  change (All2 stable
    (to_extended_list_k (smash_context [] md.(ind_params) ,,,
      expand_lets_ctx md.(ind_params) idecl.(ind_indices)) 0)
    (to_extended_list_k (smash_context [] md'.(ind_params) ,,,
      expand_lets_ctx md'.(ind_params) idecl'.(ind_indices)) 0)).
  apply stable_context_to_extended_list.
  unfold app_context. apply stable_context_app; [exact expanded|].
  apply stable_smash_context; [constructor|exact params].
Qed.

Lemma stable_cstr_branch_context ind md md' cd cd' :
  contexts md.(ind_params) md'.(ind_params) ->
  contexts cd.(cstr_args) cd'.(cstr_args) ->
  contexts (cstr_branch_context ind md cd) (cstr_branch_context ind md' cd').
Proof.
  intros params fields. unfold cstr_branch_context, expand_lets_ctx.
  now apply stable_expand_lets_k_ctx.
Qed.

Lemma stable_case_motive predctx predctx' p p' :
  contexts predctx predctx' -> stable p.(preturn) p'.(preturn) -> p.(psort)=p'.(psort) ->
  stable (case_motive predctx p) (case_motive predctx' p').
Proof.
  intros context result sort. unfold case_motive. rewrite <- sort.
  apply stable_it_mkLambda_or_LetIn; [exact context|apply stable_translation_sort|exact result].
Qed.

Lemma stable_case_type predctx predctx' p p' indices indices' c c' :
  contexts predctx predctx' -> stable p.(preturn) p'.(preturn) -> p.(psort)=p'.(psort) ->
  All2 stable indices indices' -> stable c c' ->
  stable (case_type predctx p indices c) (case_type predctx' p' indices' c').
Proof.
  intros context result sort arguments scrutinee.
  unfold case_type. apply stable_mkApps.
  - now apply stable_case_motive.
  - rewrite <- sort. apply stable_app_spine; [exact context|apply stable_translation_sort|].
    apply All2_app; [exact arguments|constructor; [exact scrutinee|constructor]].
Qed.

Lemma stable_ind_predicate_context_instance ind md md' idecl idecl' u :
  contexts (subst_instance u md.(ind_params)) (subst_instance u md'.(ind_params)) ->
  contexts (subst_instance u idecl.(ind_indices)) (subst_instance u idecl'.(ind_indices)) ->
  md.(ind_universes) = md'.(ind_universes) ->
  idecl.(ind_name) = idecl'.(ind_name) ->
  idecl.(ind_sort) = idecl'.(ind_sort) ->
  idecl.(ind_relevance) = idecl'.(ind_relevance) ->
  contexts (subst_instance u (ind_predicate_context ind md idecl))
    (subst_instance u (ind_predicate_context ind md' idecl')).
Proof.
  intros params indices universes name sort relevance.
  unfold ind_predicate_context.
  change (contexts
    (vass {|binder_name := nNamed (ind_name idecl); binder_relevance := ind_relevance idecl|}
      (subst_instance_sort u idecl.(ind_sort))
      (tInd ind (subst_instance_instance u (abstract_instance md.(ind_universes)))
        (map (subst_instance_constr u) (to_extended_list
          (smash_context [] md.(ind_params) ,,, expand_lets_ctx md.(ind_params) idecl.(ind_indices)))))
      :: subst_instance u (expand_lets_ctx md.(ind_params) idecl.(ind_indices)))
    (vass {|binder_name := nNamed (ind_name idecl'); binder_relevance := ind_relevance idecl'|}
      (subst_instance_sort u idecl'.(ind_sort))
      (tInd ind (subst_instance_instance u (abstract_instance md'.(ind_universes)))
        (map (subst_instance_constr u) (to_extended_list
          (smash_context [] md'.(ind_params) ,,, expand_lets_ctx md'.(ind_params) idecl'.(ind_indices)))))
      :: subst_instance u (expand_lets_ctx md'.(ind_params) idecl'.(ind_indices)))).
  constructor.
  - rewrite <- name, <- sort, <- relevance, <- universes. apply stable_decl_ass.
    apply stable_translation_ind. rewrite !subst_instance_to_extended_list.
    change (All2 stable
      (to_extended_list_k (subst_instance u (smash_context [] md.(ind_params) ,,,
        expand_lets_ctx md.(ind_params) idecl.(ind_indices))) 0)
      (to_extended_list_k (subst_instance u (smash_context [] md'.(ind_params) ,,,
        expand_lets_ctx md'.(ind_params) idecl'.(ind_indices))) 0)).
    apply stable_context_to_extended_list.
    rewrite !subst_instance_app_ctx, !subst_instance_smash, !subst_instance_expand_lets_ctx.
    unfold app_context. apply stable_context_app.
    + unfold expand_lets_ctx. now apply stable_expand_lets_k_ctx.
    + apply stable_smash_context; [constructor|exact params].
  - rewrite !subst_instance_expand_lets_ctx. unfold expand_lets_ctx.
    now apply stable_expand_lets_k_ctx.
Qed.

Lemma stable_cstr_branch_context_instance ind md md' cd cd' u :
  contexts (subst_instance u md.(ind_params)) (subst_instance u md'.(ind_params)) ->
  contexts (subst_instance u cd.(cstr_args)) (subst_instance u cd'.(cstr_args)) ->
  contexts (subst_instance u (cstr_branch_context ind md cd))
    (subst_instance u (cstr_branch_context ind md' cd')).
Proof.
  intros params fields. unfold cstr_branch_context.
  rewrite !subst_instance_expand_lets_ctx. unfold expand_lets_ctx.
  now apply stable_expand_lets_k_ctx.
Qed.

Lemma stable_case_predicate_context ci md md' idecl idecl' p p' :
  contexts (subst_instance p.(puinst) (ind_predicate_context ci md idecl))
    (subst_instance p'.(puinst) (ind_predicate_context ci md' idecl')) ->
  All2 stable p.(pparams) p'.(pparams) ->
  forget_types p.(pcontext) = forget_types p'.(pcontext) ->
  contexts (case_predicate_context ci md idecl p) (case_predicate_context ci md' idecl' p').
Proof.
  intros canonical params names.
  unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  rewrite <- names. apply stable_context_set_binder_names.
  unfold inst_case_context. apply stable_context_subst; [now apply All2_rev|exact canonical].
Qed.

Lemma stable_case_branch_context ci md md' cd cd' p p' (b b' : branch term) :
  contexts (subst_instance p.(puinst) (cstr_branch_context ci md cd))
    (subst_instance p'.(puinst) (cstr_branch_context ci md' cd')) ->
  All2 stable p.(pparams) p'.(pparams) ->
  forget_types b.(bcontext) = forget_types b'.(bcontext) ->
  contexts (case_branch_context ci md p (forget_types b.(bcontext)) cd)
    (case_branch_context ci md' p' (forget_types b'.(bcontext)) cd').
Proof.
  intros canonical params names.
  unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  rewrite <- names. apply stable_context_set_binder_names.
  unfold inst_case_context. apply stable_context_subst; [now apply All2_rev|exact canonical].
Qed.

Lemma stable_case_branch_type ci md md' idecl idecl' p p' b b' motive motive' i cd cd' :
  contexts (case_branch_context ci md p (forget_types b.(bcontext)) cd)
    (case_branch_context ci md' p' (forget_types b'.(bcontext)) cd') ->
  contexts (case_predicate_context ci md idecl p) (case_predicate_context ci md' idecl' p') ->
  contexts (subst_instance p.(puinst) md.(ind_params)) (subst_instance p'.(puinst) md'.(ind_params)) ->
  All2 stable (map (subst_instance_constr p.(puinst)) cd.(cstr_indices))
    (map (subst_instance_constr p'.(puinst)) cd'.(cstr_indices)) ->
  All2 stable p.(pparams) p'.(pparams) ->
  All2 stable (to_extended_list cd.(cstr_args)) (to_extended_list cd'.(cstr_args)) ->
  stable motive motive' -> #|cd.(cstr_args)| = #|cd'.(cstr_args)| ->
  p.(puinst) = p'.(puinst) -> p.(psort) = p'.(psort) ->
  let source_branch := case_branch_type ci md idecl p b motive i cd in
  let target_branch := case_branch_type ci md' idecl' p' b' motive' i cd' in
  contexts source_branch.1 target_branch.1 × stable source_branch.2 target_branch.2.
Proof.
  intros branch_context predicate_context params_context indices params variables head length instance sort.
  split; [exact branch_context|].
  unfold case_branch_type, case_branch_type_gen. cbn [snd].
  rewrite <- length. apply stable_mkApps.
  - now apply stable_translation_lift.
  - rewrite <- sort. apply stable_app_spine.
    + now apply stable_context_lift.
    + apply stable_translation_sort.
    + apply All2_app.
      * apply All2_map. apply All2_map.
        eapply All2_impl; [exact indices|].
        intros x y stable_index.
        apply stable_translation_subst; [|now apply All2_rev].
        now apply stable_expand_lets_k.
      * constructor; [|constructor]. rewrite <- instance. apply stable_translation_construct.
        apply All2_app; [|exact variables]. apply All2_map.
        eapply All2_impl; [exact params|]. intros x y stable_param.
        now apply stable_translation_lift.
Qed.

End CaseStability.

(** ** Case projections *)

Section CaseProjections.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation stable := (stable_translation translate_tFix Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').

Lemma stable_projection_case ci params params' indices indices' s u pctx pctx' ret ret'
    c c' bctx bctx' n :
  All2 stable params params' -> All2 stable indices indices' ->
  translate_context translate pctx = Some pctx' ->
  translate_context translate bctx = Some bctx' ->
  stable ret ret' -> stable c c' ->
  stable (tCase ci (mk_predicate params indices s u pctx ret) c [mk_branch bctx (tRel n)])
    (tCase ci (mk_predicate params' indices' s u pctx' ret') c' [mk_branch bctx' (tRel n)]).
Proof.
  intros parameters indices_stable eP eB result scrutinee σ σ' compatible.
  pose proof (translate_list_length _ _ _ eP) as p_length.
  pose proof (translate_list_length _ _ _ eB) as b_length.
  cbn [inst map_predicate_shift map_branch_shift inst_predicate inst_branches
    pparams pindices psort puinst pcontext preturn bcontext bbody].
  unfold map_predicate_shift, map_branch_shift.
  cbn [pparams pindices psort puinst pcontext preturn bcontext bbody].
  rewrite <- p_length, <- b_length.
  cbn [translate_term].
  unfold translate_predicate. cbn [pparams pindices pcontext preturn psort puinst].
  rewrite (stable_translation_list_inst _ _ _ _ _ _ parameters compatible),
    (stable_translation_list_inst _ _ _ _ _ _ indices_stable compatible), eP.
  rewrite (result (up #|pctx| σ) (up #|pctx| σ')
    (translation_stable_under_renaming_up _ _ _ _ _ compatible)).
  rewrite (scrutinee σ σ' compatible).
  unfold translate_branches, translate_list, translate_branch. cbn [map map_option_out bcontext bbody].
  rewrite eB.
  pose proof (stable_translation_rel translate_tFix Σ' n
    (up #|bctx| σ) (up #|bctx| σ')
    (translation_stable_under_renaming_up _ _ _ _ _ compatible)) as branch.
  now rewrite branch.
Qed.

Lemma stable_make_projections ci c c' params params' indices indices' u
    pctx pctx' bctx bctx' ctx ctx' fields fields' :
  stable c c' -> All2 stable params params' -> All2 stable indices indices' ->
  translate_context translate pctx = Some pctx' ->
  translate_context translate bctx = Some bctx' ->
  #|ctx| = #|ctx'| -> stable_context translate_tFix Σ' fields fields' ->
  All2 stable (make_projections ci c params indices u pctx bctx ctx fields)
    (make_projections ci c' params' indices' u pctx' bctx' ctx' fields').
Proof.
  intros scrutinee parameters indices_stable pctx_at bctx_at ctx_length declarations.
  pose proof (translate_list_length _ _ _ pctx_at) as pctx_length.
  induction declarations as [|d d' fields fields' declaration remaining ih];
    [constructor|].
  destruct d as [na [b|] A ds], d' as [na' [b'|] A' ds'];
    destruct declaration as [name sort typed body];
    cbn [decl_name decl_sort decl_type decl_body] in name, sort, typed, body; try contradiction;
    subst na' ds'; cbn [make_projections decl_body decl_type decl_sort]; [exact ih|].
  constructor; [|exact ih].
  rewrite <- ctx_length, <- (stable_context_length _ _ _ _ remaining), <- pctx_length.
  apply stable_projection_case; auto.
  apply stable_translation_lift.
  apply stable_translation_subst; [|exact ih].
  now apply stable_expand_lets_k.
Qed.

End CaseProjections.

(** ** Case typing *)

Section CaseContexts.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation contexts := (stable_context translate_tFix Σ').

Lemma stable_context_upto_names_result Γ Δ Δ' Γ' :
  eq_context_upto_names Γ Δ -> contexts Δ Δ' ->
  translate_context translate Γ = Some Γ' -> contexts Γ Γ'.
Proof.
  intros names canonical translated.
  assert (own_names : forall Γ, map2 set_binder_name (map decl_name Γ) Γ = Γ).
  { intro context. induction context; [reflexivity|]. cbn [map map2].
    destruct a; cbn [set_binder_name]. now rewrite IHcontext. }
  pose proof (eq_context_upto_names_map2_set_binder_name_eq
    (map decl_name Γ) Γ Δ names) as renamed.
  rewrite own_names in renamed.
  pose proof (stable_context_set_binder_names translate_tFix Σ'
    (map decl_name Γ) Δ Δ' canonical) as stable.
  rewrite <- renamed in stable.
  pose proof (stable_context_result _ _ _ _ stable) as result.
  rewrite result in translated. injection translated as <-. exact stable.
Qed.
Section TypedMotive.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc_source : GuardChecker}.
Context (Σ : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (subst_ok : @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix Σ Σ').

Lemma compile_typed_case_motive Γ predctx predctx' p p' ps :
  @typing cf gc_source Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  contexts predctx predctx' ->
  translate_predicate translate p = Some p' ->
  translate (case_motive predctx p) = Some (case_motive predctx' p').
Proof.
  intros typed context predicate.
  unfold translate_predicate in predicate.
  destruct (translate_list translate p.(pparams)), (translate_list translate p.(pindices)),
    (translate_context translate p.(pcontext)), (translate p.(preturn)) eqn:result;
    try discriminate. injection predicate as <-.
  apply stable_translation_result. apply stable_case_motive;
    [exact context| |reflexivity].
  eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ subst_ok); eassumption.
Qed.

Lemma compile_typed_case_type Γ predctx predctx' p p' ps indices indices' c c' C :
  @typing cf gc_source Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  contexts predctx predctx' ->
  All (fun t => ∑ T, @typing cf gc_source Σ Γ t T) indices ->
  @typing cf gc_source Σ Γ c C ->
  translate_predicate translate p = Some p' ->
  translate_list translate indices = Some indices' -> translate c = Some c' ->
  translate (case_type predctx p indices c) = Some (case_type predctx' p' indices' c').
Proof.
  intros typed context arguments scrutinee predicate translated_indices translated_c.
  unfold translate_predicate in predicate.
  destruct (translate_list translate p.(pparams)), (translate_list translate p.(pindices)),
    (translate_context translate p.(pcontext)), (translate p.(preturn)) eqn:result;
    try discriminate. injection predicate as <-.
  apply stable_translation_result. apply stable_case_type;
    [exact context| |reflexivity| |].
  - eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ subst_ok); eassumption.
  - apply translate_list_as_All2 in translated_indices. induction translated_indices.
    + constructor.
    + inversion arguments as [|? ? [T head] tail]; subst. constructor.
      * eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ subst_ok); eassumption.
      * now apply IHtranslated_indices.
  - eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ subst_ok); eassumption.
Qed.

End TypedMotive.
End CaseContexts.

(** ** Case declarations *)
Section CaseDeclarationStability.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source : GuardChecker} {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (declaration_subst : forall kn md, declared_minductive Σ.1 kn md ->
    @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix (Σ.1, ind_universes md) Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation contexts := (stable_context translate_tFix Σ').
Lemma stable_declared_ind_contexts ind md idecl params' indices' :
  declared_inductive Σ.1 ind md idecl ->
  translate_context translate md.(ind_params) = Some params' ->
  translate_context translate idecl.(ind_indices) = Some indices' ->
  contexts md.(ind_params) params' × contexts idecl.(ind_indices) indices'.
Proof.
  intros declared params indices.
  pose proof (conv_boundary_ind_telescope_decl (Σ := Σ) (wfΣ := wfΣ) declared) as local.
  pose proof (All_local_env_app_inv local) as [parameters index_context].
  split.
  - exact (@stable_context_intro translate_tFix Σ' pc cf gc_source (Σ.1, ind_universes md) wfΣ
      (declaration_subst _ _ (proj1 declared)) _ _ parameters params).
  - exact (@stable_context_intro_under pc cf gc_source
      translate_tFix (Σ.1, ind_universes md) Σ' wfΣ
      (declaration_subst _ _ (proj1 declared)) _ _ _ local indices).
Qed.
Lemma stable_declared_cstr_contexts ind k md idecl cd params' args' :
  declared_constructor Σ.1 (ind,k) md idecl cd ->
  translate_context translate md.(ind_params) = Some params' ->
  translate_context translate cd.(cstr_args) = Some args' ->
  contexts md.(ind_params) params' × contexts cd.(cstr_args) args'.
Proof.
  intros declared params args.
  pose proof (conv_boundary_cstr_telescope_decl (Σ := Σ) (wfΣ := wfΣ) declared) as local.
  pose proof (All_local_env_app_inv local) as [parameters arguments].
  split.
  - exact (@stable_context_intro translate_tFix Σ' pc cf gc_source (Σ.1, ind_universes md) wfΣ
      (declaration_subst _ _ (proj1 (proj1 declared))) _ _ parameters params).
  - exact (@stable_context_intro_under pc cf gc_source
      translate_tFix (Σ.1, ind_universes md) Σ' wfΣ
      (declaration_subst _ _ (proj1 (proj1 declared))) _ _ _ local args).
Qed.
Context (subst_ok : @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix Σ Σ').

Lemma stable_declared_ind_contexts_instance Γ ind md idecl u params' indices' :
  All_local_env (lift_typing1 (@typing cf gc_source Σ)) Γ ->
  declared_inductive Σ.1 ind md idecl ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  translate_context translate (subst_instance u md.(ind_params)) = Some params' ->
  translate_context translate (subst_instance u idecl.(ind_indices)) = Some indices' ->
  contexts (subst_instance u md.(ind_params)) params' ×
  contexts (subst_instance u idecl.(ind_indices)) indices'.
Proof.
  intros source_context declared instance params indices.
  pose proof (conv_boundary_ind_telescope (wfΣ:=wfΣ) source_context declared instance).1 as local.
  unfold ind_telescope in local. rewrite subst_instance_app_ctx, app_context_assoc in local.
  pose proof (All_local_env_app_inv local).1 as parameters.
  split.
  - exact (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ subst_ok _ _ _ parameters params).
  - exact (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ subst_ok _ _ _ local indices).
Qed.

Lemma stable_declared_cstr_contexts_instance Γ ind k md idecl cd u params' args' :
  All_local_env (lift_typing1 (@typing cf gc_source Σ)) Γ ->
  declared_constructor Σ.1 (ind,k) md idecl cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  translate_context translate (subst_instance u md.(ind_params)) = Some params' ->
  translate_context translate (subst_instance u cd.(cstr_args)) = Some args' ->
  contexts (subst_instance u md.(ind_params)) params' ×
  contexts (subst_instance u cd.(cstr_args)) args'.
Proof.
  intros source_context declared instance params args.
  pose proof (conv_boundary_cstr_telescope (wfΣ:=wfΣ) source_context declared instance) as local.
  unfold cstr_telescope in local. rewrite app_context_assoc in local.
  pose proof (All_local_env_app_inv local).1 as parameters.
  split.
  - exact (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ subst_ok _ _ _ parameters params).
  - exact (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ subst_ok _ _ _ local args).
Qed.

End CaseDeclarationStability.

(** * Typing compiled definitions and unfolding recursive calls *)

Module Export FixpointCompilation.

Section FixpointTyping.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation target_typing := (@typing cf gc_target Σ').
Local Abbreviation compiled := (@typed_translated_members cf gc_target translate_tFix Σ').

Lemma compiled_fixpoint_typing Γ' defs defs' i d :
  translate_mfixpoint translate defs = Some defs' ->
  compiled Γ' defs' ->
  nth_error defs i = Some d ->
  ∑ out ty, (translate (tFix defs i) = Some out) × (translate d.(dtype) = Some ty)
    × target_typing Γ' out ty.
Proof.
  intros hdefs compiled hi.
  destruct (translate_mfixpoint_nth _ _ _ _ _ hdefs hi) as [d' [hi' hd']].
  destruct (Alli_nth_error _ _ _ _ _ _ compiled hi') as [out [hout hty]].
  exists out, d'.(dtype).
  rewrite (translate_term_tFix _ _ _ _ _ hdefs).
  exact (hout, ((translate_def_inv _ _ _ hd').1, hty)).
Qed.

End FixpointTyping.

Section Unfolding.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Context (Σ Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation source_typing := (@typing cf gc_source Σ).
Local Abbreviation target_typing := (@typing cf gc_target Σ').
Local Abbreviation target_conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').

Context {pc : PositivityCriterion} {stable : @PositivityStable pc}
  {gcc_target : @GuardCheckerCorrect cf gc_target}
  (wfΣ' : @wf pc cf gc_target Σ'.1).

(** Once the structural argument has been supplied, each further application
    preserves the comparison at the type assigned to that application. *)
Local Lemma extend_unfolding Γ Γ' source compiled unfolded position structural :
  (forall args args' T T',
    translate_spine translate args = Some args' ->
    source_typing Γ (mkApps source args) T ->
    target_typing Γ' (mkApps compiled args') T' ->
    nth_error args position = Some structural ->
    #|args| = S position ->
    target_conv Γ' (mkApps compiled args') (mkApps unfolded args') T') ->
  forall args args' T T',
    translate_spine translate args = Some args' ->
    source_typing Γ (mkApps source args) T ->
    target_typing Γ' (mkApps compiled args') T' ->
    nth_error args position = Some structural ->
    target_conv Γ' (mkApps compiled args') (mkApps unfolded args') T'.
Proof.
  intros prefix args. induction args as [|a args ih] using list_rect_rev;
    intros args' T T' translated src tgt selected.
  - destruct position; discriminate.
  - destruct (lt_dec position #|args|) as [before|last].
    + unfold translate_spine in translated. apply translate_list_as_All2 in translated.
      destruct (All2_app_inv_l _ _ _ _ _ _ translated)
        as [spine [tail [-> [hspine htail]]]].
      inversion htail as [|? arg' ? rest _ remaining]; subst.
      inversion remaining; subst.
      rewrite mkApps_app in src, tgt. rewrite !mkApps_app. cbn [mkApps mkApp] in src, tgt |- *.
      destruct (inversion_App_parts src) as [_ [_ [src_head _]]].
      destruct (inversion_App_parts tgt) as [dom [cod [tgt_head argument]]].
      rewrite nth_error_app_lt in selected by exact before.
      eapply (conversion_retype wfΣ'); [|exact tgt].
      eapply conv_App.
      * apply eq_binder_annot_refl.
      * apply eq_sort_refl.
      * exact (typing_wf_sort wfΣ' (conv_boundary_vass_typ dom)).
      * apply eq_sort_refl.
      * exact (typing_wf_sort wfΣ' cod).
      * exact dom.
      * apply conv_Refl. exact (conv_boundary_vass_typ dom).
      * now apply conv_Refl.
      * eapply ih; [apply translate_list_as_All2; exact hspine|exact src_head|exact tgt_head|exact selected].
      * now apply conv_Refl.
    + eapply prefix; [exact translated|exact src|exact tgt|exact selected|].
      pose proof (nth_error_Some_length selected) as bound.
      rewrite List.length_app, Nat.add_1_r in bound |- *.
      f_equal. apply Nat.le_antisymm; [now apply Nat.nlt_ge|now apply Nat.lt_succ_r].
Qed.

(** Every recursive call in the unfolding substitution comes from this
    same typed block. Its lift equation uses the typing of the declarations
    and the local lift law, even before selecting a particular member. *)
Local Lemma recursive_calls_lift
    (wfΣ : @wf pc cf gc_source Σ.1)
    (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ')
    Γ mfix translated_mfix :
  @typed_fixpoint_block cf gc_source Σ Γ mfix ->
  translate_mfixpoint translate mfix = Some translated_mfix ->
  All (fun t => forall n k t', translate t = Some t' ->
    translate (lift n k t) = Some (lift n k t')) (fix_subst mfix).
Proof.
  intros source translated.
  pose proof (compilation_fixpoint_lift _ _ _ spec) as stable_lift.
  assert (members : tFixProp (lift_compatible translate_tFix Σ')
    (lift_compatible translate_tFix Σ') mfix).
  { destruct source as [_ _ types bodies _].
    apply In_All. intros d member.
    destruct (In_nth_error _ _ member) as [focus hi].
    destruct (nth_error_all hi (All_def_type_of_c types)) as [_ [s [typed _]]].
    destruct (nth_error_all hi (All_def_body_of_c bodies)) as [body _].
    split.
    - exact (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ _ _ _ wfΣ stable_lift typed).
    - exact (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ _ _ _ wfΣ stable_lift body). }
  unfold fix_subst. generalize #|mfix|. intro count.
  induction count; constructor; auto.
  intros n k t' success.
  rewrite (translate_term_tFix _ _ _ _ _ translated) in success.
  cbn [lift translate_term].
  rewrite (translate_lift_defs _ _ _ _ _ _ _ members translated).
  unfold translate_mfixpoint in translated.
  rewrite (translate_list_length _ _ _ translated).
  exact (stable_lift Γ mfix translated_mfix count t' n k source translated success).
Qed.

Lemma compiled_fixpoint_unfolding
    (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ')
    (wfΣ : @wf pc cf gc_source Σ.1)
    Γ Γ' defs defs' i args args' narg fn arg Targ T T' out :
  translate_context translate Γ = Some Γ' ->
  translate_mfixpoint translate defs = Some defs' ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  @translated_fixpoint_block cf gc_target Σ' Γ' defs' ->
  translate_spine translate args = Some args' ->
  typed_translated_members translate_tFix Σ' Γ' defs' ->
  translate_tFix Σ' defs' i = Some out ->
  source_typing Γ (mkApps (tFix defs i) args) T ->
  unfold_fix defs i = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg ->
  source_typing Γ arg.(aa_arg) Targ ->
  is_relevant (fun _ => source_typing) Σ Γ Targ ->
  translate T = Some T' ->
  target_typing Γ' (mkApps out args') T' ->
  ∑ reduct, (translate (mkApps fn args) = Some reduct)
    × target_conv Γ' (mkApps out args') reduct T'.
Proof.
  intros hΓ hdefs source block hargs compiled hout hsrc hunfold hcon harg htarg hrel hT ht.
  pose proof hunfold as hstep.
  unfold unfold_fix in hunfold.
  destruct (nth_error defs i) as [d|] eqn:hi; try discriminate.
  injection hunfold as <- <-.
  destruct (translate_mfixpoint_nth _ _ _ _ _ hdefs hi) as [d' [hi' hd']].
  assert (hresult : forall j, j < #|defs| -> ∑ t, translate_tFix Σ' defs' j = Some t).
  { intros j hj.
    destruct (nth_error defs j) as [dj|] eqn:hj'.
    - destruct (translate_mfixpoint_nth _ _ _ _ _ hdefs hj') as [dj' [hj'' _]].
      destruct (Alli_nth_error _ _ _ _ _ _ compiled hj'') as [t [ht' _]].
      exists t. exact ht'.
    - exfalso. apply nth_error_None in hj'. exact ((proj1 (Nat.lt_nge _ _) hj) hj'). }
  destruct (translate_term_fix_subst _ _ _ _ hdefs hresult) as [values hvalues].
  exists (mkApps (subst0 values d'.(dbody)) args'). split.
  - apply translate_term_mkApps; auto.
    pose proof (typed_fixpoint_block_bodies _ _ _ source) as bodies.
    destruct (nth_error_all hi (All_def_body_of_c bodies)) as [body _].
    exact (@translate_typed_substitution pc cf gc_source translate_tFix Σ'
      _ _ hvalues (recursive_calls_lift wfΣ spec _ _ _ source hdefs)
      Σ wfΣ _ _ _ body (compilation_fixpoint_substitution _ _ _ spec)
      0 _ (translate_def_inv _ _ _ hd').2.1).
  - eapply extend_unfolding; [|exact hargs|exact hsrc|exact ht|exact harg].
    intros spine spine' U U' translated src tgt selected length.
    assert (constructor_at : is_constructor (rarg d) (map aa_arg spine) = true).
    { unfold is_constructor in hcon |- *. rewrite nth_error_map, harg in hcon.
      now rewrite nth_error_map, selected. }
    exact (compilation_fixpoint_unfolding _ _ _ spec Γ Γ' defs defs' i spine spine'
      _ _ arg Targ U U' out d' values hΓ hdefs source block compiled translated hi' hout hvalues
      src hstep constructor_at selected htarg hrel length tgt).
Qed.
End Unfolding.

Section TypingTheFixpoint.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Context (Σ Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation target_typing := (@typing cf gc_target Σ').

Definition translated_typing Γ t T : Type :=
  forall Γ', translate_context translate Γ = Some Γ' ->
    ∑ t' T', (translate t = Some t') × (translate T = Some T') × target_typing Γ' t' T'.

Lemma translated_typing_at Γ Γ' t T t' T' :
  translate_context translate Γ = Some Γ' -> translate t = Some t' -> translate T = Some T' ->
  translated_typing Γ t T -> target_typing Γ' t' T'.
Proof.
  intros hΓ ht hT ih.
  destruct (ih _ hΓ) as [u [U [hu [hU hty]]]].
  rewrite ht in hu. rewrite hT in hU.
  injection hu as <-. injection hU as <-. exact hty.
Defined.

Lemma translate_fixpoint_types Γ Γ' defs defs' :
  translate_context translate Γ = Some Γ' ->
  translate_mfixpoint translate defs = Some defs' ->
  All (on_def_type (lift_typing1 translated_typing) Γ) defs ->
  All_def_type_c target_typing Γ' defs'.
Proof.
  intros hΓ hdefs hs.
  unfold translate_mfixpoint in hdefs. apply translate_list_as_All2 in hdefs.
  induction hdefs; [constructor|].
  inversion hs as [|? ? hhead htail]; subst.
  destruct hhead as [_ [s [ih [hmeta]]]].
  destruct (translate_def_inv _ _ _ r) as [hty [_ [hna [hds _]]]].
  eapply (@All_def_type_c_cons _ _ _ s _).
  - constructor. split.
    + exact (eq_trans (eq_sym hds) (proj1 hmeta)).
    + exact (eq_rect _ (fun na => isSortRel s (binder_relevance na)) (proj2 hmeta) _ hna).
  - exact (translated_typing_at _ _ _ (tSort s) _ _ hΓ hty eq_refl ih).
  - exact (IHhdefs htail).
Qed.

Lemma typed_signatures_lift {pc : PositivityCriterion} Γ mfix
    (wfΣ : @wf pc cf gc_source Σ.1)
    (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ') :
  @typed_fixpoint_block cf gc_source Σ Γ mfix ->
  signatures_lift translate_tFix Σ' mfix.
Proof.
  intros [_ _ types _ _].
  eapply All_impl; [exact (All_def_type_of_c types)|].
  intros d [_ [s [typed _]]].
  exact (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ _ _ _ wfΣ
    (compilation_fixpoint_lift _ _ _ spec) typed).
Qed.

Local Lemma translate_fixpoint_bodies_in Γ Γ' Δ Δ' defs defs' :
  signatures_lift translate_tFix Σ' defs ->
  translate_context translate (Γ ,,, Δ) = Some (Γ' ,,, Δ') ->
  #|Δ| = #|Δ'| ->
  translate_mfixpoint translate defs = Some defs' ->
  All (on_def_body (lift_typing1 translated_typing) Δ Γ) defs ->
  All_def_body_c target_typing Δ' Γ' defs'.
Proof.
  intros lift_ok hΓ hlen hdefs hs.
  unfold translate_mfixpoint in hdefs. apply translate_list_as_All2 in hdefs.
  induction hdefs; [constructor|].
  inversion lift_ok as [|? ? head tail]; subst.
  inversion hs as [|? ? hhead htail]; subst.
  destruct hhead as [ih [s [ihsort [hmeta]]]].
  destruct (translate_def_inv _ _ _ r) as [hty [hbody [hna _]]].
  pose proof (head #|Δ| 0 _ hty) as hlift.
  rewrite hlen in hlift.
  eapply (@All_def_body_c_cons _ _ _ _ s _).
  - constructor. split; [exact I|].
    exact (eq_rect _ (fun na => isSortRel s (binder_relevance na)) (proj2 hmeta) _ hna).
  - eapply translated_typing_at; [exact hΓ|exact hbody|exact hlift|].
    now rewrite <- hlen.
  - eapply (translated_typing_at _ _ _ (tSort s)); [exact hΓ|exact hlift|reflexivity|].
    now rewrite <- hlen.
  - exact (IHhdefs tail htail).
Qed.

Lemma translate_fixpoint_bodies Γ Γ' defs defs' :
  signatures_lift translate_tFix Σ' defs ->
  translate_context translate Γ = Some Γ' ->
  translate_mfixpoint translate defs = Some defs' ->
  All (on_def_body (lift_typing1 translated_typing) (fix_context defs) Γ) defs ->
  All_def_body_c target_typing (fix_context defs') Γ' defs'.
Proof.
  intros lift_ok hΓ hdefs hs.
  eapply translate_fixpoint_bodies_in; [exact lift_ok| | |exact hdefs|exact hs].
  - apply translate_context_app; [exact hΓ|].
    now apply translate_fix_context.
  - rewrite !fix_context_length. exact (translate_list_length _ _ _ hdefs).
Qed.

Lemma translate_fixpoint_rule
    (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ')
    {pc : PositivityCriterion} (wfΣ : @wf pc cf gc_source Σ.1)
    Γ Γ' defs defs' :
  translate_context translate Γ = Some Γ' ->
  translate_mfixpoint translate defs = Some defs' ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  All_local_env (lift_typing1 target_typing) Γ' ->
  All (on_def_type (lift_typing1 translated_typing) Γ) defs ->
  All (on_def_body (lift_typing1 translated_typing) (fix_context defs) Γ) defs ->
  typed_translated_members translate_tFix Σ' Γ' defs'.
Proof.
  intros hΓ hdefs hsrc hwf hty hbody.
  pose proof (typed_signatures_lift _ _ wfΣ spec hsrc) as lift_ok.
  assert (htypes' : All_def_type_c target_typing Γ' defs').
  { eapply translate_fixpoint_types; eassumption. }
  assert (hbodies' : All_def_body_c target_typing (fix_context defs') Γ' defs').
  { eapply translate_fixpoint_bodies; eassumption. }
  exact (compilation_fixpoint_typing _ _ _ spec Γ Γ' defs defs'
    hΓ hdefs hsrc (Build_translated_fixpoint_block _ _ _ hwf htypes' hbodies')).
Qed.

Lemma translate_mfixpoint_defined Γ Γ' Δ Δ' defs :
  translate_context translate Γ = Some Γ' ->
  translate_context translate (Γ ,,, Δ) = Some Δ' ->
  All (on_def_type (lift_typing1 translated_typing) Γ) defs ->
  All (on_def_body (lift_typing1 translated_typing) Δ Γ) defs ->
  ∑ defs', translate_mfixpoint translate defs = Some defs'.
Proof.
  intros hΓ hΔ htypes hbodies.
  pose proof (All_mix htypes hbodies) as both. clear htypes hbodies.
  induction both as [|d defs [hd hb] hds ih].
  - exists []. reflexivity.
  - destruct hd as [_ [s [ity _]]], hb as [ibody _].
    destruct (ity _ hΓ) as [ty' [u [hty _]]].
    destruct (ibody _ hΔ) as [body' [U [hbody _]]].
    destruct ih as [defs' hdefs'].
    exists (map_def (fun _ => ty') (fun _ => body') d :: defs').
    unfold translate_mfixpoint, translate_list in *. cbn [map map_option_out].
    unfold translate_def at 1.
    change (translate d.(dtype) = Some ty') in hty.
    change (translate d.(dbody) = Some body') in hbody.
    now rewrite hty, hbody, hdefs'.
Qed.

Lemma translate_type_Fix
    (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ')
    {pc : PositivityCriterion} (wfΣ : @wf pc cf gc_source Σ.1)
    Γ Γ' Δ' defs i d :
  translate_context translate Γ = Some Γ' ->
  translate_context translate (Γ ,,, fix_context defs) = Some Δ' ->
  All_local_env (lift_typing1 target_typing) Γ' ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  All (on_def_type (lift_typing1 translated_typing) Γ) defs ->
  All (on_def_body (lift_typing1 translated_typing) (fix_context defs) Γ) defs ->
  nth_error defs i = Some d ->
  (∑ out ty, (translate (tFix defs i) = Some out) × (translate d.(dtype) = Some ty)
    × target_typing Γ' out ty)
  × (∑ defs', (translate_mfixpoint translate defs = Some defs')
    × typed_translated_members translate_tFix Σ' Γ' defs').
Proof.
  intros hΓ hΔ hwf hs htypes hbodies hi.
  destruct (translate_mfixpoint_defined _ _ _ _ _ hΓ hΔ htypes hbodies) as [defs' hdefs].
  pose proof (translate_fixpoint_rule spec wfΣ _ _ _ _ hΓ hdefs hs hwf htypes hbodies) as compiled.
  split.
  - eapply compiled_fixpoint_typing; eassumption.
  - exists defs'. exact (hdefs, compiled).
Qed.
End TypingTheFixpoint.

End FixpointCompilation.

(** * Contexts and ordinary typing rules *)

Module Export TypingRules.

Section Contexts.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation wfl := (All_local_env (lift_typing1 Ty)).

Lemma translate_vass Γ Γ' na s A A' :
  translate_context translate Γ = Some Γ' -> translate A = Some A' ->
  translate_context translate (Γ ,, vass na s A) = Some (Γ' ,, vass na s A').
Proof.
  intros hΓ hA.
  apply translate_list_as_All2 in hΓ. apply translate_list_as_All2.
  constructor; [|exact hΓ].
  unfold translate_decl, translate_optional. cbn. now rewrite hA.
Qed.

Lemma translate_vdef Γ Γ' na s b b' A A' :
  translate_context translate Γ = Some Γ' -> translate A = Some A' -> translate b = Some b' ->
  translate_context translate (Γ ,, vdef na s b A) = Some (Γ' ,, vdef na s b' A').
Proof.
  intros hΓ hA hb.
  apply translate_list_as_All2 in hΓ. apply translate_list_as_All2.
  constructor; [|exact hΓ].
  unfold translate_decl, translate_optional. cbn. now rewrite hA, hb.
Qed.

Lemma translate_assumption Γ Γ' (na : aname) s A :
  translate_context translate Γ = Some Γ' ->
  lift_typing1 Pt Γ (j_vass_s na A s) ->
  ∑ A', (translate A = Some A') × lift_typing1 Ty Γ' (j_vass_s na A' s).
Proof.
  intros hΓ [_ [u [ih meta]]].
  destruct (ih _ hΓ) as [A' [T' [hA [hT hty]]]].
  change (Some (tSort u) = Some T') in hT. injection hT as <-.
  exists A'. exact (hA, (tt, (u; (hty, meta)))).
Defined.

Lemma translate_definition Γ Γ' (na : aname) s b A :
  translate_context translate Γ = Some Γ' ->
  lift_typing1 Pt Γ (Judge (Some b) A (Some s) (Some na.(binder_relevance))) ->
  ∑ A' b', (translate A = Some A') × (translate b = Some b')
    × lift_typing1 Ty Γ' (Judge (Some b') A' (Some s) (Some na.(binder_relevance))).
Proof.
  intros hΓ [ihb [u [ihA meta]]].
  destruct (ihA _ hΓ) as [A' [T' [hA [hT hty]]]].
  change (Some (tSort u) = Some T') in hT. injection hT as <-.
  destruct (ihb _ hΓ) as [b' [B' [hb [hB hbty]]]].
  change (translate A = Some B') in hB. change (translate A = Some A') in hA.
  rewrite hA in hB. injection hB as <-.
  exists A', b'. exact (hA, (hb, (hbty, (u; (hty, meta))))).
Defined.

Lemma translate_local_env Γ :
  All_local_env (lift_typing1 Pt) Γ ->
  ∑ Γ', (translate_context translate Γ = Some Γ') × wfl Γ'.
Proof.
  induction 1 as [|Γ na s A _ [Γ' [hΓ hwf]] hA|Γ na s b A _ [Γ' [hΓ hwf]] hA].
  - exists []. exact (eq_refl, localenv_nil).
  - destruct (translate_assumption _ _ _ _ _ hΓ hA) as [A' [hA' hty]].
    exists (Γ' ,, vass na s A').
    exact (translate_vass _ _ _ _ _ _ hΓ hA', localenv_cons_abs hwf hty).
  - destruct (translate_definition _ _ _ _ _ _ hΓ hA) as [A' [b' [hA' [hb' hty]]]].
    exists (Γ' ,, vdef na s b' A').
    exact (translate_vdef _ _ _ _ _ _ _ _ hΓ hA' hb', localenv_cons_def hwf hty).
Defined.

Lemma translate_local_env_at Γ Γ' :
  All_local_env (lift_typing1 Pt) Γ ->
  translate_context translate Γ = Some Γ' -> wfl Γ'.
Proof.
  intros h hΓ. destruct (translate_local_env _ h) as [Δ [hΔ hwf]].
  rewrite hΓ in hΔ. now injection hΔ as ->.
Defined.

Lemma translate_type_Rel
    {pc : PositivityCriterion} {gc_source : GuardChecker} (Σ : global_env_ext)
    (wfΣ : @wf pc cf gc_source Σ.1)
    (lift_ok : @FixpointCompilationIsStableUnderLift cf gc_source translate_tFix Σ Σ') Γ n decl :
  All_local_env (lift_typing1 (@typing cf gc_source Σ)) Γ ->
  All_local_env (lift_typing1 Pt) Γ ->
  nth_error Γ n = Some decl ->
  Pt Γ (tRel n) (lift0 (S n) decl.(decl_type)).
Proof.
  intros source_local hΓ hn Γ' hΓ'.
  pose proof (translate_local_env_at _ _ hΓ hΓ') as hwf.
  destruct (translate_list_nth_error _ _ _ _ _ hΓ' hn) as [decl' [hn' hdecl]].
  assert (hA : translate decl.(decl_type) = Some decl'.(decl_type)).
  { unfold translate_decl in hdecl.
    destruct (translate (decl_type decl)), (translate_optional translate (decl_body decl));
      try discriminate. now injection hdecl as <-. }
  exists (tRel n), (lift0 (S n) decl'.(decl_type)).
  split; [reflexivity|]. split.
  - pose proof (All_local_env_nth_error source_local hn) as typed.
    destruct decl as [na [body|] A ds]; cbn in *;
      destruct typed as [_ [sort [type_sorted _]]];
      exact (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ _ _ _
        wfΣ lift_ok type_sorted (S n) 0 _ hA).
  - apply type_Rel; [now apply wf_local_c_of_wf_local|exact hn'].
Qed.

Lemma translate_type_Sort Γ s :
  All_local_env (lift_typing1 Pt) Γ ->
  wf_sort Σ' s ->
  Pt Γ (tSort s) (tSort (Sort.super s)).
Proof.
  intros hΓ hs Γ' hΓ'.
  exists (tSort s), (tSort (Sort.super s)). split; [reflexivity|].
  split; [reflexivity|]. apply type_Sort; auto.
  apply wf_local_c_of_wf_local. now eapply translate_local_env_at.
Qed.

End Contexts.

Lemma translate_typed_subst_one {pc : PositivityCriterion} {cf : checker_flags}
    {gc_source : GuardChecker}
    (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
    (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
    (lift_ok : @FixpointCompilationIsStableUnderLift cf gc_source translate_tFix Σ Σ')
    (subst_ok : @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix Σ Σ')
    Γ Δ t T u U t' u' :
  @typing cf gc_source Σ Γ t T ->
  @typing cf gc_source Σ Δ u U ->
  translate_term translate_tFix Σ' t = Some t' ->
  translate_term translate_tFix Σ' u = Some u' ->
  translate_term translate_tFix Σ' (t {0 := u}) = Some (t' {0 := u'}).
Proof.
  intros typed replacement translated argument.
  assert (values : translate_list (translate_term translate_tFix Σ') [u] = Some [u']).
  { unfold translate_list. cbn [map map_option_out]. now rewrite argument. }
  eapply (@translate_typed_substitution pc cf gc_source translate_tFix Σ' [u] [u'] values).
  - constructor; [|constructor].
    exact (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ Δ u U
      wfΣ lift_ok replacement).
  - exact wfΣ.
  - exact typed.
  - exact subst_ok.
  - exact translated.
Qed.

Section OrdinaryRules.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation Conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').
Definition translated_conversion Γ t u A : Type :=
  forall Γ', translate_context translate Γ = Some Γ' ->
    ∑ t' u' A', (translate t = Some t') × (translate u = Some u') × (translate A = Some A') ×
      Conv Γ' t' u' A'.

Lemma translate_type_Prod Γ na A B sA sB :
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros hA hB Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ hA) as [A' [eA tA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as eΓA.
  destruct (hB _ eΓA) as [B' [U [eB [eU tB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  exists (tProd na sA sB A' B'), (tSort (Sort.sort_of_product sA sB)).
  split; [cbn [translate_term]; now rewrite eA, eB|].
  split; [reflexivity|]. now apply type_Prod.
Qed.

Lemma translate_type_Lambda Γ na A t B sA sB :
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt (Γ ,, vass na sA A) t B ->
  Pt Γ (tLambda na sA sB A B t) (tProd na sA sB A B).
Proof.
  intros hA hB ht Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ hA) as [A' [eA tA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as eΓA.
  destruct (hB _ eΓA) as [B' [U [eB [eU tB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  destruct (ht _ eΓA) as [t' [V [et [eV tt']]]].
  rewrite eB in eV. injection eV as <-.
  exists (tLambda na sA sB A' B' t'), (tProd na sA sB A' B').
  split; [cbn [translate_term]; now rewrite eA, eB, et|].
  split; [cbn [translate_term]; now rewrite eA, eB|].
  now apply type_Lambda.
Qed.

Lemma translate_type_LetIn {pc : PositivityCriterion} {gc_source : GuardChecker}
    (Σ : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
    (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ') Γ (na : aname) b B t A s sA :
  @typing cf gc_source Σ (Γ ,, vdef na s b B) A (tSort sA) ->
  @typing cf gc_source Σ Γ b B ->
  lift_typing1 Pt Γ (Judge (Some b) B (Some s) (Some na.(binder_relevance))) ->
  Pt (Γ ,, vdef na s b B) A (tSort sA) ->
  Pt (Γ ,, vdef na s b B) t A ->
  Pt Γ (tLetIn na s b B t A) (A {0 := b}).
Proof.
  intros source_type source_replacement hB hA ht Γ' hΓ.
  destruct (translate_definition _ _ _ _ _ _ _ _ hΓ hB) as [B' [b' [eB [eb tB]]]].
  pose proof (translate_vdef _ _ Γ Γ' na s b b' B B' hΓ eB eb) as eΓb.
  destruct (hA _ eΓb) as [A' [U [eA [eU tA]]]].
  change (Some (tSort sA) = Some U) in eU. injection eU as <-.
  destruct (ht _ eΓb) as [t' [V [et [eV tt']]]].
  rewrite eA in eV. injection eV as <-.
  exists (tLetIn na s b' B' t' A'), (A' {0 := b'}).
  split; [cbn [translate_term]; now rewrite eb, eB, et, eA|].
  split; [eapply (translate_typed_subst_one _ _ _ wfΣ
      (compilation_fixpoint_lift _ _ _ spec)
      (compilation_fixpoint_substitution _ _ _ spec)); eassumption|]. now eapply type_LetIn.
Qed.

Lemma translate_type_App {pc : PositivityCriterion} {gc_source : GuardChecker}
    (Σ : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
    (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ') Γ t na A B sA sB u :
  @typing cf gc_source Σ (Γ ,, vass na sA A) B (tSort sB) ->
  @typing cf gc_source Σ Γ u A ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt Γ t (tProd na sA sB A B) -> Pt Γ u A ->
  Pt Γ (tApp na sA sB A B t u) (B {0 := u}).
Proof.
  intros source_type source_replacement hA hB ht hu Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ hA) as [A' [eA tA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as eΓA.
  destruct (hB _ eΓA) as [B' [U [eB [eU tB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  destruct (ht _ hΓ) as [t' [V [et [eV tt']]]].
  cbn [translate_term] in eV. rewrite eA, eB in eV. injection eV as <-.
  destruct (hu _ hΓ) as [u' [W [eu [eW tu']]]].
  rewrite eA in eW. injection eW as <-.
  exists (tApp na sA sB A' B' t' u'), (B' {0 := u'}).
  split; [cbn [translate_term]; now rewrite eA, eB, et, eu|].
  split; [eapply (translate_typed_subst_one _ _ _ wfΣ
      (compilation_fixpoint_lift _ _ _ spec)
      (compilation_fixpoint_substitution _ _ _ spec)); eassumption|]. now apply type_App.
Qed.

Lemma translate_type_Conv Γ t A B s :
  Pt Γ t A -> Pt Γ B (tSort s) ->
  translated_conversion Γ A B (tSort s) ->
  Pt Γ t B.
Proof.
  intros ht hB hconv Γ' hΓ.
  destruct (ht _ hΓ) as [t' [A' [et [eA tt']]]].
  destruct (hB _ hΓ) as [B' [U [eB [eU tB]]]].
  change (Some (tSort s) = Some U) in eU. injection eU as <-.
  destruct (hconv _ hΓ) as [a [b [V [ea [eb [eV h]]]]]].
  rewrite eA in ea. rewrite eB in eb.
  change (Some (tSort s) = Some V) in eV.
  injection ea as <-. injection eb as <-. injection eV as <-.
  exists t', B'. exact (et, (eB, type_Conv _ _ _ _ _ _ tt' tB h)).
Qed.

Lemma translate_conv_Refl Γ t A :
  Pt Γ t A -> translated_conversion Γ t t A.
Proof.
  intros ih Γ' hΓ.
  destruct (ih _ hΓ) as [t' [A' [et [eA ht]]]].
  exists t', t', A'. repeat split; auto using conv_Refl.
Qed.

Lemma translate_conv_Sym Γ t u A :
  translated_conversion Γ t u A -> translated_conversion Γ u t A.
Proof.
  intros ih Γ' hΓ.
  destruct (ih _ hΓ) as [t' [u' [A' [et [eu [eA h]]]]]].
  exists u', t', A'. repeat split; auto using conv_Sym.
Qed.

Lemma translate_conv_Trans {pc : PositivityCriterion} (wfΣ' : @wf pc cf gc_target Σ'.1) Γ t u v A :
  translated_conversion Γ t u A ->
  translated_conversion Γ u v A ->
  translated_conversion Γ t v A.
Proof.
  intros ih1 ih2 Γ' hΓ.
  destruct (ih1 _ hΓ) as [t' [u' [A' [et [eu [eA h1]]]]]].
  destruct (ih2 _ hΓ) as [u'' [v' [A'' [eu' [ev [eA' h2]]]]]].
  rewrite eu in eu'. rewrite eA in eA'. injection eu' as <-. injection eA' as <-.
  exists t', v', A'. repeat split; auto.
  eapply conv_Trans; [|exact h1|exact h2].
  eapply (wf_local_closed_context (wfΣ := wfΣ')), convSpec0_wf_local. exact h1.
Qed.

Lemma translate_conv_Conv Γ t u A B s :
  translated_conversion Γ t u A -> Pt Γ B (tSort s) ->
  translated_conversion Γ A B (tSort s) ->
  translated_conversion Γ t u B.
Proof.
  intros ih hB hconv Γ' hΓ.
  destruct (ih _ hΓ) as [t' [u' [A' [et [eu [eA htu]]]]]].
  destruct (hB _ hΓ) as [B' [U [eB [eU tB]]]].
  change (Some (tSort s) = Some U) in eU. injection eU as <-.
  destruct (hconv _ hΓ) as [a [b [V [ea [eb [eV h]]]]]].
  rewrite eA in ea. rewrite eB in eb.
  change (Some (tSort s) = Some V) in eV.
  injection ea as <-. injection eb as <-. injection eV as <-.
  exists t', u', B'. repeat split; auto. eapply conv_Conv; eassumption.
Qed.

Lemma translate_conv_Sort Γ s s' :
  All_local_env (lift_typing1 Pt) Γ ->
  wf_sort Σ' s -> wf_sort Σ' s' -> eq_sort Σ' s s' ->
  translated_conversion Γ (tSort s) (tSort s') (tSort (Sort.super s')).
Proof.
  intros hΓ hs hs' e Γ' hΓ'.
  exists (tSort s), (tSort s'), (tSort (Sort.super s')). repeat split; try reflexivity.
  apply conv_Sort; auto. exact (translate_local_env_at _ _ _ _ hΓ hΓ').
Qed.

End OrdinaryRules.

Section Constants.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Context (inst_ok : compile_tFix_instance translate_tFix Σ').

Lemma compile_global_ext_constraints : global_ext_constraints Σ' = global_ext_constraints Σ.
Proof.
  unfold global_ext_constraints, global_constraints.
  now rewrite (compilation_local_universes _ _ _ env), (compilation_global_universes _ _ _ env).
Qed.

Lemma compile_global_ext_levels : global_ext_levels Σ' = global_ext_levels Σ.
Proof.
  unfold global_ext_levels.
  now rewrite (compilation_local_universes _ _ _ env), (compilation_global_universes _ _ _ env).
Qed.

Lemma compile_wf_sort s : wf_sort Σ s -> wf_sort Σ' s.
Proof. unfold wf_sort, wf_universe. now rewrite compile_global_ext_levels. Qed.

Lemma compile_consistent_instance univs u :
  consistent_instance_ext Σ univs u -> consistent_instance_ext Σ' univs u.
Proof.
  unfold consistent_instance_ext.
  now rewrite compile_global_ext_levels, compile_global_ext_constraints.
Qed.

Lemma compile_declared_constant kn cd :
  declared_constant Σ.1 kn cd ->
  ∑ cd', (declared_constant Σ'.1 kn cd') ×
    (translate cd.(cst_type) = Some cd'.(cst_type)) ×
    (translate_optional translate cd.(cst_body) = Some cd'.(cst_body)) ×
    (cd.(cst_universes) = cd'.(cst_universes)).
Proof.
  intros hd.
  pose proof (@declared_constant_to_gen _ _ _ _ _ wfΣ hd) as e.
  destruct (compilation_lookup _ _ _ env _ _ e) as [d' [hdecl ht]].
  cbn [translate_global_decl] in ht.
  destruct (translate_constant_body translate cd) as [cd'|] eqn:hc; cbn in ht; try discriminate.
  injection ht as <-.
  exists cd'. split.
  - now apply declared_constant_from_gen.
  - unfold translate_constant_body in hc.
    destruct (translate (cst_type cd)), (translate_optional translate (cst_body cd));
      try discriminate. injection hc as <-. repeat split.
Qed.

Lemma translate_type_Const Γ kn u cd :
  All_local_env (lift_typing1 Pt) Γ ->
  declared_constant Σ.1 kn cd ->
  consistent_instance_ext Σ cd.(cst_universes) u ->
  Pt Γ (tConst kn u) (subst_instance_constr u cd.(cst_type)).
Proof.
  intros hΓ hd hu Γ' hΓ'.
  destruct (compile_declared_constant kn cd hd) as [cd' [hd' [hty [_ hu']]]].
  exists (tConst kn u), (subst_instance_constr u cd'.(cst_type)).
  split; [reflexivity|]. split.
  - now apply translate_term_subst_instance.
  - eapply type_Const; [|exact hd'|].
    + apply wf_local_c_of_wf_local. exact (translate_local_env_at _ _ _ _ hΓ hΓ').
    + rewrite <- hu'. now apply compile_consistent_instance.
Qed.

Lemma translate_conv_delta Γ kn cd body u :
  declared_constant Σ.1 kn cd ->
  Pt Γ (tConst kn u) (subst_instance_constr u cd.(cst_type)) ->
  cd.(cst_body) = Some body ->
  Pc Γ (tConst kn u) (subst_instance_constr u body) (subst_instance_constr u cd.(cst_type)).
Proof.
  intros hd ih hb Γ' hΓ.
  destruct (compile_declared_constant kn cd hd) as [cd' [hd' [hty [hbody hu']]]].
  rewrite hb in hbody. cbn [translate_optional] in hbody.
  destruct (translate body) as [b'|] eqn:eb; cbn [option_map] in hbody; try discriminate.
  injection hbody as hbody'.
  pose proof (translate_term_subst_instance _ _ inst_ok _ u _ hty) as et.
  pose proof (translate_term_subst_instance _ _ inst_ok _ u _ eb) as eb'.
  exists (tConst kn u), (subst_instance_constr u b'), (subst_instance_constr u cd'.(cst_type)).
  repeat split; try reflexivity; try assumption.
  eapply conv_delta; [exact hd'| |symmetry; exact hbody'].
  exact (translated_typing_at _ _ _ _ (tConst kn u) _ _ _ hΓ eq_refl et ih).
Qed.

End Constants.

Section StableTelescope.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation Stable := (stable_translation translate_tFix Σ').
Local Abbreviation StableContext := (stable_context translate_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').

Lemma translate_stable_ctx_inst Γ Γ' args Δ Δ' :
  translate_context translate Γ = Some Γ' ->
  StableContext Δ Δ' ->
  ctx_inst (fun Γ t T => Src Γ t T × Pt Γ t T) Γ args Δ ->
  ∑ args', (translate_list translate args = Some args') × ctx_inst Ty Γ' args' Δ'.
Proof.
  intros hΓ hΔ h.
  induction h as [|na s t i args Δ [typed ih] h IHh|na s b t args Δ h IHh] in Δ', hΔ |- *.
  - inversion hΔ; subst. exists []. exact (eq_refl, ctx_inst_nil _ _).
  - inversion hΔ as [|? d' ? tail stable_head stable_tail]; subst.
    destruct d' as [na' [b'|] t' s']; destruct stable_head as [name sort st sb]; cbn in *; try contradiction.
    subst na' s'.
    destruct (ih _ hΓ) as [i' [T' [ei [eT ti']]]].
    pose proof (stable_translation_result _ _ _ _ st) as et.
    rewrite et in eT. injection eT as <-.
    assert (si : Stable i i').
    { exact (@stable_translation_intro translate_tFix Σ' pc cf gc_source Σ wfΣ
      (compilation_fixpoint_substitution _ _ _ spec) Γ i t i' typed ei). }
    assert (tail_stable : StableContext (subst_telescope [i] 0 Δ) (subst_telescope [i'] 0 tail)).
    { apply stable_context_subst_telescope; [constructor; [exact si|constructor]|exact stable_tail]. }
    destruct (IHh _ tail_stable) as [args' [eargs hargs]].
    exists (i' :: args'). split.
    + unfold translate_list in *. cbn [map map_option_out]. now rewrite ei, eargs.
    + now apply ctx_inst_ass.
  - inversion hΔ as [|? d' ? tail stable_head stable_tail]; subst.
    destruct d' as [na' [b'|] t' s']; destruct stable_head as [name sort st sb]; cbn in *; try contradiction.
    subst na' s'.
    assert (tail_stable : StableContext (subst_telescope [b] 0 Δ) (subst_telescope [b'] 0 tail)).
    { apply stable_context_subst_telescope; [constructor; [exact sb|constructor]|exact stable_tail]. }
    destruct (IHh _ tail_stable) as [args' [eargs hargs]].
    exists args'. split; [exact eargs|now apply ctx_inst_def].
Qed.
Context {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Local Abbreviation SrcConv := (@convSpec0 cf gc_source (@typing cf gc_source) Σ).
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').
Lemma translate_stable_conv_ctx_inst Γ Γ' args other_args Δ Δ' :
  translate_context translate Γ = Some Γ' ->
  StableContext Δ Δ' ->
  conv_ctx_inst (fun Γ t u T => SrcConv Γ t u T × Pc Γ t u T) Γ args other_args Δ ->
  ∑ xs ys, (translate_list translate args = Some xs) ×
    (translate_list translate other_args = Some ys) × conv_ctx_inst Conv Γ' xs ys Δ'.
Proof.
  intros hΓ hΔ h.
  induction h as [|na s t i j args others Δ [typed ih] h IHh|na s b t args others Δ h IHh] in Δ', hΔ |- *.
  - inversion hΔ; subst. exists [], []. exact (eq_refl, (eq_refl, conv_ctx_inst_nil _ _)).
  - inversion hΔ as [|? d' ? tail stable_head stable_tail]; subst.
    destruct d' as [na' [b'|] t' s']; destruct stable_head as [name sort st sb]; cbn in *; try contradiction.
    subst na' s'.
    destruct (ih _ hΓ) as [i' [j' [T' [ei [ej [eT tij']]]]]].
    pose proof (stable_translation_result _ _ _ _ st) as et.
    rewrite et in eT. injection eT as <-.
    assert (si : Stable i i').
    { exact (@stable_translation_intro translate_tFix Σ' pc cf gc_source Σ wfΣ
      (compilation_fixpoint_substitution _ _ _ spec) Γ i t i'
      (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ typed).1 ei). }
    assert (tail_stable : StableContext (subst_telescope [i] 0 Δ) (subst_telescope [i'] 0 tail)).
    { apply stable_context_subst_telescope; [constructor; [exact si|constructor]|exact stable_tail]. }
    destruct (IHh _ tail_stable) as [xs [ys [ex [ey hargs]]]].
    exists (i' :: xs), (j' :: ys). split.
    + unfold translate_list in *. cbn [map map_option_out]. now rewrite ei, ex.
    + split.
      * unfold translate_list in *. cbn [map map_option_out]. now rewrite ej, ey.
      * now apply conv_ctx_inst_ass.
  - inversion hΔ as [|? d' ? tail stable_head stable_tail]; subst.
    destruct d' as [na' [b'|] t' s']; destruct stable_head as [name sort st sb]; cbn in *; try contradiction.
    subst na' s'.
    assert (tail_stable : StableContext (subst_telescope [b] 0 Δ) (subst_telescope [b'] 0 tail)).
    { apply stable_context_subst_telescope; [constructor; [exact sb|constructor]|exact stable_tail]. }
    destruct (IHh _ tail_stable) as [xs [ys [ex [ey hargs]]]].
    exists xs, ys. split; [exact ex|]. split; [exact ey|]. now apply conv_ctx_inst_def.
Qed.
End StableTelescope.

Section Inductives.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation SrcConv := (@convSpec0 cf gc_source (@typing cf gc_source) Σ).
Context (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ')
  (inst_ok : compile_tFix_instance translate_tFix Σ').

Lemma compile_declared_inductive ind md id :
  declared_inductive Σ.1 ind md id ->
  ∑ md' id', (declared_inductive Σ'.1 ind md' id') ×
    (translate_mutual_inductive_body translate md = Some md') ×
    (translate_one_inductive_body translate id = Some id').
Proof.
  intros [hm hi].
  pose proof (@declared_minductive_to_gen _ _ _ _ _ wfΣ hm) as e.
  destruct (compilation_lookup _ _ _ env _ _ e) as [d' [hdecl ht]].
  cbn [translate_global_decl] in ht.
  destruct (translate_mutual_inductive_body translate md) as [md'|] eqn:hc;
    cbn [option_map] in ht; try discriminate. injection ht as <-.
  assert (hbs : translate_list (translate_one_inductive_body translate) md.(ind_bodies) =
      Some md'.(ind_bodies)).
  { unfold translate_mutual_inductive_body in hc.
    destruct (translate_context translate (ind_params md));
      destruct (translate_list (translate_one_inductive_body translate) (ind_bodies md));
      try discriminate. now injection hc as <-. }
  destruct (translate_list_nth_error _ _ _ _ _ hbs hi) as [id' [hi' et]].
  exists md', id'. split; [split|]; auto.
  now apply declared_minductive_from_gen.
Qed.

Lemma compile_inductive_parameters md md' :
  translate_mutual_inductive_body translate md = Some md' ->
  (translate_context translate md.(ind_params) = Some md'.(ind_params)) ×
  (md.(ind_universes) = md'.(ind_universes)) × (md.(ind_npars) = md'.(ind_npars)).
Proof.
  unfold translate_mutual_inductive_body.
  destruct (translate_context translate (ind_params md));
    destruct (translate_list (translate_one_inductive_body translate) (ind_bodies md));
    try discriminate. intros [= <-]. repeat split.
Qed.

Lemma compile_inductive_component id id' :
  translate_one_inductive_body translate id = Some id' ->
  (translate_context translate id.(ind_indices) = Some id'.(ind_indices)) ×
  (translate_list (translate_constructor_body translate) id.(ind_ctors) = Some id'.(ind_ctors)) ×
  (translate_list (translate_projection_body translate) id.(ind_projs) = Some id'.(ind_projs)) ×
  (id.(ind_sort) = id'.(ind_sort)) ×
  (id.(ind_kelim) = id'.(ind_kelim)) × (id.(ind_relevance) = id'.(ind_relevance)).
Proof.
  unfold translate_one_inductive_body.
  destruct (translate_context translate (ind_indices id)), (translate (ind_type id)),
    (translate_list (translate_constructor_body translate) (ind_ctors id)),
    (translate_list (translate_projection_body translate) (ind_projs id)); try discriminate.
  intros [= <-]. repeat split.
Qed.

Lemma compile_declared_constructor ind k md id cd :
  declared_constructor Σ.1 (ind, k) md id cd ->
  ∑ md' id' cd', (declared_constructor Σ'.1 (ind, k) md' id' cd') ×
    (translate_mutual_inductive_body translate md = Some md') ×
    (translate_one_inductive_body translate id = Some id') ×
    (translate_constructor_body translate cd = Some cd').
Proof.
  intros [hi hc].
  destruct (compile_declared_inductive _ _ _ hi) as [md' [id' [hi' [em ei]]]].
  destruct (compile_inductive_component _ _ ei) as [_ [hctors _]].
  destruct (translate_list_nth_error _ _ _ _ _ hctors hc) as [cd' [hc' ec]].
  exists md', id', cd'. exact ((conj hi' hc'), (em, (ei, ec))).
Qed.

Lemma compile_constructor_fields cd cd' :
  translate_constructor_body translate cd = Some cd' ->
  (translate_context translate cd.(cstr_args) = Some cd'.(cstr_args)) ×
  (translate_list translate cd.(cstr_indices) = Some cd'.(cstr_indices)) ×
  (cd.(cstr_arity) = cd'.(cstr_arity)).
Proof.
  unfold translate_constructor_body.
  destruct (translate_context translate (cstr_args cd)), (translate_list translate (cstr_indices cd)),
    (translate (cstr_type cd)); try discriminate. intros [= <-]. repeat split.
Qed.

Lemma compile_ind_telescope md md' id id' u :
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate id = Some id' ->
  translate_context translate (ind_telescope md id u) = Some (ind_telescope md' id' u).
Proof.
  intros hm hi.
  destruct (compile_inductive_parameters _ _ hm) as [ep _].
  destruct (compile_inductive_component _ _ hi) as [ei _].
  unfold ind_telescope. apply translate_subst_instance_context; [exact inst_ok|].
  now apply translate_context_app.
Qed.

Lemma compile_cstr_telescope ind md md' cd cd' u :
  translate_mutual_inductive_body translate md = Some md' ->
  translate_constructor_body translate cd = Some cd' ->
  translate_context translate (cstr_telescope ind md cd u) = Some (cstr_telescope ind md' cd' u).
Proof.
  intros hm hc.
  destruct (compile_inductive_parameters _ _ hm) as [ep _].
  destruct (compile_constructor_fields _ _ hc) as [ec _].
  unfold cstr_telescope. apply translate_context_app;
    now apply translate_subst_instance_context.
Qed.

Lemma translate_type_Ind Γ ind u args md id :
  All_local_env (lift_typing1 Src) Γ ->
  All_local_env (lift_typing1 Pt) Γ ->
  declared_inductive Σ.1 ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (fun Γ t T => Src Γ t T × Pt Γ t T) Γ args (List.rev (ind_telescope md id u)) ->
  Pt Γ (tInd ind u args) (tSort (subst_instance_sort u id.(ind_sort))).
Proof.
  intros source_context hΓ hd hu hargs Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ hd) as [md' [id' [hd' [hm hi]]]].
  destruct (compile_inductive_parameters _ _ hm) as [_ [eu _]].
  destruct (compile_inductive_component _ _ hi) as [_ [_ [_ [es _]]]].
  pose proof (translate_context_rev _ _ _ (compile_ind_telescope _ _ _ _ u hm hi)) as et.
  assert (stable_telescope : stable_context translate_tFix Σ'
      (List.rev (ind_telescope md id u))
      (List.rev (ind_telescope md' id' u))).
  { apply stable_context_rev. eapply (stable_ind_telescope translate_tFix Σ Σ' wfΣ (compilation_fixpoint_substitution _ _ _ spec) Γ ind md id u _ source_context hd hu).
    now apply compile_ind_telescope. }
  destruct (translate_stable_ctx_inst translate_tFix Σ Σ' wfΣ spec _ _ _ _ _ eΓ stable_telescope hargs) as [args' [eargs targs]].
  exists (tInd ind u args'), (tSort (subst_instance_sort u id.(ind_sort))).
  split; [cbn [translate_term]; now rewrite eargs|]. split; [reflexivity|].
  rewrite es. eapply type_Ind; [|exact hd'| |exact targs].
  - apply wf_local_c_of_wf_local. exact (translate_local_env_at _ _ _ _ hΓ eΓ).
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
Qed.

Lemma compile_typed_cstr_node_type Γ ind k md idecl md' cd cd' u args args' :
  All_local_env (lift_typing1 Src) Γ ->
  declared_constructor Σ.1 (ind,k) md idecl cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst Src Γ args (List.rev (cstr_telescope ind md cd u)) ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_constructor_body translate cd = Some cd' ->
  translate_list translate args = Some args' ->
  translate (cstr_node_type ind md cd u args) = Some (cstr_node_type ind md' cd' u args').
Proof.
  intros source_context declared instance source_args hm hc ha.
  pose proof (compilation_fixpoint_substitution _ _ _ spec) as typed_subst.
  pose proof (compile_cstr_telescope ind _ _ _ _ u hm hc) as et.
  pose proof (stable_cstr_telescope translate_tFix Σ Σ' wfΣ typed_subst
    Γ ind k md idecl cd u _ source_context declared instance et) as telescope_stable.
  pose proof (stable_ctx_inst_arguments translate_tFix Σ Σ' wfΣ typed_subst
    _ _ _ _ source_args ha) as args_stable.
  destruct (compile_inductive_parameters _ _ hm) as [ep _].
  destruct (compile_constructor_fields _ _ hc) as [_ [ei _]].
  assert (indices_translation : translate_list translate (map (subst_instance_constr u) cd.(cstr_indices)) =
    Some (map (subst_instance_constr u) cd'.(cstr_indices))).
  { eapply translate_list_map; [|exact ei].
    apply translate_list_as_All2 in ei. induction ei; constructor; auto.
    intros z hz. exact (translate_term_subst_instance _ _ inst_ok _ u _ hz). }
  pose proof (stable_cstr_indices translate_tFix Σ Σ' wfΣ typed_subst Γ ind k md idecl cd u _
    source_context declared instance indices_translation) as indices_stable.
  apply stable_translation_result. unfold cstr_node_type.
  apply stable_translation_ind. rewrite <- (translate_context_assumptions _ _ _ ep).
  apply All2_app.
  - now apply All2_firstn.
  - unfold cstr_node_indices. apply All2_map.
    eapply All2_impl; [exact indices_stable|]. intros x y index_stable.
    apply stable_translation_subst; [|now apply All2_rev].
    unfold expand_lets. now apply stable_expand_lets_k.
Qed.

Lemma translate_type_Construct Γ ind k u args md id cd :
  All_local_env (lift_typing1 Src) Γ ->
  All_local_env (lift_typing1 Pt) Γ ->
  declared_constructor Σ.1 (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (fun Γ t T => Src Γ t T × Pt Γ t T) Γ args (List.rev (cstr_telescope ind md cd u)) ->
  Pt Γ (tConstruct ind k u args) (cstr_node_type ind md cd u args).
Proof.
  intros source_context hΓ hd hu hargs Γ' eΓ.
  destruct (compile_declared_constructor _ _ _ _ _ hd)
    as [md' [id' [cd' [hd' [hm [hi hc]]]]]].
  destruct (compile_inductive_parameters _ _ hm) as [_ [eu _]].
  pose proof (translate_context_rev _ _ _ (compile_cstr_telescope ind _ _ _ _ u hm hc)) as et.
  assert (stable_telescope : stable_context translate_tFix Σ'
      (List.rev (cstr_telescope ind md cd u))
      (List.rev (cstr_telescope ind md' cd' u))).
  { apply stable_context_rev. eapply (stable_cstr_telescope translate_tFix Σ Σ' wfΣ (compilation_fixpoint_substitution _ _ _ spec) Γ ind k md id cd u _ source_context hd hu).
    now apply compile_cstr_telescope. }
  destruct (translate_stable_ctx_inst translate_tFix Σ Σ' wfΣ spec _ _ _ _ _ eΓ stable_telescope hargs) as [args' [eargs targs]].
  assert (source_args : ctx_inst Src Γ args (List.rev (cstr_telescope ind md cd u))).
  { eapply ctx_inst_impl; [exact hargs|]. intros t T [typed _]. exact typed. }
  exists (tConstruct ind k u args'), (cstr_node_type ind md' cd' u args').
  split; [cbn [translate_term]; now rewrite eargs|]. split.
  - eapply compile_typed_cstr_node_type; eassumption.
  - eapply type_Construct; [|exact hd'| |exact targs].
    + apply wf_local_c_of_wf_local. exact (translate_local_env_at _ _ _ _ hΓ eΓ).
    + rewrite <- eu. eapply compile_consistent_instance; eassumption.
Qed.

Lemma translate_conv_Ind Γ ind u u' args args' md id :
  All_local_env (lift_typing1 Src) Γ ->
  All_local_env (lift_typing1 Pt) Γ ->
  declared_inductive Σ.1 ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  cmp_universe_instance (eq_universe Σ) u u' ->
  conv_ctx_inst (fun Γ t u T => SrcConv Γ t u T × Pc Γ t u T) Γ args args' (List.rev (ind_telescope md id u)) ->
  Pc Γ (tInd ind u args) (tInd ind u' args') (tSort (subst_instance_sort u id.(ind_sort))).
Proof.
  intros source_context hΓ hd hu hu' he hargs Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ hd)
    as [md' [id' [hd' [hm hi]]]].
  destruct (compile_inductive_parameters _ _ hm) as [_ [eu _]].
  destruct (compile_inductive_component _ _ hi) as [_ [_ [_ [es _]]]].
  pose proof (translate_context_rev _ _ _ (compile_ind_telescope _ _ _ _ u hm hi)) as et.
  assert (stable_telescope : stable_context translate_tFix Σ'
      (List.rev (ind_telescope md id u))
      (List.rev (ind_telescope md' id' u))).
  { apply stable_context_rev. eapply (stable_ind_telescope translate_tFix Σ Σ' wfΣ (compilation_fixpoint_substitution _ _ _ spec) Γ ind md id u _ source_context hd hu).
    now apply compile_ind_telescope. }
  destruct (translate_stable_conv_ctx_inst translate_tFix Σ Σ' wfΣ spec _ _ _ _ _ _ eΓ stable_telescope hargs)
    as [xs [ys [ex [ey xy]]]].
  exists (tInd ind u xs), (tInd ind u' ys), (tSort (subst_instance_sort u id.(ind_sort))).
  split; [cbn [translate_term]; now rewrite ex|].
  split; [cbn [translate_term]; now rewrite ey|]. split; [reflexivity|].
  rewrite es. eapply conv_Ind; [|exact hd'| | | |exact xy].
  - exact (translate_local_env_at _ _ _ _ hΓ eΓ).
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite (compile_global_ext_constraints _ _ _ env). exact he.
Qed.

Local Lemma source_constructor_comparison Γ args args' telescope :
  conv_ctx_inst (fun Γ t u T => SrcConv Γ t u T × Pc Γ t u T) Γ args args' telescope ->
  ctx_inst Src Γ args telescope.
Proof.
  intros source. induction source as [|na s t i j args others Δ [comparison _] tail ih|na s b t args others Δ tail ih].
  - constructor.
  - eapply ctx_inst_ass; [exact (conv_typing wfΣ _ _ _ _ comparison).1|exact ih].
  - now constructor.
Qed.

Lemma translate_conv_Construct Γ ind k u u' args args' md id cd :
  All_local_env (lift_typing1 Src) Γ ->
  All_local_env (lift_typing1 Pt) Γ ->
  declared_constructor Σ.1 (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  cmp_universe_instance (eq_universe Σ) u u' ->
  conv_ctx_inst (fun Γ t u T => SrcConv Γ t u T × Pc Γ t u T) Γ args args' (List.rev (cstr_telescope ind md cd u)) ->
  Pc Γ (tConstruct ind k u args) (tConstruct ind k u' args')
    (cstr_node_type ind md cd u args).
Proof.
  intros source_context hΓ hd hu hu' he hargs Γ' eΓ.
  destruct (compile_declared_constructor _ _ _ _ _ hd)
    as [md' [id' [cd' [hd' [hm [hi hc]]]]]].
  destruct (compile_inductive_parameters _ _ hm) as [_ [eu _]].
  pose proof (translate_context_rev _ _ _ (compile_cstr_telescope ind _ _ _ _ u hm hc)) as et.
  assert (stable_telescope : stable_context translate_tFix Σ'
      (List.rev (cstr_telescope ind md cd u))
      (List.rev (cstr_telescope ind md' cd' u))).
  { apply stable_context_rev. eapply (stable_cstr_telescope translate_tFix Σ Σ' wfΣ (compilation_fixpoint_substitution _ _ _ spec) Γ ind k md id cd u _ source_context hd hu).
    now apply compile_cstr_telescope. }
  destruct (translate_stable_conv_ctx_inst translate_tFix Σ Σ' wfΣ spec _ _ _ _ _ _ eΓ stable_telescope hargs)
    as [xs [ys [ex [ey xy]]]].
  assert (source_args : ctx_inst Src Γ args (List.rev (cstr_telescope ind md cd u))).
  { now eapply source_constructor_comparison. }
  exists (tConstruct ind k u xs), (tConstruct ind k u' ys), (cstr_node_type ind md' cd' u xs).
  split; [cbn [translate_term]; now rewrite ex|].
  split; [cbn [translate_term]; now rewrite ey|]. split; [eapply compile_typed_cstr_node_type; eassumption|].
  eapply conv_Construct; [|exact hd'| | | |exact xy].
  - exact (translate_local_env_at _ _ _ _ hΓ eΓ).
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite (compile_global_ext_constraints _ _ _ env). exact he.
Qed.
End Inductives.

Section RecursiveRules.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').

Definition compiled_fixpoint_head Γ t : Type :=
  forall defs i, head t = tFix defs i ->
    forall Γ', translate_context translate Γ = Some Γ' ->
    ∑ defs', (translate_mfixpoint translate defs = Some defs') ×
      @typed_fixpoint_block cf gc_source Σ Γ defs ×
      (∑ d, nth_error defs' i = Some d) ×
      All_local_env (lift_typing1 (@typing cf gc_target Σ')) Γ' ×
      All_def_type_c (@typing cf gc_target Σ') Γ' defs' ×
      All_def_body_c (@typing cf gc_target Σ') (fix_context defs') Γ' defs' ×
      @typed_translated_members cf gc_target translate_tFix Σ' Γ' defs'.

Definition typing_compilation_motive Γ t T : Type :=
  Pt Γ t T × compiled_fixpoint_head Γ t.

Lemma compiled_fixpoint_head_App Γ na sA sB A B t u :
  compiled_fixpoint_head Γ t -> compiled_fixpoint_head Γ (tApp na sA sB A B t u).
Proof.
  intros h defs i e Γ' hΓ.
  change (head (mkApps t [mk_app_annot na sA sB A B u]) = tFix defs i) in e.
  rewrite head_mkApps in e. exact (h defs i e Γ' hΓ).
Qed.

Context (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').

Lemma compile_type_Fix {pc : PositivityCriterion} (wfΣ : @wf pc cf gc_source Σ.1) Γ defs i d :
  All_local_env (lift_typing1 Pt) Γ ->
  All_local_env (lift_typing1 Pt) (Γ ,,, fix_context defs) ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  All (on_def_type (lift_typing1 Pt) Γ) defs ->
  All (on_def_body (lift_typing1 Pt) (fix_context defs) Γ) defs ->
  nth_error defs i = Some d ->
  typing_compilation_motive Γ (tFix defs i) d.(dtype).
Proof.
  intros hΓ hΓfix hsrc htypes hbodies hi.
  destruct (translate_local_env _ _ _ hΓfix) as [Δ' [hΔ _]].
  assert (compiled : forall Γ', translate_context translate Γ = Some Γ' ->
    (∑ out ty, (translate (tFix defs i) = Some out) × (translate d.(dtype) = Some ty)
      × @typing cf gc_target Σ' Γ' out ty)
    × (∑ defs', (translate_mfixpoint translate defs = Some defs')
      × @typed_translated_members cf gc_target translate_tFix Σ' Γ' defs')).
  { intros Γ' eΓ.
    eapply (translate_type_Fix _ _ _ spec wfΣ); try eassumption.
    exact (translate_local_env_at _ _ _ _ hΓ eΓ). }
  split.
  - intros Γ' eΓ. exact (compiled _ eΓ).1.
  - intros ds j e Γ' eΓ. change (tFix defs i = tFix ds j) in e.
    injection e as <- <-.
    destruct (compiled _ eΓ).2 as [ds [translated members]].
    destruct (translate_mfixpoint_nth _ _ _ _ _ translated hi) as [selected [at_index _]].
    exists ds. split; [exact translated|]. split; [exact hsrc|].
    split; [now exists selected|]. split; [exact (translate_local_env_at _ _ _ _ hΓ eΓ)|].
    split; [eapply translate_fixpoint_types; eassumption|].
    pose proof (typed_signatures_lift _ _ _ _ _ wfΣ spec hsrc) as lift_ok.
    split; [|exact members]. eapply translate_fixpoint_bodies; eassumption.
Qed.

Context {pc : PositivityCriterion} {stable : @PositivityStable pc}
  {gcc_target : @GuardCheckerCorrect cf gc_target}
  (wfΣ' : @wf pc cf gc_target Σ'.1).
Lemma compile_conv_fix
    (wfΣ : @wf pc cf gc_source Σ.1) Γ defs i args narg fn arg Targ T :
  @typing cf gc_source Σ Γ (mkApps (tFix defs i) args) T ->
  typing_compilation_motive Γ (mkApps (tFix defs i) args) T ->
  unfold_fix defs i = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg ->
  @typing cf gc_source Σ Γ arg.(aa_arg) Targ ->
  is_relevant (@typing cf gc_source) Σ Γ Targ ->
  Pc Γ (mkApps (tFix defs i) args) (mkApps fn args) T.
Proof.
  intros hsrc [ih hhead] hunfold hcon harg htarg hrel Γ' eΓ.
  destruct (ih _ eΓ) as [lhs [T' [elhs [eT ht]]]].
  assert (head (mkApps (tFix defs i) args) = tFix defs i) as hh.
  { rewrite head_mkApps. reflexivity. }
  destruct (hhead _ _ hh _ eΓ) as (defs' & hdefs & source & _ & local & types & bodies & hcompiled).
  destruct (translate_term_mkApps_inv _ _ _ _ _ elhs)
    as [out [args' [ehead [eargs ->]]]].
  rewrite (translate_term_tFix _ _ _ _ _ hdefs) in ehead.
  destruct (compiled_fixpoint_unfolding _ _ _ wfΣ' spec wfΣ Γ Γ' defs defs' i args args' narg fn arg Targ T T' out
    eΓ hdefs source (Build_translated_fixpoint_block _ _ _ local types bodies) eargs hcompiled ehead hsrc hunfold hcon harg htarg hrel eT ht)
    as [rhs [erhs hconv]].
  exists (mkApps out args'), rhs, T'. exact (elhs, (erhs, (eT, hconv))).
Qed.

End RecursiveRules.

Section OrdinaryReductions.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation typed_lift := (compilation_fixpoint_lift _ _ _ spec).
Local Abbreviation typed_subst := (compilation_fixpoint_substitution _ _ _ spec).

Local Lemma translate_reduction_subst Γ Δ t T u U t' u' :
  Src Γ t T -> Src Δ u U ->
  translate t = Some t' -> translate u = Some u' ->
  translate (t {0 := u}) = Some (t' {0 := u'}).
Proof.
  exact (@translate_typed_subst_one pc cf gc_source translate_tFix Σ Σ' wfΣ
    typed_lift typed_subst Γ Δ t T u U t' u').
Qed.

Lemma translate_conv_rel Γ i body d :
  All_local_env (lift_typing1 Src) Γ ->
  All_local_env (lift_typing1 Pt) Γ ->
  nth_error Γ i = Some d -> d.(decl_body) = Some body ->
  Pc Γ (tRel i) (lift0 (S i) body) (lift0 (S i) d.(decl_type)).
Proof.
  intros source_local hΓ hi hb Γ' eΓ.
  pose proof (All_local_env_nth_error source_local hi) as source_decl.
  cbn in source_decl. rewrite hb in source_decl.
  destruct source_decl as [source_body [s [source_type _]]].
  destruct (translate_list_nth_error _ _ _ _ _ eΓ hi) as [d' [hi' ed]].
  unfold translate_decl in ed. rewrite hb in ed.
  unfold translate_optional in ed.
  destruct (translate (decl_type d)) as [A'|] eqn:eA, (translate body) as [b'|] eqn:eb;
    try discriminate. injection ed as <-.
  exists (tRel i), (lift0 (S i) b'), (lift0 (S i) A').
  split; [reflexivity|]. split; [exact (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ _ _ _ wfΣ typed_lift source_body _ _ _ eb)|].
  split; [exact (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ _ _ _ wfΣ typed_lift source_type _ _ _ eA)|].
  lazymatch type of hi' with _ = Some ?d' =>
    eapply conv_rel with (decl := d'); [|exact hi'|reflexivity]
  end.
  exact (translate_local_env_at _ _ _ _ hΓ eΓ).
Qed.

Lemma translate_conv_zeta Γ (na : aname) A t b B sA sB :
  Src Γ b A ->
  Src (Γ ,, vdef na sA b A) t B ->
  Src (Γ ,, vdef na sA b A) B (tSort sB) ->
  lift_typing1 Pt Γ (Judge (Some b) A (Some sA) (Some na.(binder_relevance))) ->
  Pt (Γ ,, vdef na sA b A) t B ->
  Pt (Γ ,, vdef na sA b A) B (tSort sB) ->
  Pc Γ (tLetIn na sA b A t B) (t {0 := b}) (B {0 := b}).
Proof.
  intros source_b source_t source_B hb ht hB Γ' hΓ.
  destruct (translate_definition _ _ _ _ _ _ _ _ hΓ hb) as [A' [b' [eA [eb tA]]]].
  pose proof (translate_vdef _ _ Γ Γ' na sA b b' A A' hΓ eA eb) as eΓb.
  destruct (hB _ eΓb) as [B' [U [eB [eU tB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  destruct (ht _ eΓb) as [t' [V [et [eV tt']]]].
  rewrite eB in eV. injection eV as <-.
  exists (tLetIn na sA b' A' t' B'), (t' {0 := b'}), (B' {0 := b'}).
  split; [cbn [translate_term]; now rewrite eb, eA, et, eB|].
  split; [eapply translate_reduction_subst; eassumption|].
  split; [eapply translate_reduction_subst; eassumption|].
  now eapply conv_zeta.
Qed.

Lemma translate_conv_beta Γ na A t a B sA sB nb A0 B0 sA0 sB0 :
  Src (Γ ,, vass na sA A) B (tSort sB) ->
  Src (Γ ,, vass na sA A) t B ->
  Src Γ a A ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt (Γ ,, vass na sA A) t B ->
  Pt Γ a A ->
  Pt Γ (tLambda nb sA0 sB0 A0 B0 t) (tProd na sA sB A B) ->
  Pc Γ (tApp na sA sB A B (tLambda nb sA0 sB0 A0 B0 t) a)
    (t {0 := a}) (B {0 := a}).
Proof.
  intros source_B source_t source_a hA hB ht ha hlam Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ hA) as [A' [eA tA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as eΓA.
  destruct (hB _ eΓA) as [B' [U [eB [eU tB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  destruct (ht _ eΓA) as [t' [V [et [eV tt']]]].
  rewrite eB in eV. injection eV as <-.
  destruct (ha _ hΓ) as [a' [W [ea [eW ta']]]].
  rewrite eA in eW. injection eW as <-.
  destruct (hlam _ hΓ) as [lam' [T' [elam [eT tlam']]]].
  cbn [translate_term] in elam, eT. rewrite eA, eB in eT.
  injection eT as <-. rewrite et in elam.
  destruct (translate A0) as [A0'|] eqn:eA0, (translate B0) as [B0'|] eqn:eB0;
    try discriminate. injection elam as <-.
  exists (tApp na sA sB A' B' (tLambda nb sA0 sB0 A0' B0' t') a'),
    (t' {0 := a'}), (B' {0 := a'}).
  split; [cbn [translate_term]; now rewrite eA, eB, eA0, eB0, et, ea|].
  split; [eapply translate_reduction_subst; eassumption|].
  split; [eapply translate_reduction_subst; eassumption|].
  now apply conv_beta.
Qed.

End OrdinaryReductions.

Section Projections.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Context (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').
Local Abbreviation subst_ok := (compilation_fixpoint_substitution _ _ _ spec).
Local Abbreviation inst_ok := (compilation_fixpoint_instance _ _ _ spec).
Local Abbreviation Src := (@typing cf gc_source Σ).

Lemma compile_declared_projection p md id cd pd :
  declared_projection Σ.1 p md id cd pd ->
  ∑ md' id' cd' pd', (declared_projection Σ'.1 p md' id' cd' pd') ×
    (translate_mutual_inductive_body translate md = Some md') ×
    (translate pd.(proj_type) = Some pd'.(proj_type)) × (pd.(proj_sort) = pd'.(proj_sort)).
Proof.
  intros [hc [hp hn]].
  destruct (compile_declared_constructor _ _ _ wfΣ env _ _ _ _ _ hc)
    as [md' [id' [cd' [hc' [hm [hi ec]]]]]].
  destruct (compile_inductive_component _ _ _ _ hi) as [_ [_ [hps _]]].
  destruct (compile_inductive_parameters _ _ _ _ hm) as [_ [_ em]].
  destruct (translate_list_nth_error _ _ _ _ _ hps hp) as [pd' [hp' ep]].
  exists md', id', cd', pd'. split.
  - split; [exact hc'|split; [exact hp'|now rewrite <- em]].
  - split; [exact hm|].
    unfold translate_projection_body in ep.
    destruct (translate (proj_type pd)); try discriminate. injection ep as <-. split; reflexivity.
Qed.

Lemma compile_projection_type Γ p md id cd pd pd' u c c' args args' :
  declared_projection Σ.1 p md id cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  Src Γ c (tInd p.(proj_ind) u args) ->
  ctx_inst Src Γ args (List.rev (subst_instance u md.(ind_params))) ->
  translate pd.(proj_type) = Some pd'.(proj_type) ->
  translate c = Some c' -> translate_list translate args = Some args' ->
  translate (subst0 (c :: List.rev args) (subst_instance_constr u pd.(proj_type))) =
    Some (subst0 (c' :: List.rev args') (subst_instance_constr u pd'.(proj_type))).
Proof.
  intros hd hu source_c source_args hp ec ea.
  destruct (compile_declared_constructor _ _ _ wfΣ env _ _ _ _ _ (proj1 hd))
    as [md0 [id0 [cd0 [_ [hm [_ hc]]]]]].
  pose proof (compile_cstr_telescope _ _ inst_ok p.(proj_ind) _ _ _ _ u hm hc) as etel.
  assert (tel : stable_context translate_tFix Σ'
    (cstr_telescope p.(proj_ind) md cd u) (cstr_telescope p.(proj_ind) md0 cd0 u)).
  { eapply (@stable_cstr_telescope pc cf gc_source positivity_stable source_correct
      translate_tFix Σ Σ' wfΣ subst_ok []); [exact localenv_nil|exact (proj1 hd)|exact hu|exact etel]. }
  pose proof (stable_smash_context translate_tFix Σ' [] [] _ _
    All2_nil tel) as fields.
  assert (projection : stable_translation translate_tFix Σ'
    (subst_instance_constr u pd.(proj_type)) (subst_instance_constr u pd'.(proj_type))).
  { eapply (@stable_declared_projection_type translate_tFix Σ' pc cf gc_source
      positivity_stable source_correct Σ wfΣ subst_ok p md id cd pd u
      (smash_context [] (cstr_telescope p.(proj_ind) md0 cd0 u)) _); [exact hd|exact hu| |].
    - apply stable_context_result. rewrite annotated_smash_instance.
      change (stable_context translate_tFix Σ'
        (smash_context [] (subst_instance u (md.(ind_params) ,,, cd.(cstr_args))))
        (smash_context [] (cstr_telescope p.(proj_ind) md0 cd0 u))).
      rewrite subst_instance_app_ctx.
      change (stable_context translate_tFix Σ'
        (smash_context [] (cstr_telescope p.(proj_ind) md cd u))
        (smash_context [] (cstr_telescope p.(proj_ind) md0 cd0 u))). exact fields.
    - exact (translate_term_subst_instance _ _ inst_ok _ u _ hp). }
  apply stable_translation_result.
  apply stable_translation_subst; [exact projection|].
  constructor.
  - eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ subst_ok); eassumption.
  - apply All2_rev. eapply (@stable_ctx_inst_arguments pc cf gc_source
      translate_tFix Σ Σ' wfΣ subst_ok); eassumption.
Qed.

Lemma translate_type_Proj Γ p c u md id cd pd args s :
  declared_projection Σ.1 p md id cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  Src Γ c (tInd p.(proj_ind) u args) ->
  ctx_inst Src Γ args (List.rev (subst_instance u md.(ind_params))) ->
  Pt Γ c (tInd p.(proj_ind) u args) ->
  #|args| = md.(ind_npars) ->
  ctx_inst (fun Γ t T => Src Γ t T × Pt Γ t T) Γ args
    (List.rev (subst_instance u md.(ind_params))) ->
  Pt Γ (subst0 (c :: List.rev args) (subst_instance_constr u pd.(proj_type))) (tSort s) ->
  eq_sort Σ (subst_instance_sort u pd.(proj_sort)) s ->
  Pt Γ (tProj p u args s c) (subst0 (c :: List.rev args) (subst_instance_constr u pd.(proj_type))).
Proof.
  intros hd hu source_c source_args ihc hn hargs ihT he Γ' eΓ.
  destruct (compile_declared_projection _ _ _ _ _ hd)
    as [md' [id' [cd' [pd' [hd' [hm [hp hs]]]]]]].
  destruct (compile_inductive_parameters _ _ _ _ hm) as [epars [eu en]].
  pose proof (translate_context_rev _ _ _
    (translate_subst_instance_context _ _ u _ _ inst_ok epars)) as et.
  assert (parameters : stable_context translate_tFix Σ'
    (List.rev (subst_instance u md.(ind_params))) (List.rev (subst_instance u md'.(ind_params)))).
  { apply stable_context_rev.
    eapply (@stable_context_intro_under pc cf gc_source
      translate_tFix Σ Σ' wfΣ subst_ok Γ); [|exact (translate_subst_instance_context _ _ u _ _ inst_ok epars)].
    pose proof (conv_boundary_cstr_telescope (wfΣ := wfΣ) (typing_wf_local source_c) (proj1 hd) hu) as fields.
    unfold cstr_telescope in fields. rewrite app_context_assoc in fields.
    exact (All_local_env_app_inv fields).1. }
  destruct (translate_stable_ctx_inst _ _ _ wfΣ spec _ _ _ _ _ eΓ parameters hargs)
    as [args' [eargs targs]].
  destruct (ihc _ eΓ) as [c' [T' [ec [eT tc]]]].
  cbn [translate_term] in eT. rewrite eargs in eT. injection eT as <-.
  pose proof (compile_projection_type Γ p md id cd pd pd' u c c' args args' hd hu source_c source_args hp ec eargs) as eout.
  exists (tProj p u args' s c'), (subst0 (c' :: List.rev args') (subst_instance_constr u pd'.(proj_type))).
  split; [cbn [translate_term]; now rewrite eargs, ec|]. split; [exact eout|].
  eapply type_Proj; [exact hd'| |exact tc| |exact targs| |].
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - now rewrite <- en, <- (translate_list_length _ _ _ eargs).
  - exact (translated_typing_at _ _ _ _ _ (tSort s) _ _ eΓ eout eq_refl ihT).
  - rewrite <- hs, (compile_global_ext_constraints _ _ _ env). exact he.
Qed.
End Projections.

Section UniverseRules.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').

Lemma translate_type_Up Γ A s s' :
  use_cumulativity = true ->
  Pt Γ A (tSort s) -> wf_sort Σ' s' ->
  leq_sort (global_ext_constraints Σ') s s' ->
  Pt Γ (tUp s s' A) (tSort s').
Proof.
  intros cumulative ih hs e Γ' hΓ.
  destruct (ih _ hΓ) as [A' [U [hA [hU hty]]]].
  change (Some (tSort s) = Some U) in hU. injection hU as <-.
  exists (tUp s s' A'), (tSort s').
  split; [cbn [translate_term]; now rewrite hA|]. split; [reflexivity|].
  now apply type_Up.
Qed.

Lemma translate_type_Raise Γ t A s s' :
  use_cumulativity = true ->
  Pt Γ t A -> Pt Γ A (tSort s) -> wf_sort Σ' s' ->
  leq_sort (global_ext_constraints Σ') s s' ->
  Pt Γ t (tUp s s' A).
Proof.
  intros cumulative iht ihA hs e Γ' hΓ.
  destruct (iht _ hΓ) as [t' [A' [ht [hA hty]]]].
  destruct (ihA _ hΓ) as [A'' [U [eA [hU hsort]]]].
  rewrite hA in eA. injection eA as <-.
  change (Some (tSort s) = Some U) in hU. injection hU as <-.
  exists t', (tUp s s' A').
  split; [exact ht|]. split; [cbn [translate_term]; now rewrite hA|].
  now apply type_Raise.
Qed.

Lemma translate_type_Lower Γ t A s s' :
  use_cumulativity = true ->
  Pt Γ t (tUp s s' A) -> Pt Γ A (tSort s) -> wf_sort Σ' s' ->
  leq_sort (global_ext_constraints Σ') s s' ->
  Pt Γ t A.
Proof.
  intros cumulative iht ihA hs e Γ' hΓ.
  destruct (iht _ hΓ) as [t' [T' [ht [hT hty]]]].
  destruct (ihA _ hΓ) as [A' [U [hA [hU hsort]]]].
  cbn [translate_term] in hT. rewrite hA in hT. injection hT as <-.
  change (Some (tSort s) = Some U) in hU. injection hU as <-.
  exists t', A'. split; [exact ht|]. split; [exact hA|].
  eapply type_Lower; eassumption.
Qed.

Lemma translate_arity_concl T T' s :
  arity_concl T = Some s -> translate T = Some T' ->
  arity_concl T' = Some s.
Proof.
  induction T in T', s |- *; cbn [arity_concl] in *; try discriminate.
  - intros e h. injection h as <-. exact e.
  - intros e h. cbn [translate_term] in h.
    destruct (translate T1), (translate T2) eqn:eb; try discriminate.
    injection h as <-. cbn [arity_concl]. eapply IHT2; [exact e|reflexivity].
Qed.

Lemma translate_arity_relevant T T' :
  arity_relevant T = true -> translate T = Some T' ->
  arity_relevant T' = true.
Proof.
  induction T in T' |- *; cbn [arity_relevant] in *; try discriminate.
  - intros _ h. now injection h as <-.
  - intros e h. cbn [translate_term] in h.
    destruct (translate T1), (translate T2) eqn:eb; try discriminate.
    injection h as <-. cbn [arity_relevant].
    apply andb_true_iff in e as [es hB]. apply andb_true_iff. split; [exact es|now apply IHT2].
Qed.

Lemma translate_arity_up_sort T T' s s' :
  arity_concl T = Some s -> translate T = Some T' ->
  arity_up_sort T s' = arity_up_sort T' s'.
Proof.
  induction T in T', s |- *; cbn [arity_concl] in *; try discriminate.
  - intros e h. now injection h as <-.
  - intros e h. cbn [translate_term] in h.
    destruct (translate T1), (translate T2) eqn:eb; try discriminate.
    injection h as <-. cbn [arity_up_sort]. f_equal. eapply IHT2; [exact e|reflexivity].
Qed.

Lemma translate_arity_up T T' s s' :
  arity_concl T = Some s -> translate T = Some T' ->
  translate (arity_up T s') = Some (arity_up T' s').
Proof.
  induction T in T', s |- *; cbn [arity_concl] in *; try discriminate.
  - intros e h. now injection h as <-.
  - intros e h. cbn [translate_term] in h.
    destruct (translate T1) as [A'|] eqn:ea, (translate T2) as [B'|] eqn:eb; try discriminate.
    injection h as <-. cbn [arity_up translate_term].
    rewrite ea, (translate_arity_up_sort _ _ s s' e eb).
    rewrite (IHT2 B' s e eq_refl). reflexivity.
Qed.

Lemma translate_type_UpA Γ na sa sb A B s s' sT sU t :
  use_cumulativity = true ->
  Pt Γ t (tProd na sa sb A B) ->
  Pt Γ (tProd na sa sb A B) (tSort sT) ->
  arity_concl B = Some s -> arity_relevant (tProd na sa sb A B) = true ->
  wf_sort Σ' s' -> leq_sort (global_ext_constraints Σ') s s' ->
  Pt Γ (arity_up (tProd na sa sb A B) s') (tSort sU) ->
  Pt Γ (tUpA (tProd na sa sb A B) s' t) (arity_up (tProd na sa sb A B) s').
Proof.
  intros cumulative iht ihT hcon hrel hs hle ihU Γ' hΓ.
  destruct (ihT _ hΓ) as [T' [S' [eT [eS hT]]]].
  change (Some (tSort sT) = Some S') in eS. injection eS as <-.
  pose proof eT as etype. cbn [translate_term] in eT.
  destruct (translate A) as [A'|] eqn:eA, (translate B) as [B'|] eqn:eB; try discriminate.
  injection eT as <-.
  pose proof (translate_arity_up (tProd na sa sb A B) _ s s' hcon etype) as earity.
  pose proof (translate_arity_concl _ _ _ hcon eB) as hcon'.
  pose proof (translate_arity_relevant _ _ hrel etype) as hrel'.
  destruct (iht _ hΓ) as [t' [T' [et [eT ht]]]]. rewrite etype in eT. injection eT as <-.
  destruct (ihU _ hΓ) as [U' [V' [eU [eV hU]]]]. rewrite earity in eU. injection eU as <-.
  change (Some (tSort sU) = Some V') in eV. injection eV as <-.
  exists (tUpA (tProd na sa sb A' B') s' t'), (arity_up (tProd na sa sb A' B') s').
  split.
  - cbn [translate_term]. now rewrite eA, eB, et.
  - split; [exact earity|]. eapply type_UpA; eassumption.
Qed.
End UniverseRules.

End TypingRules.

(** * Congruence and computation rules *)

Module Export ConversionRules.

(** * Congruence, fixpoints and universe raising *)

Section BinderCongruence.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation Cv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation lift_ok := (compilation_fixpoint_lift _ _ _ spec).
Local Abbreviation subst_ok := (compilation_fixpoint_substitution _ _ _ spec).

Local Lemma translate_sort_conversion Γ Γ' A B s :
  translate_context translate Γ = Some Γ' ->
  Pc Γ A B (tSort s) ->
  ∑ A' B', (translate A = Some A') × (translate B = Some B') × Cv Γ' A' B' (tSort s).
Proof.
  intros hΓ ih. destruct (ih _ hΓ) as [A' [B' [U [hA [hB [hU h]]]]]].
  change (Some (tSort s) = Some U) in hU. injection hU as <-.
  exists A', B'. exact (hA, (hB, h)).
Defined.

Local Lemma translate_binder_conversion Γ Γ' na A A2 B B2 sA sB :
  translate_context translate Γ = Some Γ' ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pc Γ A A2 (tSort sA) ->
  Pc (Γ ,, vass na sA A) B B2 (tSort sB) ->
  ∑ A' A2' B' B2',
      (translate A = Some A') × (translate A2 = Some A2')
    × (translate B = Some B') × (translate B2 = Some B2')
    × (translate_context translate (Γ ,, vass na sA A) = Some (Γ' ,, vass na sA A'))
    × lift_typing1 Ty Γ' (j_vass_s na A' sA)
    × Cv Γ' A' A2' (tSort sA)
    × Cv (Γ' ,, vass na sA A') B' B2' (tSort sB).
Proof.
  intros hΓ iht ihA ihB.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ iht) as [A' [eA ht]].
  destruct (translate_sort_conversion _ _ _ _ _ hΓ ihA) as [a [A2' [ea [eA2 hA]]]].
  rewrite eA in ea. injection ea as <-.
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as hΓA.
  destruct (translate_sort_conversion _ _ _ _ _ hΓA ihB) as [B' [B2' [eB [eB2 hB]]]].
  exists A', A2', B', B2'. exact (eA, (eA2, (eB, (eB2, (hΓA, (ht, (hA, hB))))))).
Defined.

Lemma translate_conv_Prod Γ na na' A A2 B B2 sA sA' sB sB' :
  eq_binder_annot na na' ->
  eq_sort Σ' sA sA' -> wf_sort Σ' sA' ->
  eq_sort Σ' sB sB' -> wf_sort Σ' sB' ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pc Γ A A2 (tSort sA) ->
  Pc (Γ ,, vass na sA A) B B2 (tSort sB) ->
  Pc Γ (tProd na sA sB A B) (tProd na' sA' sB' A2 B2) (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros hn hsa hwsa hsb hwsb ht ihA ihB Γ' hΓ.
  destruct (translate_binder_conversion _ _ _ _ _ _ _ _ _ hΓ ht ihA ihB)
    as [A' [A2' [B' [B2' [eA [eA2 [eB [eB2 [_ [hA [cmpA cmpB]]]]]]]]]]].
  exists (tProd na sA sB A' B'), (tProd na' sA' sB' A2' B2'),
    (tSort (Sort.sort_of_product sA sB)).
  split; [cbn [translate_term]; now rewrite eA, eB|].
  split; [cbn [translate_term]; now rewrite eA2, eB2|].
  split; [reflexivity|]. now apply conv_Prod.
Qed.

Lemma translate_conv_Lambda Γ na na' A A2 B B2 sA sA' sB sB' t u :
  eq_binder_annot na na' ->
  eq_sort Σ' sA sA' -> wf_sort Σ' sA' ->
  eq_sort Σ' sB sB' -> wf_sort Σ' sB' ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pc Γ A A2 (tSort sA) ->
  Pc (Γ ,, vass na sA A) B B2 (tSort sB) ->
  Pc (Γ ,, vass na sA A) t u B ->
  Pc Γ (tLambda na sA sB A B t) (tLambda na' sA' sB' A2 B2 u) (tProd na sA sB A B).
Proof.
  intros hn hsa hwsa hsb hwsb ht ihA ihB ih Γ' hΓ.
  destruct (translate_binder_conversion _ _ _ _ _ _ _ _ _ hΓ ht ihA ihB)
    as [A' [A2' [B' [B2' [eA [eA2 [eB [eB2 [hΓA [hA [cmpA cmpB]]]]]]]]]]].
  destruct (ih _ hΓA) as [t' [u' [type' [et [eu [etype h]]]]]].
  rewrite eB in etype. injection etype as <-.
  exists (tLambda na sA sB A' B' t'), (tLambda na' sA' sB' A2' B2' u'), (tProd na sA sB A' B').
  split; [cbn [translate_term]; now rewrite eA, eB, et|].
  split; [cbn [translate_term]; now rewrite eA2, eB2, eu|].
  split; [cbn [translate_term]; now rewrite eA, eB|]. now apply conv_Lambda.
Qed.

Lemma translate_conv_App Γ na na' A A2 B B2 sA sA' sB sB' t t2 u u2 :
  Src (Γ ,, vass na sA A) B (tSort sB) ->
  Src Γ u A ->
  eq_binder_annot na na' ->
  eq_sort Σ' sA sA' -> wf_sort Σ' sA' ->
  eq_sort Σ' sB sB' -> wf_sort Σ' sB' ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pc Γ A A2 (tSort sA) ->
  Pc (Γ ,, vass na sA A) B B2 (tSort sB) ->
  Pc Γ t t2 (tProd na sA sB A B) -> Pc Γ u u2 A ->
  Pc Γ (tApp na sA sB A B t u) (tApp na' sA' sB' A2 B2 t2 u2) (B {0 := u}).
Proof.
  intros source_B source_u hn hsa hwsa hsb hwsb ht ihA ihB iht ihu Γ' hΓ.
  destruct (translate_binder_conversion _ _ _ _ _ _ _ _ _ hΓ ht ihA ihB)
    as [A' [A2' [B' [B2' [eA [eA2 [eB [eB2 [_ [hA [cmpA cmpB]]]]]]]]]]].
  destruct (iht _ hΓ) as [t' [t2' [type' [et [et2 [etype ct]]]]]].
  cbn [translate_term] in etype. rewrite eA, eB in etype. injection etype as <-.
  destruct (ihu _ hΓ) as [u' [u2' [domain' [eu [eu2 [edomain cu]]]]]].
  rewrite eA in edomain. injection edomain as <-.
  exists (tApp na sA sB A' B' t' u'), (tApp na' sA' sB' A2' B2' t2' u2'), (B' {0 := u'}).
  split; [cbn [translate_term]; now rewrite eA, eB, et, eu|].
  split; [cbn [translate_term]; now rewrite eA2, eB2, et2, eu2|].
  split.
  - exact (@translate_typed_subst_one pc cf gc_source translate_tFix Σ Σ' wfΣ
      lift_ok subst_ok _ _ _ _ _ _ _ _ source_B source_u eB eu).

  - now apply conv_App.
Qed.

Lemma translate_conv_LetIn Γ (na na' : aname) a a2 A A2 B B2 sA sA' sB t t2 :
  Src (Γ ,, vdef na sA a A) B (tSort sB) ->
  Src Γ a A ->
  eq_binder_annot na na' -> eq_sort Σ' sA sA' -> wf_sort Σ' sA' ->
  lift_typing1 Pt Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  Pc Γ a a2 A -> Pc Γ A A2 (tSort sA) ->
  Pc (Γ ,, vdef na sA a A) B B2 (tSort sB) ->
  Pc (Γ ,, vdef na sA a A) t t2 B ->
  Pc Γ (tLetIn na sA a A t B) (tLetIn na' sA' a2 A2 t2 B2) (B {0 := a}).
Proof.
  intros source_B source_a hn hsa hwsa iht iha ihA ihB ih Γ' hΓ.
  destruct (translate_definition _ _ _ _ _ _ _ _ hΓ iht) as [A' [a' [eA [ea ht]]]].
  destruct (translate_sort_conversion _ _ _ _ _ hΓ ihA) as [A0 [A2' [eA0 [eA2 cA]]]].
  rewrite eA in eA0. injection eA0 as <-.
  pose proof (translate_vdef _ _ Γ Γ' na sA a a' A A' hΓ eA ea) as hΓA.
  destruct (translate_sort_conversion _ _ _ _ _ hΓA ihB) as [B' [B2' [eB [eB2 cB]]]].
  destruct (iha _ hΓ) as [a0 [a2' [A0 [ea0 [ea2 [eA0 ca]]]]]].
  rewrite ea in ea0. rewrite eA in eA0. injection ea0 as <-. injection eA0 as <-.
  destruct (ih _ hΓA) as [t' [t2' [B0 [et [et2 [eB0 ct]]]]]].
  rewrite eB in eB0. injection eB0 as <-.
  exists (tLetIn na sA a' A' t' B'), (tLetIn na' sA' a2' A2' t2' B2'), (B' {0 := a'}).
  split; [cbn [translate_term]; now rewrite ea, eA, et, eB|].
  split; [cbn [translate_term]; now rewrite ea2, eA2, et2, eB2|].
  split.
  - exact (@translate_typed_subst_one pc cf gc_source translate_tFix Σ Σ' wfΣ
      lift_ok subst_ok _ _ _ _ _ _ _ _ source_B source_a eB ea).

  - now eapply conv_LetIn.
Qed.

Lemma translate_conv_PI Γ t u A :
  Pt Γ t A -> Pt Γ u A ->
  is_irrelevant (fun _ => Pt) Σ' Γ A ->
  Pc Γ t u A.
Proof.
  intros iht ihu [s [ihA hs]] Γ' hΓ.
  destruct (iht _ hΓ) as [t' [A' [et [eA ht]]]].
  destruct (ihu _ hΓ) as [u' [A0 [eu [eA0 hu]]]].
  rewrite eA in eA0. injection eA0 as <-.
  exists t', u', A'. split; [exact et|]. split; [exact eu|]. split; [exact eA|].
  apply conv_PI; auto. exists s. split; [|exact hs].
  exact (translated_typing_at _ _ _ _ A (tSort s) _ _ hΓ eA eq_refl ihA).
Qed.

Lemma translate_conv_eta_fun Γ na t u A B sA sB :
  lift_typing1 Src Γ (j_vass_s na A sA) ->
  Src (Γ ,, vass na sA A) B (tSort sB) ->
  Src Γ t (tProd na sA sB A B) ->
  Src Γ u (tProd na sA sB A B) ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt Γ t (tProd na sA sB A B) ->
  Pt Γ u (tProd na sA sB A B) ->
  Pc (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
  Pc Γ t u (tProd na sA sB A B).
Proof.
  intros [_ [source_sort [source_A _]]] source_B source_t source_u iha ihB iht ihu ih Γ' hΓ.
  change (Src Γ A (tSort source_sort)) in source_A.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ iha) as [A' [eA hA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as hΓA.
  destruct (ihB _ hΓA) as [B' [U [eB [eU hB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  assert (eprod : translate (tProd na sA sB A B) = Some (tProd na sA sB A' B')).
  { cbn [translate_term]. now rewrite eA, eB. }
  destruct (iht _ hΓ) as [t' [T' [et [eT ht]]]].
  destruct (ihu _ hΓ) as [u' [U' [eu [eU hu]]]].
  rewrite eprod in eT, eU. injection eT as <-. injection eU as <-.
  exists t', u', (tProd na sA sB A' B').
  split; [exact et|]. split; [exact eu|]. split; [exact eprod|].
  apply conv_η_fun; auto.
  destruct (ih _ hΓA) as [x [y [D [ex [ey [ed cv]]]]]].
  rewrite eB in ed. injection ed as <-.
  cbn [translate_term] in ex, ey.
  rewrite (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ _ _ _ wfΣ lift_ok source_A 1 0 _ eA),
          (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ _ _ _ wfΣ lift_ok source_B 1 1 _ eB) in ex, ey.
  rewrite (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ _ _ _ wfΣ lift_ok source_t 1 0 _ et) in ex.
  rewrite (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ _ _ _ wfΣ lift_ok source_u 1 0 _ eu) in ey.
  cbn [option_map] in ex, ey. injection ex as <-. injection ey as <-.
  exact cv.
Qed.
End BinderCongruence.

Lemma translated_conversion_at {cf : checker_flags} {gc_target : GuardChecker}
    translate_tFix Σ' Γ Γ' t u A t' u' A' :
  let translate := translate_term translate_tFix Σ' in
  translate_context translate Γ = Some Γ' ->
  translate t = Some t' -> translate u = Some u' -> translate A = Some A' ->
  @translated_conversion cf gc_target translate_tFix Σ' Γ t u A ->
  @convSpec0 cf gc_target (@typing cf gc_target) Σ' Γ' t' u' A'.
Proof.
  cbv zeta. intros hΓ et eu eA ih.
  destruct (ih _ hΓ) as [x [y [U [ex [ey [eU h]]]]]].
  rewrite et in ex. rewrite eu in ey. rewrite eA in eU.
  injection ex as <-. injection ey as <-. injection eU as <-. exact h.
Defined.

Section FixpointCongruence.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ')
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Cv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').

Local Lemma translate_conv_defs_in Γ Γ' Δ Δ' defs defs2 defs' defs2' :
  signatures_lift translate_tFix Σ' defs ->
  translate_context translate Γ = Some Γ' ->
  translate_context translate (Γ ,,, Δ) = Some (Γ' ,,, Δ') ->
  #|Δ| = #|Δ'| ->
  translate_mfixpoint translate defs = Some defs' ->
  translate_mfixpoint translate defs2 = Some defs2' ->
  All2 (fun d e =>
      Pc Γ d.(dtype) e.(dtype) (tSort d.(dsort)) ×
      Pc (Γ ,,, Δ) d.(dbody) e.(dbody) (lift0 #|Δ| d.(dtype)) ×
      Box (d.(rarg) = e.(rarg)) × Box (eq_binder_annot d.(dname) e.(dname)) ×
      Box (eq_sort Σ d.(dsort) e.(dsort))) defs defs2 ->
  All2 (fun d e =>
      Cv Γ' d.(dtype) e.(dtype) (tSort d.(dsort)) ×
      Cv (Γ' ,,, Δ') d.(dbody) e.(dbody) (lift0 #|Δ'| d.(dtype)) ×
      Box (d.(rarg) = e.(rarg)) × Box (eq_binder_annot d.(dname) e.(dname)) ×
      Box (eq_sort Σ' d.(dsort) e.(dsort))) defs' defs2'.
Proof.
  intros lift_ok hΓ hΔ hlen hdefs hdefs2 h.
  apply translate_list_as_All2 in hdefs, hdefs2.
  induction h in defs', defs2', hdefs, hdefs2, lift_ok |- *.
  - inversion hdefs; inversion hdefs2; constructor.
  - inversion hdefs as [|? d' ? tail' ed etail]; subst.
    inversion hdefs2 as [|? e' ? tail2' ee etail2]; subst.
    destruct r as [hTy [hBody [[hr] [[hna] [hSort]]]]].
    destruct (translate_def_inv _ _ _ ed) as [eT1 [eb1 [en1 [es1 er1]]]].
    destruct (translate_def_inv _ _ _ ee) as [eT2 [eb2 [en2 [es2 er2]]]].
    inversion lift_ok as [|? ? head tail]; subst.
    constructor; [|now apply IHh].
    split.
    + rewrite <- es1. exact (translated_conversion_at _ _ _ _ _ _ (tSort (dsort x)) _ _ _ hΓ eT1 eT2 eq_refl hTy).
    + split.
      * pose proof (head #|Δ| 0 _ eT1) as elt.
        rewrite <- hlen.
        exact (translated_conversion_at _ _ _ _ _ _ _ _ _ _ hΔ eb1 eb2 elt hBody).
      * split.
        -- exact (box (eq_trans (eq_sym er1) (eq_trans hr er2))).
        -- split.
           ++ refine (box (eq_rect _ (fun b : aname => eq_binder_annot (dname d') b) _ _ en2)).
              exact (eq_rect _ (fun a : aname => eq_binder_annot a (dname y)) hna _ en1).
           ++ constructor. change (eq_sort Σ' (dsort d') (dsort e')).
              rewrite (compile_global_ext_constraints _ _ _ env).
              refine (eq_rect _ (fun b => eq_sort Σ (dsort d') b) _ _ es2).
              exact (eq_rect _ (fun a => eq_sort Σ a (dsort y)) hSort _ es1).
Qed.

Lemma translate_conv_mfixpoint Γ Γ' defs defs2 defs' defs2' :
  signatures_lift translate_tFix Σ' defs ->
  translate_context translate Γ = Some Γ' ->
  translate_mfixpoint translate defs = Some defs' ->
  translate_mfixpoint translate defs2 = Some defs2' ->
  conv_mfixpoint Pc (eq_sort Σ) Γ defs defs2 ->
  conv_mfixpoint Cv (eq_sort Σ') Γ' defs' defs2'.
Proof.
  intros lift_ok hΓ hd hd2 h.
  eapply translate_conv_defs_in; [exact lift_ok|exact hΓ| | |exact hd|exact hd2|exact h].
  - apply translate_context_app; [exact hΓ|]. exact (translate_fix_context _ _ _ _ lift_ok hd).
  - rewrite !fix_context_length. exact (translate_list_length _ _ _ hd).
Qed.

Lemma translate_conv_mfixpoint_up Γ Γ' defs defs2 defs' defs2' :
  translate_context translate Γ = Some Γ' ->
  translate_mfixpoint translate defs = Some defs' ->
  translate_mfixpoint translate defs2 = Some defs2' ->
  conv_mfixpoint_up Pc (leq_sort (global_ext_constraints Σ)) Γ defs defs2 ->
  conv_mfixpoint_up Cv (leq_sort (global_ext_constraints Σ')) Γ' defs' defs2'.
Proof.
  intros hΓ hdefs hdefs2 h.
  apply translate_list_as_All2 in hdefs, hdefs2. unfold conv_mfixpoint_up in *.
  induction h in defs', defs2', hdefs, hdefs2 |- *.
  - inversion hdefs; inversion hdefs2; constructor.
  - inversion hdefs as [|? d' ? tail' ed etail]; subst.
    inversion hdefs2 as [|? e' ? tail2' ee etail2]; subst.
    destruct r as [hTy [[hb] [[hr] [[hna] [hSort]]]]].
    destruct (translate_def_inv _ _ _ ed) as [eT1 [eb1 [en1 [es1 er1]]]].
    destruct (translate_def_inv _ _ _ ee) as [eT2 [eb2 [en2 [es2 er2]]]].
    constructor; [|now apply IHh].
    split.
    + rewrite <- es1, <- es2.
      eapply (translated_conversion_at _ _ _ _ _ _ (tSort (dsort y)));
        [exact hΓ|exact eT2| |reflexivity|exact hTy].
      cbn [translate_term]. now rewrite eT1.
    + split.
      * constructor. rewrite hb in eb1. rewrite eb1 in eb2. now injection eb2.
      * split.
        -- exact (box (eq_trans (eq_sym er1) (eq_trans hr er2))).
        -- split.
           ++ constructor. try rewrite <- en1; try rewrite <- en2; exact hna.
           ++ constructor.
              rewrite (compile_global_ext_constraints _ _ _ env).
              refine (eq_rect _ (fun b => leq_sort (global_ext_constraints Σ) (dsort d') b) _ _ es2).
              exact (eq_rect _ (fun a => leq_sort (global_ext_constraints Σ) a (dsort y)) hSort _ es1).
Qed.

Context {pc : PositivityCriterion} {stable : @PositivityStable pc}
  {gcc_target : @GuardCheckerCorrect cf gc_target}
  (wfΣ' : @wf pc cf gc_target Σ'.1).
Context {gcc_source : @GuardCheckerCorrect cf gc_source}
  (wfΣ : @wf pc cf gc_source Σ.1).

(** Lift the original types to the declared sorts of the comparison block.
    The bodies coincide, so the remaining comparison is ordinary congruence. *)
Local Lemma split_raising Γ defs other :
  conv_mfixpoint_up Cv (leq_sort (global_ext_constraints Σ')) Γ defs other ->
  All_def_body_c (@typing cf gc_target Σ') (fix_context other) Γ other ->
  ∑ raised, mfix_raises Σ' defs raised ×
    conv_mfixpoint Cv (eq_sort Σ') Γ other raised.
Proof.
  intros comparison bodies.
  pose proof (All_def_body_of_c bodies) as typed. clear bodies.
  unfold conv_mfixpoint. revert typed. generalize (fix_context other).
  induction comparison as [|d e ds es [types [[body] [[arg] [[name] [le]]]]] rest ih];
    intros ctx typed.
  - exists []. split; constructor.
  - inversion typed as [|? ? hbody tail]; subst.
    destruct (ih ctx tail) as [raised [lifts congr]].
    exists (up_def e.(dsort) d :: raised). split.
    + constructor; [|exact lifts]. exists e.(dsort). split; [reflexivity|].
      split; [|exact le]. exact (typing_wf_sort wfΣ' (conv_typing wfΣ' _ _ _ _ types).1).
    + constructor; [|exact congr]. split; [exact types|].
      cbn [up_def dbody dname rarg dsort]. rewrite body, arg, name.
      split; [exact (conv_Refl _ _ _ _ _ hbody.1)|].
      split; [constructor; reflexivity|]. split; constructor; [reflexivity|apply eq_sort_refl].
Qed.

(** The same explicit lifts can be made before translating the block. *)
Local Lemma pullback_raising defs translated raised :
  translate_mfixpoint translate defs = Some translated ->
  mfix_raises Σ' translated raised ->
  ∑ source, mfix_raises Σ defs source × translate_mfixpoint translate source = Some raised.
Proof.
  intros translated_at lifts. apply translate_list_as_All2 in translated_at.
  induction translated_at as [|d e ds es translated_d rest ih] in raised, lifts |- *.
  - inversion lifts; subst. exists []. split; constructor.
  - inversion lifts as [|? lifted ? tail hhead htail]; subst.
    destruct hhead as [s [-> [valid le]]].
    destruct (ih tail htail) as [source [raised_source tr]].
    destruct (translate_def_inv _ _ _ translated_d) as [ty [body [name [sort arg]]]].
    exists (up_def s d :: source). split.
    + constructor; [|exact raised_source]. exists s. split; [reflexivity|]. split.
      * unfold wf_sort, wf_universe in *. now rewrite (compile_global_ext_levels _ _ _ env) in valid.
      * rewrite sort. now rewrite (compile_global_ext_constraints _ _ _ env) in le.
    + apply translate_list_as_All2. constructor; [|now apply translate_list_as_All2].
      unfold translate_def. cbn [up_def dtype dbody dsort rarg dname translate_term].
      now rewrite ty, body, name, sort, arg.
Qed.

Lemma translate_conv_fix_up Γ defs raised_defs i T :
  use_cumulativity = true ->
  @typing_compilation_motive cf gc_source gc_target translate_tFix Σ Σ' Γ (tFix defs i) T ->
  @typing_compilation_motive cf gc_source gc_target translate_tFix Σ Σ' Γ (tFix raised_defs i) T ->
  conv_mfixpoint_up Pc (leq_sort (global_ext_constraints Σ)) Γ defs raised_defs ->
  Pc Γ (tFix raised_defs i) (tFix defs i) T.
Proof.
  intros cumulative [iht hhead] [iht_raised hhead_raised] hm Γ' hΓ.
  destruct (hhead defs i eq_refl _ hΓ) as (translated_defs & hdefs & hs & [d hi] & local & types & bodies & _).
  destruct (hhead_raised raised_defs i eq_refl _ hΓ) as (translated_raised_defs & hraised & hs2 & [d2 hi2] & _ & types2 & bodies2 & compiled_raised).
  destruct (iht _ hΓ) as [compiled_term [T' [et [eT ht]]]].
  destruct (iht_raised _ hΓ) as [compiled_raised_term [U [eraise [eU htr]]]].
  rewrite eT in eU. injection eU as <-.
  exists compiled_raised_term, compiled_term, T'. split; [exact eraise|].
  split; [exact et|]. split; [exact eT|].
  rewrite (translate_term_tFix _ _ _ _ _ hdefs) in et.
  rewrite (translate_term_tFix _ _ _ _ _ hraised) in eraise.
  destruct (split_raising _ _ _ (translate_conv_mfixpoint_up _ _ _ _ _ _ hΓ hdefs hraised hm)
    bodies2) as [middle [lifts congr]].
  destruct (pullback_raising _ _ _ hdefs lifts) as [source [raises tr]].
  destruct hs as [ctx guarded src_types src_bodies shape].
  destruct (raised_block Σ wfΣ cumulative Γ defs source ctx (All_def_type_of_c src_types)
    (All_def_body_of_c src_bodies) raises) as [_ [_ [src_types' src_bodies']]].
  pose proof (raises_raised_mfix _ raises) as explicit_lifts.
  assert (hs : @typed_fixpoint_block cf gc_source Σ Γ source).
  { constructor.
    - exact ctx.
    - exact (guard_raise Fix Σ Γ _ _ explicit_lifts guarded).
    - exact (All_def_type_c_of src_types').
    - exact (All_def_body_c_of src_bodies').
    - exact (wf_fixpoint_raised Σ defs source shape explicit_lifts). }
  destruct (raised_block Σ' wfΣ' cumulative Γ' translated_defs middle local (All_def_type_of_c types)
    (All_def_body_of_c bodies) lifts) as [_ [_ [mt mb]]].
  pose proof (All_def_type_c_of mt) as mt'.
  pose proof (All_def_body_c_of mb) as mb'.
  pose proof (compilation_fixpoint_typing _ _ _ spec Γ Γ' source middle hΓ tr hs (Build_translated_fixpoint_block _ _ _ local mt' mb')) as members.
  destruct (All2_nth_error_Some _ _ congr hi2) as [member [index [types_eq _]]].
  destruct (Alli_nth_error _ _ _ _ _ _ members index) as [term [encoded typed]].
  assert (hmiddle : @typing cf gc_target Σ' Γ' term d2.(dtype)).
  { eapply type_Conv; [exact typed|exact (conv_typing wfΣ' _ _ _ _ types_eq).1|now apply conv_Sym]. }
  destruct (Alli_nth_error _ _ _ _ _ _ compiled_raised hi2) as [out [hout tout]].
  change (translate_tFix Σ' translated_raised_defs i = Some out) in hout.
  rewrite eraise in hout. injection hout as <-.
  pose proof (compilation_fixpoint_congruence _ _ _ spec Γ Γ' raised_defs source
    translated_raised_defs middle i d2 compiled_raised_term term hΓ hraised tr hs2 hs
    (Build_translated_fixpoint_block _ _ _ local types2 bodies2)
    (Build_translated_fixpoint_block _ _ _ local mt' mb') congr hi2 eraise encoded tout hmiddle) as compared.
  pose proof (conversion_retype wfΣ' compared htr) as at_type.
  eapply conv_Trans; [exact (typing_closed_context htr)|exact at_type|].
  exact (compilation_fixpoint_raising _ _ _ spec Γ Γ' defs source translated_defs middle
    i T' compiled_term term cumulative hΓ hdefs tr lifts et encoded ht (conv_typing wfΣ' _ _ _ _ at_type).2).
Qed.

Lemma translate_conv_Fix (wf_source : @wf pc cf gc_source Σ.1) Γ defs defs2 i d :
  nth_error defs i = Some d ->
  @typed_fixpoint_block cf gc_source Σ Γ defs -> @typed_fixpoint_block cf gc_source Σ Γ defs2 ->
  @compiled_fixpoint_head cf gc_source gc_target translate_tFix Σ Σ' Γ (tFix defs i) ->
  @compiled_fixpoint_head cf gc_source gc_target translate_tFix Σ Σ' Γ (tFix defs2 i) ->
  conv_mfixpoint Pc (eq_sort Σ) Γ defs defs2 ->
  Pc Γ (tFix defs i) (tFix defs2 i) d.(dtype).
Proof.
  intros hi hs hs2 hh hh2 hcv Γ' hΓ.
  destruct (hh defs i eq_refl _ hΓ) as (defs' & hdefs & _ & _ & local & types1 & bodies1 & hc).
  destruct (hh2 defs2 i eq_refl _ hΓ) as (defs2' & hdefs2 & _ & _ & _ & types2 & bodies2 & hc2).
  destruct (translate_mfixpoint_nth _ _ _ _ _ hdefs hi) as [d' [hi' ed]].
  pose proof (typed_signatures_lift _ _ _ _ _ wf_source spec hs) as lift_ok.
  pose proof (translate_conv_mfixpoint _ _ _ _ _ _ lift_ok hΓ hdefs hdefs2 hcv) as hcv'.
  assert (hsel : ∑ d2', nth_error defs2' i = Some d2').
  { unfold conv_mfixpoint in hcv'.
    destruct (All2_nth_error_Some _ _ hcv' hi') as [d2' [hlookup _]].
    exists d2'. exact hlookup. }
  destruct hsel as [d2' hi2'].
  destruct (Alli_nth_error _ _ _ _ _ _ hc hi') as [compiled_term [et hty]].
  destruct (Alli_nth_error _ _ _ _ _ _ hc2 hi2') as [other_compiled_term [et2 hty2]].
  exists compiled_term, other_compiled_term, d'.(dtype).
  split; [now rewrite (translate_term_tFix _ _ _ _ _ hdefs)|].
  split; [now rewrite (translate_term_tFix _ _ _ _ _ hdefs2)|].
  split; [exact (translate_def_inv _ _ _ ed).1|].
  destruct (All2_nth_error_Some _ _ hcv' hi') as [other [at_other [eqty _]]].
  rewrite hi2' in at_other. injection at_other as <-.
  refine (compilation_fixpoint_congruence _ _ _ spec Γ Γ' defs defs2 defs' defs2'
    i d' compiled_term other_compiled_term hΓ hdefs hdefs2 hs hs2
    (Build_translated_fixpoint_block _ _ _ local types1 bodies1)
    (Build_translated_fixpoint_block _ _ _ local types2 bodies2) hcv' hi' et et2 hty _).
  eapply type_Conv; [exact hty2|exact (conv_typing wfΣ' _ _ _ _ eqty).1|now apply conv_Sym].
Qed.
End FixpointCongruence.

Section UniverseConversion.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').

Local Lemma translate_sorted_term Γ Γ' A s :
  translate_context translate Γ = Some Γ' -> Pt Γ A (tSort s) ->
  ∑ A', (translate A = Some A') × Ty Γ' A' (tSort s).
Proof.
  intros hΓ ih.
  destruct (ih _ hΓ) as [A' [U [eA [eU hA]]]].
  change (Some (tSort s) = Some U) in eU. injection eU as <-.
  exists A'. exact (eA, hA).
Defined.

Lemma translate_conv_Raise Γ t u A s s' :
  use_cumulativity = true ->
  Pc Γ t u A -> Pt Γ A (tSort s) ->
  wf_sort Σ' s' -> leq_sort (global_ext_constraints Σ') s s' ->
  Pc Γ t u (tUp s s' A).
Proof.
  intros cumulative ih ihA hs hle Γ' hΓ.
  destruct (translate_sorted_term _ _ _ _ hΓ ihA) as [A' [eA hA]].
  destruct (ih _ hΓ) as [t' [u' [A0 [et [eu [eA0 h]]]]]].
  rewrite eA in eA0. injection eA0 as <-.
  exists t', u', (tUp s s' A'). split; [exact et|]. split; [exact eu|].
  split; [cbn [translate_term]; now rewrite eA|].
  now apply conv_Raise.
Qed.

Lemma translate_conv_Lower Γ t u A s s' :
  use_cumulativity = true ->
  Pc Γ t u (tUp s s' A) -> Pt Γ A (tSort s) ->
  wf_sort Σ' s' -> leq_sort (global_ext_constraints Σ') s s' ->
  Pc Γ t u A.
Proof.
  intros cumulative ih ihA hs hle Γ' hΓ.
  destruct (translate_sorted_term _ _ _ _ hΓ ihA) as [A' [eA hA]].
  destruct (ih _ hΓ) as [t' [u' [A0 [et [eu [eA0 h]]]]]].
  cbn [translate_term] in eA0. rewrite eA in eA0. injection eA0 as <-.
  exists t', u', A'. split; [exact et|]. split; [exact eu|]. split; [exact eA|].
  eapply conv_Lower; eassumption.
Qed.

Lemma translate_conv_Up Γ A B s s' t t' :
  use_cumulativity = true ->
  wf_sort Σ' s -> wf_sort Σ' s' -> wf_sort Σ' t -> wf_sort Σ' t' ->
  eq_sort Σ' s t -> eq_sort Σ' s' t' ->
  leq_sort (global_ext_constraints Σ') s s' ->
  leq_sort (global_ext_constraints Σ') t t' ->
  Pc Γ A B (tSort s) ->
  Pc Γ (tUp s s' A) (tUp t t' B) (tSort s').
Proof.
  intros cumulative hs hs' ht ht' e e' le le' ih Γ' hΓ.
  destruct (translate_sort_conversion _ _ _ _ _ _ _ hΓ ih) as [A' [B' [eA [eB h]]]].
  exists (tUp s s' A'), (tUp t t' B'), (tSort s').
  split; [cbn [translate_term]; now rewrite eA|].
  split; [cbn [translate_term]; now rewrite eB|]. split; [reflexivity|].
  now apply conv_Up.
Qed.

Lemma translate_conv_up_refl Γ A s s' :
  use_cumulativity = true ->
  Pt Γ A (tSort s) -> wf_sort Σ' s' -> eq_sort Σ' s s' ->
  Pc Γ (tUp s s' A) A (tSort s').
Proof.
  intros cumulative ih hs e Γ' hΓ.
  destruct (translate_sorted_term _ _ _ _ hΓ ih) as [A' [eA hA]].
  exists (tUp s s' A'), A', (tSort s').
  split; [cbn [translate_term]; now rewrite eA|].
  split; [exact eA|]. split; [reflexivity|]. now apply conv_up_refl.
Qed.

Lemma translate_conv_up_up Γ A s s' s'' :
  use_cumulativity = true ->
  Pt Γ A (tSort s) -> wf_sort Σ' s' -> wf_sort Σ' s'' ->
  leq_sort (global_ext_constraints Σ') s s' ->
  leq_sort (global_ext_constraints Σ') s' s'' ->
  Pc Γ (tUp s' s'' (tUp s s' A)) (tUp s s'' A) (tSort s'').
Proof.
  intros cumulative ih hs' hs'' hle hle' Γ' hΓ.
  destruct (translate_sorted_term _ _ _ _ hΓ ih) as [A' [eA hA]].
  exists (tUp s' s'' (tUp s s' A')), (tUp s s'' A'), (tSort s'').
  split; [cbn [translate_term]; now rewrite eA|].
  split; [cbn [translate_term]; now rewrite eA|]. split; [reflexivity|].
  now apply conv_up_up.
Qed.

Lemma translate_conv_up_Prod Γ na A B sA sB s' :
  use_cumulativity = true ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  wf_sort Σ' s' -> leq_sort (global_ext_constraints Σ') (Sort.sort_of_product sA sB) s' ->
  Pc Γ (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B))
    (tProd na sA s' A (tUp sB s' B)) (tSort s').
Proof.
  intros cumulative ihA ihB hs' le Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ ihA) as [A' [eA hA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as hΓA.
  destruct (translate_sorted_term _ _ _ _ hΓA ihB) as [B' [eB hB]].
  exists (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A' B')),
    (tProd na sA s' A' (tUp sB s' B')), (tSort s').
  split; [cbn [translate_term]; now rewrite eA, eB|].
  split; [cbn [translate_term]; now rewrite eA, eB|]. split; [reflexivity|].
  now apply conv_up_Prod.
Qed.

Lemma translate_conv_up_dom Γ na A B s1 s1' s2 :
  use_cumulativity = true ->
  lift_typing1 Pt Γ (j_vass_s na A s1) ->
  Pt (Γ ,, vass na s1 A) B (tSort s2) ->
  Pt (Γ ,, vass na s1' (tUp s1 s1' A)) B (tSort s2) ->
  wf_sort Σ' s1' -> wf_sort Σ' (Sort.sort_of_product s1' s2) ->
  leq_sort (global_ext_constraints Σ') s1 s1' ->
  Pc Γ (tProd na s1' s2 (tUp s1 s1' A) B)
    (tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 A B))
    (tSort (Sort.sort_of_product s1' s2)).
Proof.
  intros cumulative ihA ihB ihB2 hw1 hw2 le Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ ihA) as [A' [eA hA]].
  pose proof (translate_vass _ _ Γ Γ' na s1 A A' hΓ eA) as hΓA.
  destruct (translate_sorted_term _ _ _ _ hΓA ihB) as [B' [eB hB]].
  assert (eUp : translate (tUp s1 s1' A) = Some (tUp s1 s1' A')).
  { cbn [translate_term]. now rewrite eA. }
  pose proof (translate_vass _ _ Γ Γ' na s1' _ _ hΓ eUp) as hΓUp.
  pose proof (translated_typing_at _ _ _ _ B (tSort s2) _ _ hΓUp eB eq_refl ihB2) as hB2.
  exists (tProd na s1' s2 (tUp s1 s1' A') B'),
    (tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 A' B')),
    (tSort (Sort.sort_of_product s1' s2)).
  split; [cbn [translate_term]; now rewrite eA, eB|].
  split; [cbn [translate_term]; now rewrite eA, eB|]. split; [reflexivity|].
  now apply conv_up_dom.
Qed.

End UniverseConversion.

(** * Primitive values and literals *)

Section Literals.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation Cv := (fun Γ t u T => @convSpec0 cf gc_target (@typing cf gc_target) Σ' Γ t u T).

Lemma translate_conv_nat_view Γ ind value T :
  Pt Γ (tNat ind value) T -> Pt Γ (nat_literal_view ind value) T ->
  Pc Γ (tNat ind value) (nat_literal_view ind value) T.
Proof.
  intros hn hv Γ' hΓ.
  destruct (hn _ hΓ) as [n' [T' [en [eT tn]]]].
  injection en as <-.
  destruct (hv _ hΓ) as [v' [U' [ev [eU tv]]]].
  rewrite eT in eU. injection eU as <-.
  assert (he : translate (nat_literal_view ind value) = Some (nat_literal_view ind value)).
  { unfold nat_literal_view. destruct (NatLit.pred_view value); reflexivity. }
  rewrite he in ev. injection ev as <-.
  exists (tNat ind value), (nat_literal_view ind value), T'.
  repeat split; try reflexivity; try assumption. now apply conv_nat_view.
Qed.

Lemma translate_conv_str_view Γ names payload expansion T :
  Pt Γ (tStr names payload expansion) T -> Pt Γ expansion T ->
  Pc Γ (tStr names payload expansion) expansion T.
Proof.
  intros hs he Γ' hΓ.
  destruct (he _ hΓ) as [e' [T' [ee [eT te]]]].
  destruct (hs _ hΓ) as [s' [U' [es [eU ts]]]].
  rewrite eT in eU. injection eU as <-.
  cbn [translate_term] in es. rewrite ee in es. injection es as <-.
  exists (tStr names payload e'), e', T'.
  repeat split; try assumption.
  - cbn [translate_term]. now rewrite ee.
  - now apply conv_str_view.
Qed.

Local Lemma compile_array_values Γ Γ' A A' values :
  translate_context translate Γ = Some Γ' -> translate A = Some A' ->
  All (fun v => Pt Γ v A) values ->
  ∑ values', (translate_list translate values = Some values') × All (fun v => Ty Γ' v A') values'.
Proof.
  intros hΓ hA h. induction h as [|v vs hv hvs ih].
  - exists []. split; constructor.
  - destruct ih as [vs' [evs tvs]].
    destruct (hv _ hΓ) as [v' [T' [ev [eT tv]]]].
    rewrite hA in eT. injection eT as <-.
    exists (v' :: vs'). split.
    + unfold translate_list in *; cbn [map map_option_out]; now rewrite ev, evs.
    + now constructor.
Qed.

Lemma translate_primitive_hyps Γ Γ' p :
  translate_context translate Γ = Some Γ' ->
  primitive_typing_hyps (fun _ => Pt) Σ Γ p ->
  ∑ p', (RecursionSyntax.prim_mapo translate p = Some p') ×
    primitive_typing_hyps (@typing cf gc_target) Σ' Γ' p'.
Proof.
  intros hΓ h. destruct h as [| | |a hw ha hd hv]; try (eexists; split; [reflexivity|constructor]).
  destruct (ha _ hΓ) as [A' [T' [eA [eT tA]]]].
  injection eT as <-.
  destruct (hd _ hΓ) as [d' [U' [ed [eU td]]]].
  rewrite eA in eU. injection eU as <-.
  destruct (compile_array_values _ _ _ _ _ hΓ eA hv) as [vs' [ev tv]].
  eexists (primArray; primArrayModel {| array_universe := array_universe a;
     array_type := A'; array_default := d'; array_value := vs' |}).
  split.
  - cbn [RecursionSyntax.prim_mapo RecursionSyntax.obind]. unfold translate_list in ev.
    now rewrite eA, ed, ev.
  - constructor; cbn; try assumption.
    unfold wf_universe in *. rewrite (compile_global_ext_levels _ _ _ env). exact hw.
Qed.

Lemma translate_prim_type p p' key :
  RecursionSyntax.prim_mapo translate p = Some p' ->
  (prim_val_tag p = prim_val_tag p') × (translate (prim_type p key) = Some (prim_type p' key)).
Proof.
  intros h. destruct p as [tag []]; cbn [RecursionSyntax.prim_mapo RecursionSyntax.obind] in h.
  1-3: injection h as <-; split; reflexivity.
  match type of h with context [translate (array_type ?a)] => rename a into a0 end.
  destruct (translate (array_type a0)) eqn:eA, (translate (array_default a0)),
    (map_option_out (map translate (array_value a0))); try discriminate.
  injection h as <-. split; [reflexivity|].
  repeat rewrite prim_type_equation_4. cbn [translate_term]. now rewrite eA.
Qed.

Lemma translate_primitive_constant tag key :
  primitive_constant Σ tag = Some key -> primitive_constant Σ' tag = Some key.
Proof.
  unfold primitive_constant. destruct tag; intros h. all: etransitivity; [|exact h]; f_equal; apply (compilation_retroknowledge _ _ _ env).
Qed.

Context (wfΣ : @wf pc cf gc_source Σ.1).

Lemma translate_primitive_declared tag key cd :
  declared_constant Σ key cd -> primitive_invariants tag cd ->
  ∑ cd', declared_constant Σ' key cd' × primitive_invariants tag cd'.
Proof.
  intros hdecl hinv.
  destruct (compile_declared_constant _ _ _ wfΣ env _ _ hdecl)
    as [cd' [hdecl' [ety [eb eu]]]].
  exists cd'. split; [exact hdecl'|].
  destruct tag; destruct hinv as [hty hb hu];
    rewrite hty in ety; injection ety as ety;
    rewrite hb in eb; injection eb as eb.
  all: constructor; [symmetry; exact ety|symmetry; exact eb|now rewrite <- eu].
Qed.

Lemma translate_type_Prim Γ p key cd :
  All_local_env (lift_typing1 Pt) Γ ->
  primitive_constant Σ (prim_val_tag p) = Some key ->
  declared_constant Σ key cd -> primitive_invariants (prim_val_tag p) cd ->
  primitive_typing_hyps (fun _ => Pt) Σ Γ p ->
  Pt Γ (tPrim p) (prim_type p key).
Proof.
  intros hw hk hc hi hp Γ' hΓ.
  destruct (translate_primitive_hyps _ _ _ hΓ hp) as [p' [ep tp]].
  destruct (translate_prim_type _ _ key ep) as [etag et].
  destruct (translate_primitive_declared _ _ _ hc hi) as [cd' [hc' hi']].
  exists (tPrim p'), (prim_type p' key). split.
  - cbn [translate_term]. now rewrite ep.
  - split; [exact et|].
    eapply type_Prim.
    + apply wf_local_c_of_wf_local. exact (translate_local_env_at _ _ _ _ hw hΓ).
    + rewrite <- etag. now apply translate_primitive_constant.
    + exact hc'.
    + now rewrite <- etag.
    + exact tp.
Qed.

Lemma translate_array_conversion Γ Γ' A A' values values' tvs tvs' :
  translate_context translate Γ = Some Γ' ->
  translate A = Some A' ->
  translate_list translate values = Some tvs ->
  translate_list translate values' = Some tvs' ->
  All2 (fun x y => Pc Γ x y A) values values' ->
  All2 (fun x y => Cv Γ' x y A') tvs tvs'.
Proof.
  intros hΓ hA hvs hvs' hconv.
  apply translate_list_as_All2 in hvs, hvs'.
  induction hconv in tvs, tvs', hvs, hvs' |- *.
  - inversion hvs; inversion hvs'; constructor.
  - inversion hvs as [|? tx ? xs ex0 exs]; subst.
    inversion hvs' as [|? ty ? ys ey0 eys]; subst. constructor.
    + destruct (r _ hΓ) as [x' [y' [A'' [ex [ey [et h]]]]]].
      rewrite hA in et. injection et as <-.
      rewrite ex0 in ex. rewrite ey0 in ey.
      injection ex as <-. injection ey as <-. exact h.
    + eapply IHhconv; eassumption.
Qed.

Lemma translate_conv_prims Γ Γ' p q p' q' :
  translate_context translate Γ = Some Γ' ->
  RecursionSyntax.prim_mapo translate p = Some p' ->
  RecursionSyntax.prim_mapo translate q = Some q' ->
  conv_prims Pc (eq_universe Σ) Γ p q ->
  conv_prims Cv (eq_universe Σ') Γ' p' q'.
Proof.
  intros hΓ ep eq h. destruct h as [| | |a b heu ha hd hv].
  1-3: injection ep as <-; injection eq as <-; constructor.
  cbn [RecursionSyntax.prim_mapo RecursionSyntax.obind] in ep, eq.
  destruct (ha _ hΓ) as [A' [B' [U' [eA [eB [eU tA]]]]]].
  injection eU as <-.
  destruct (hd _ hΓ) as [d' [e' [T' [ed [ee [eT td]]]]]].
  rewrite eA in eT. injection eT as <-.
  rewrite eA, ed in ep. rewrite eB, ee in eq.
  destruct (translate_list translate (array_value a)) as [vs'|] eqn:ev,
    (translate_list translate (array_value b)) as [ws'|] eqn:ew;
    unfold translate_list in ev, ew; rewrite ev in ep; rewrite ew in eq;
    try discriminate.
  injection ep as <-. injection eq as <-.
  constructor; cbn; try assumption.
  - unfold eq_universe in *. rewrite (compile_global_ext_constraints _ _ _ env). exact heu.
  - eapply translate_array_conversion; eassumption.
Qed.

Lemma translate_conv_Prim Γ p q key cd :
  All_local_env (lift_typing1 Pt) Γ ->
  primitive_constant Σ (prim_val_tag p) = Some key ->
  declared_constant Σ key cd -> primitive_invariants (prim_val_tag p) cd ->
  primitive_typing_hyps (fun _ => Pt) Σ Γ p ->
  primitive_typing_hyps (fun _ => Pt) Σ Γ q ->
  conv_prims Pc (eq_universe Σ) Γ p q ->
  Pc Γ (tPrim p) (tPrim q) (prim_type p key).
Proof.
  intros hw hk hc hi hp hq hconv Γ' hΓ.
  destruct (translate_primitive_hyps _ _ _ hΓ hp) as [p' [ep tp]].
  destruct (translate_primitive_hyps _ _ _ hΓ hq) as [q' [eq tq]].
  destruct (translate_prim_type _ _ key ep) as [etag et].
  destruct (translate_primitive_declared _ _ _ hc hi) as [cd' [hc' hi']].
  exists (tPrim p'), (tPrim q'), (prim_type p' key).
  split; [cbn [translate_term]; now rewrite ep|].
  split; [cbn [translate_term]; now rewrite eq|].
  split; [exact et|].
  eapply conv_Prim.
  - exact (translate_local_env_at _ _ _ _ hw hΓ).
  - rewrite <- etag. now apply translate_primitive_constant.
  - exact hc'.
  - now rewrite <- etag.
  - exact tp.
  - exact tq.
  - eapply translate_conv_prims; eassumption.
Qed.

Lemma translate_literal_spine term head args :
  spine_of term head args ->
  forall term', translate term = Some term' ->
    ∑ args', (translate_list translate args = Some args') × spine_of term' head args'.
Proof.
  induction 1 as [s s' t h args hs ih|A s' t h args hs ih|na sA sB A B f0 a h args hs ih|c u|i u args|i k u args|i v]; intros term' e; cbn [translate_term] in e.
  - destruct (translate t) eqn:et; try discriminate. injection e as <-.
    destruct (ih _ eq_refl) as [args' [eargs hsp]].
    exists args'. split; [exact eargs|now constructor].
  - destruct (translate A), (translate t) eqn:et; try discriminate. injection e as <-.
    destruct (ih _ eq_refl) as [args' [eargs hsp]].
    exists args'. split; [exact eargs|now constructor].
  - destruct (translate A), (translate B), (translate f0), (translate a) eqn:ea; try discriminate.
    injection e as <-.
    destruct (ih _ eq_refl) as [args' [eargs hsp]].
    eexists (_ ++ [_]). split.
    + eapply translate_list_app; [exact eargs|].
      unfold translate_list. cbn. now rewrite ea.
    + now constructor.
  - injection e as <-. exists []. split; constructor.
  - destruct (translate_list translate args) eqn:ea; try discriminate. injection e as <-.
    eexists. split; [reflexivity|constructor].
  - destruct (translate_list translate args) eqn:ea; try discriminate. injection e as <-.
    eexists. split; [reflexivity|constructor].
  - injection e as <-. exists []. split; constructor.
Qed.

Local Ltac translate_spine_arguments h :=
  apply translate_list_as_All2 in h;
  repeat match type of h with
  | All2 _ (_ :: _) _ =>
    let e := fresh "e_arg" in inversion h as [|? ? ? ? e ?]; clear h; subst;
    match goal with H : All2 _ _ _ |- _ => rename H into h end
  end;
  inversion h; clear h; subst.

Lemma translate_string_list_shape names payload expansion :
  string_list_shape names payload expansion ->
  forall expansion', translate expansion = Some expansion' ->
    string_list_shape names payload expansion'.
Proof.
  induction payload in expansion |- *; cbn [string_list_shape].
  - intros [ch [hlist hchar]] expansion' he.
    destruct (translate_literal_spine _ _ _ hlist _ he) as [args' [ea hs]].
    translate_spine_arguments ea.
    destruct (translate_literal_spine _ _ _ hchar _ e_arg) as [char_args [ec hch]].
    translate_spine_arguments ec.
    eexists. exact (hs, hch).
  - intros [ch [x [v [rest [hlist [hchar [hof [hn hr]]]]]]]] expansion' he.
    destruct (translate_literal_spine _ _ _ hlist _ he) as [args' [ea hs]].
    translate_spine_arguments ea.
    destruct (translate_literal_spine _ _ _ hchar _ e_arg) as [char_args [ec hch]].
    translate_spine_arguments ec.
    destruct (translate_literal_spine _ _ _ hof _ e_arg0) as [of_args [eof hof']].
    translate_spine_arguments eof.
    destruct (translate_literal_spine _ _ _ hn _ e_arg2) as [nat_args [en hn']].
    translate_spine_arguments en.
    eexists _, _, _, _. repeat split; try eassumption.
    eapply IHpayload; eassumption.
Qed.

Lemma translate_string_shape names payload expansion expansion' :
  string_shape names payload expansion ->
  translate expansion = Some expansion' ->
  string_shape names payload expansion'.
Proof.
  intros [l [hsp hl]] he.
  destruct (translate_literal_spine _ _ _ hsp _ he) as [args' [ea hs]].
  translate_spine_arguments ea.
  eexists. split; [exact hs|]. eapply translate_string_list_shape; eassumption.
Qed.

Lemma translate_literal_inductive_lookup key md :
  lookup_env Σ.1 key = Some (InductiveDecl md) ->
  ∑ md', (lookup_env Σ'.1 key = Some (InductiveDecl md')) ×
    (translate_mutual_inductive_body translate md = Some md') ×
    (translate_list (translate_one_inductive_body translate) md.(ind_bodies) = Some md'.(ind_bodies)).
Proof.
  intros found.
  destruct (compilation_lookup _ _ _ env _ _ found) as [target [found' et]].
  cbn [translate_global_decl] in et.
  destruct (translate_mutual_inductive_body translate md) as [md'|] eqn:em; try discriminate.
  injection et as <-.
  exists md'. split; [exact found'|]. split; [reflexivity|].
  unfold translate_mutual_inductive_body in em.
  destruct (translate_context translate (ind_params md)),
    (translate_list (translate_one_inductive_body translate) (ind_bodies md));
    try discriminate. injection em as <-. reflexivity.
Qed.

Lemma translate_string_registered names :
  string_registered Σ names = true -> string_registered Σ' names = true.
Proof.
  unfold string_registered.
  intros h. apply Bool.andb_true_iff in h as [hu hn].
  apply Bool.andb_true_iff. split; [exact hu|].
  rewrite forallb_forall in *. intros ind hi. specialize (hn _ hi).
  unfold registered_inductive in *.
  destruct (lookup_env Σ (inductive_mind ind)) as [[cd|md]|] eqn:ef; try discriminate.
  destruct (nth_error (ind_bodies md) (inductive_ind ind)) as [id|] eqn:nth; try discriminate.
  destruct (translate_literal_inductive_lookup _ _ ef) as [md' [ef' [_ em]]].
  destruct (translate_list_nth_error _ _ _ _ _ em nth) as [id' [nth' _]].
  change (lookup_env Σ (inductive_mind ind) = Some (InductiveDecl md)) in ef.
  fold (fst_ctx Σ') in ef'. now rewrite ef', nth'.
Qed.

Lemma translate_type_Str Γ names payload expansion :
  Pt Γ expansion (string_type names) ->
  string_registered Σ names = true ->
  string_shape names payload expansion ->
  Pt Γ (tStr names payload expansion) (string_type names).
Proof.
  intros he hr hshape Γ' hΓ.
  destruct (he _ hΓ) as [e' [T' [ee [et te]]]].
  injection et as <-.
  exists (tStr names payload e'), (string_type names).
  split; [cbn [translate_term]; now rewrite ee|]. split; [reflexivity|].
  apply type_Str; [exact te| now apply translate_string_registered|].
  eapply translate_string_shape; eassumption.
Qed.

Lemma translate_literal_self_view key t :
  literal_self_view key t -> translate t = Some t.
Proof.
  induction 1 as [|s s' t h ih]; cbn [translate_term]; auto.
  now rewrite ih.
Qed.

Lemma translate_literal_successor key cd cd' :
  translate_constructor_body translate cd = Some cd' ->
  literal_constructor_view key cd ->
  literal_constructor_view key cd'.
Proof.
  intros ec [field args no_body indices self].
  destruct (compile_constructor_fields _ _ _ _ ec) as [ea [ei _]].
  rewrite args in ea. rewrite indices in ei. cbn in ei.
  assert (efield : translate_decl translate field = Some field).
  { unfold translate_decl, translate_optional. rewrite no_body, (translate_literal_self_view _ _ self).
    destruct field as [? [?|] ? ?]; try discriminate; reflexivity. }
  change (translate_list (translate_decl translate) [field] = Some (cstr_args cd')) in ea.
  unfold translate_list in ea. cbn [map map_option_out] in ea.
  rewrite efield in ea. cbn in ea.
  injection ea as ea. injection ei as ei.
  exact {| literal_field := field; literal_field_arguments := eq_sym ea;
           literal_field_body := no_body; literal_field_indices := eq_sym ei;
           literal_field_self := self |}.
Qed.

Lemma translate_literal_nullary cd cd' :
  translate_constructor_body translate cd = Some cd' ->
  PCUICLiteralRegistration.nullary cd -> PCUICLiteralRegistration.nullary cd'.
Proof.
  intros ec [h1 h2].
  destruct (compile_constructor_fields _ _ _ _ ec) as [ea [ei _]].
  rewrite h1 in ea. rewrite h2 in ei. cbn in ea, ei. split; congruence.
Qed.

Lemma translate_literal_header md md' id id' :
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate id = Some id' ->
  PCUICLiteralRegistration.header md id ->
  PCUICLiteralRegistration.header md' id'.
Proof.
  unfold PCUICLiteralRegistration.header.
  intros em ei (hfin & hnpars & hpars & hu & hv & hind & hs & hr & he & hp).
  unfold translate_mutual_inductive_body in em. rewrite hpars in em. cbn in em.
  destruct (translate_list (translate_one_inductive_body translate) (ind_bodies md)); try discriminate.
  injection em as <-.
  unfold translate_one_inductive_body in ei. rewrite hind, hp in ei. cbn in ei.
  destruct (translate (ind_type id)),
    (translate_list (translate_constructor_body translate) (ind_ctors id)); try discriminate.
  injection ei as <-. repeat split; assumption.
Qed.

Lemma translate_type_Nat Γ key value md (view : literal_nat_rule_view key md) :
  All_local_env (lift_typing1 Pt) Γ ->
  lookup_env Σ.1 key = Some (InductiveDecl md) ->
  Pt Γ (tNat (mkInd key 0) value) (tInd (mkInd key 0) [] []).
Proof.
  intros hw ef Γ' hΓ.
  destruct (translate_literal_inductive_lookup _ _ ef) as [md' [ef' [em eb]]].
  destruct view as [id cd0 cd1 nid hh ec hzero hsucc].
  destruct (translate_list_nth_error _ _ _ _ _ eb nid) as [id' [nid' ei]].
  destruct (compile_inductive_component _ _ _ _ ei) as [_ [ecs _]].
  rewrite ec in ecs. apply translate_list_as_All2 in ecs.
  inversion ecs as [|? cd0' ? tail ec0 e1]; subst.
  inversion e1 as [|? cd1' ? tail' ec1 e2]; subst. inversion e2; subst.
  assert (view' : literal_nat_rule_view key md').
  { refine {| literal_rule_body := id'; literal_rule_zero := cd0'; literal_rule_next := cd1' |}.
    - exact nid'.
    - eapply translate_literal_header; eassumption.
    - congruence.
    - eapply translate_literal_nullary; eassumption.
    - eapply translate_literal_successor; eassumption. }
  exists (tNat (mkInd key 0) value), (tInd (mkInd key 0) [] []).
  split; [reflexivity|]. split; [reflexivity|].
  eapply type_Nat with (view := view'); [|exact ef'].
  apply wf_local_c_of_wf_local. exact (translate_local_env_at _ _ _ _ hw hΓ).
Qed.

End Literals.

(** * Case analysis *)

Lemma translate_context_upto_names f Γ Δ Δ' :
  eq_context_upto_names Γ Δ ->
  translate_context f Δ = Some Δ' ->
  ∑ Γ', (translate_context f Γ = Some Γ') × eq_context_upto_names Γ' Δ'.
Proof.
  intros h e. induction h in Δ', e |- *.
  - change (Some [] = Some Δ') in e. injection e as <-.
    exists []. split; constructor.
  - apply translate_list_as_All2 in e.
    inversion e as [|? y' ? tail ey etail]; subst.
    apply translate_list_as_All2 in etail.
    destruct (IHh _ etail) as [Γ' [hΓ' hnames]].
    destruct r as [na na' s A hna |na na' s b A hna];
      unfold translate_decl, translate_optional in ey; cbn in ey;
      destruct (f A) as [A'|] eqn:eA; try discriminate.
    + injection ey as <-. exists (vass na s A' :: Γ'). split.
      * apply translate_list_as_All2. constructor; [|now apply translate_list_as_All2].
        unfold translate_decl, translate_optional. cbn. now rewrite eA.
      * constructor; [now constructor|exact hnames].
    + destruct (f b) as [b'|] eqn:eb; try discriminate.
      injection ey as <-. exists (vdef na s b' A' :: Γ'). split.
      * apply translate_list_as_All2. constructor; [|now apply translate_list_as_All2].
        unfold translate_decl, translate_optional. cbn. now rewrite eA, eb.
      * constructor; [now constructor|exact hnames].
Qed.

Lemma translate_reln_identity translate_tFix Σ Δ acc n :
  translate_list (translate_term translate_tFix Σ) acc = Some acc ->
  translate_list (translate_term translate_tFix Σ) (reln acc n Δ) =
    Some (reln acc n Δ).
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in acc, n |- *; cbn [reln]; auto.
  intros e. apply ih.
  unfold translate_list in *. cbn [map map_option_out translate_term]. now rewrite e.
Qed.

Lemma translate_to_extended_list translate_tFix Σ Δ :
  translate_list (translate_term translate_tFix Σ) (to_extended_list Δ) =
    Some (to_extended_list Δ).
Proof. apply translate_reln_identity. reflexivity. Qed.

Section TypedMatchSyntax.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ')
  (declaration_subst : forall kn md, declared_minductive Σ.1 kn md ->
    @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix (Σ.1,ind_universes md) Σ')
  (inst_ok : compile_tFix_instance translate_tFix Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation stable := (stable_translation translate_tFix Σ').
Local Abbreviation contexts := (stable_context translate_tFix Σ').

Local Lemma typed_inductive_name idecl idecl' :
  translate_one_inductive_body translate idecl = Some idecl' ->
  idecl.(ind_name) = idecl'.(ind_name).
Proof.
  intros translated. unfold translate_one_inductive_body in translated.
  repeat match type of translated with
  | (let* x := ?a in _) = Some _ => destruct a; try discriminate
  end.
  now injection translated as <-.
Qed.

Lemma compile_typed_ind_predicate_context ind md md' idecl idecl' :
  declared_inductive Σ.1 ind md idecl ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate idecl = Some idecl' ->
  translate_context translate (ind_predicate_context ind md idecl) =
    Some (ind_predicate_context ind md' idecl').
Proof.
  intros declared hm hi.
  destruct (compile_inductive_parameters _ _ _ _ hm) as [ep [eu _]].
  destruct (compile_inductive_component _ _ _ _ hi) as [ei [_ [_ [es [_ er]]]]].
  destruct (stable_declared_ind_contexts translate_tFix Σ Σ' wfΣ declaration_subst
    ind md idecl _ _ declared ep ei) as [parameters indices].
  apply stable_context_result. eapply stable_ind_predicate_context; eauto using typed_inductive_name.
Qed.

Lemma compile_typed_cstr_branch_context ind k md idecl md' cd cd' :
  declared_constructor Σ.1 (ind,k) md idecl cd ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_constructor_body translate cd = Some cd' ->
  translate_context translate (cstr_branch_context ind md cd) =
    Some (cstr_branch_context ind md' cd').
Proof.
  intros declared hm hc.
  destruct (compile_inductive_parameters _ _ _ _ hm) as [ep _].
  destruct (compile_constructor_fields _ _ _ _ hc) as [ea _].
  destruct (stable_declared_cstr_contexts translate_tFix Σ Σ' wfΣ declaration_subst
    ind k md idecl cd _ _ declared ep ea) as [parameters fields].
  apply stable_context_result. now apply stable_cstr_branch_context.
Qed.

Lemma stable_typed_ind_predicate_context_instance Γ ind md md' idecl idecl' u :
  All_local_env (lift_typing1 Src) Γ ->
  declared_inductive Σ.1 ind md idecl ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate idecl = Some idecl' ->
  contexts (subst_instance u (ind_predicate_context ind md idecl))
    (subst_instance u (ind_predicate_context ind md' idecl')).
Proof.
  intros source_context declared instance hm hi.
  destruct (compile_inductive_parameters _ _ _ _ hm) as [ep [eu _]].
  destruct (compile_inductive_component _ _ _ _ hi) as [ei [_ [_ [es [_ er]]]]].
  pose proof (translate_subst_instance_context _ _ u _ _ inst_ok ep) as ep'.
  pose proof (translate_subst_instance_context _ _ u _ _ inst_ok ei) as ei'.
  destruct (stable_declared_ind_contexts_instance translate_tFix Σ Σ' wfΣ
    (compilation_fixpoint_substitution _ _ _ spec) Γ ind md idecl u _ _
    source_context declared instance ep' ei') as [parameters indices].
  eapply stable_ind_predicate_context_instance; eauto using typed_inductive_name.
Qed.

Lemma stable_typed_cstr_branch_context_instance Γ ind k md idecl md' cd cd' u :
  All_local_env (lift_typing1 Src) Γ ->
  declared_constructor Σ.1 (ind,k) md idecl cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_constructor_body translate cd = Some cd' ->
  contexts (subst_instance u (cstr_branch_context ind md cd))
    (subst_instance u (cstr_branch_context ind md' cd')).
Proof.
  intros source_context declared instance hm hc.
  destruct (compile_inductive_parameters _ _ _ _ hm) as [ep _].
  destruct (compile_constructor_fields _ _ _ _ hc) as [ea _].
  pose proof (translate_subst_instance_context _ _ u _ _ inst_ok ep) as ep'.
  pose proof (translate_subst_instance_context _ _ u _ _ inst_ok ea) as ea'.
  destruct (stable_declared_cstr_contexts_instance translate_tFix Σ Σ' wfΣ
    (compilation_fixpoint_substitution _ _ _ spec) Γ ind k md idecl cd u _ _
    source_context declared instance ep' ea') as [parameters fields].
  now apply stable_cstr_branch_context_instance.
Qed.

Lemma stable_typed_case_predicate_fields Γ ind md md' idecl idecl' p p' :
  All_local_env (lift_typing1 Src) Γ ->
  declared_inductive Σ.1 ind md idecl ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  All (fun t => ∑ T, Src Γ t T) p.(pparams) ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate idecl = Some idecl' ->
  translate_list translate p.(pparams) = Some p'.(pparams) ->
  p.(puinst) = p'.(puinst) ->
  translate_context translate p.(pcontext) = Some p'.(pcontext) ->
  contexts (case_predicate_context ind md idecl p) (case_predicate_context ind md' idecl' p').
Proof.
  intros source_context declared instance typed_params hm hi params_at universe cache_at.
  apply stable_case_predicate_context.
  - rewrite <- universe. eapply stable_typed_ind_predicate_context_instance; eassumption.
  - eapply (stable_typed_arguments translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec)); eassumption.
  - now apply (translate_forget_types translate).
Qed.

Lemma stable_typed_case_branch_fields Γ ind k md idecl md' cd cd' p p' cache cache' :
  All_local_env (lift_typing1 Src) Γ ->
  declared_constructor Σ.1 (ind,k) md idecl cd ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  All (fun t => ∑ T, Src Γ t T) p.(pparams) ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_constructor_body translate cd = Some cd' ->
  translate_list translate p.(pparams) = Some p'.(pparams) ->
  p.(puinst) = p'.(puinst) ->
  translate_context translate cache = Some cache' ->
  contexts (case_branch_context ind md p (forget_types cache) cd)
    (case_branch_context ind md' p' (forget_types cache') cd').
Proof.
  intros source_context declared instance typed_params hm hc params_at universe cache_at.
  unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  rewrite <- (translate_forget_types _ _ _ cache_at).
  apply stable_context_set_binder_names. unfold inst_case_context.
  apply stable_context_subst.
  - apply All2_rev. eapply (stable_typed_arguments translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec)); eassumption.
  - rewrite <- universe. eapply stable_typed_cstr_branch_context_instance; eassumption.
Qed.

Lemma compile_typed_case_branch_type Γ ci md md' idecl idecl' p p' b b' ps i cd cd' :
  All_local_env (lift_typing1 Src) Γ ->
  declared_constructor Σ.1 (ci,i) md idecl cd ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  All (fun t => ∑ T, Src Γ t T) p.(pparams) ->
  Src (Γ ,,, case_predicate_context ci md idecl p) p.(preturn) (tSort ps) ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate idecl = Some idecl' ->
  translate_constructor_body translate cd = Some cd' ->
  translate_predicate translate p = Some p' ->
  translate_branch translate b = Some b' ->
  let source_branch := case_branch_type ci md idecl p b
    (case_motive (case_predicate_context ci md idecl p) p) i cd in
  let target_branch := case_branch_type ci md' idecl' p' b'
    (case_motive (case_predicate_context ci md' idecl' p') p') i cd' in
  (translate_context translate source_branch.1 = Some target_branch.1) ×
  (translate source_branch.2 = Some target_branch.2).
Proof.
  intros source_context declared instance typed_params return_typed hm hi hc ep eb.
  assert (predicate_fields :
    (translate_list translate p.(pparams) = Some p'.(pparams)) ×
    (translate_context translate p.(pcontext) = Some p'.(pcontext)) ×
    (translate p.(preturn) = Some p'.(preturn)) ×
    (p.(puinst) = p'.(puinst)) × (p.(psort) = p'.(psort))).
  { unfold translate_predicate in ep.
    destruct (translate_list translate p.(pparams)), (translate_list translate p.(pindices)),
      (translate_context translate p.(pcontext)), (translate p.(preturn)); try discriminate.
    injection ep as <-. cbn. repeat split; reflexivity. }
  destruct predicate_fields as [eparams [epctx [eret [euniv esort]]]].
  assert (branch_cache : translate_context translate b.(bcontext) = Some b'.(bcontext)).
  { unfold translate_branch in eb. destruct (translate_context translate b.(bcontext)),
      (translate b.(bbody)); try discriminate. injection eb as <-. reflexivity. }
  assert (params : All2 stable p.(pparams) p'.(pparams)).
  { exact (stable_typed_arguments translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ typed_params eparams). }
  assert (predicate_context : contexts (case_predicate_context ci md idecl p)
    (case_predicate_context ci md' idecl' p')).
  { apply stable_case_predicate_context; [|exact params|exact (translate_forget_types translate _ _ epctx)].
    rewrite <- euniv. eapply stable_typed_ind_predicate_context_instance;
      [exact source_context|exact (proj1 declared)|exact instance|exact hm|exact hi]. }
  assert (branch_context : contexts (case_branch_context ci md p (forget_types b.(bcontext)) cd)
    (case_branch_context ci md' p' (forget_types b'.(bcontext)) cd')).
  { apply stable_case_branch_context; [|exact params|exact (translate_forget_types translate _ _ branch_cache)].
    rewrite <- euniv. eapply stable_typed_cstr_branch_context_instance;
      [exact source_context|exact declared|exact instance|exact hm|exact hc]. }
  destruct (compile_inductive_parameters _ _ _ _ hm) as [epars _].
  destruct (compile_constructor_fields _ _ _ _ hc) as [ecargs [ecindices _]].
  pose proof (translate_subst_instance_context _ _ p.(puinst) _ _ inst_ok epars) as inst_params.
  pose proof (translate_subst_instance_context _ _ p.(puinst) _ _ inst_ok ecargs) as inst_args.
  destruct (stable_declared_cstr_contexts_instance translate_tFix Σ Σ' wfΣ
    (compilation_fixpoint_substitution _ _ _ spec) Γ ci i md idecl cd p.(puinst) _ _
    source_context declared instance inst_params inst_args) as [params_context _].
  destruct (stable_declared_cstr_contexts translate_tFix Σ Σ' wfΣ declaration_subst ci i md idecl cd
    _ _ declared epars ecargs) as [_ raw_fields].
  assert (indices_at : translate_list translate (map (subst_instance_constr p.(puinst)) cd.(cstr_indices)) =
    Some (map (subst_instance_constr p.(puinst)) cd'.(cstr_indices))).
  { apply translate_list_as_All2 in ecindices. apply translate_list_as_All2.
    induction ecindices; constructor; auto.
    now apply translate_term_subst_instance. }
  pose proof (stable_cstr_indices translate_tFix Σ Σ' wfΣ
    (compilation_fixpoint_substitution _ _ _ spec) Γ ci i md idecl cd p.(puinst) _
    source_context declared instance indices_at) as indices.
  assert (motive : stable (case_motive (case_predicate_context ci md idecl p) p)
    (case_motive (case_predicate_context ci md' idecl' p') p')).
  { apply stable_case_motive; [exact predicate_context| |exact esort].
    eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ
      (compilation_fixpoint_substitution _ _ _ spec)); eassumption. }
  pose proof (stable_case_branch_type translate_tFix Σ' ci md md' idecl idecl' p p' b b'
    (case_motive (case_predicate_context ci md idecl p) p)
    (case_motive (case_predicate_context ci md' idecl' p') p')
    i cd cd' branch_context predicate_context) as branch.
  rewrite <- euniv in branch.
  specialize (branch params_context indices params
    (stable_context_to_extended_list _ _ _ _ 0 raw_fields) motive
    (translate_list_length _ _ _ ecargs) eq_refl esort).
  split; [exact (stable_context_result _ _ _ _ branch.1)|].
  exact (stable_translation_result _ _ _ _ branch.2).
Qed.

Local Lemma case_cache_names_instance u Γ Δ :
  eq_context_upto_names Γ Δ ->
  eq_context_upto_names (subst_instance u Γ) (subst_instance u Δ).
Proof.
  intro names. induction names; cbn [subst_instance subst_instance_context]; constructor; auto.
  destruct r; constructor; auto.
Qed.
Lemma stable_typed_inst_case_predicate_context Γ (ci : case_info)
    md md' idecl idecl' p p' ps indices :
  declared_inductive Σ.1 ci.(ci_ind) md idecl ->
  case_side_conditions
    (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_source Σ0)) Δ)
    (@typing cf gc_source) Σ Γ ci p ps md idecl indices
    (case_predicate_context ci md idecl p) ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate idecl = Some idecl' ->
  translate_predicate translate p = Some p' ->
  contexts (inst_case_predicate_context p) (inst_case_predicate_context p').
Proof.
  intros declared [hn hpred hu hctx heq helim hrel hargs hfin heta hindices hsort] hm hi ep.
  pose proof (All_local_env_app_inv hctx).1 as source_context.
  pose proof (ctx_inst_arguments_are_typable Σ Γ _ _ hargs) as typed_arguments.
  destruct (All_app typed_arguments) as [typed_params _].
  unfold translate_predicate in ep.
  destruct (translate_list translate p.(pparams)) as [params'|] eqn:params_at,
    (translate_list translate p.(pindices)) as [indices'|] eqn:indices_at,
    (translate_context translate p.(pcontext)) as [cache'|] eqn:cache_at,
    (translate p.(preturn)) as [return'|] eqn:return_at; try discriminate.
  injection ep as <-.
  change (contexts (inst_case_context p.(pparams) p.(puinst) p.(pcontext))
    (inst_case_context params' p.(puinst) cache')).
  apply stable_inst_case_context.
  - eapply (stable_typed_arguments translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec)); eassumption.
  - eapply stable_context_upto_names_result.
    + exact (case_cache_names_instance p.(puinst) _ _ heq).
    + eapply stable_typed_ind_predicate_context_instance; eassumption.
    + exact (translate_subst_instance_context _ _ p.(puinst) _ _ inst_ok cache_at).
Qed.

Lemma stable_instantiated_branch_caches
    (Wf : global_env_ext -> context -> Type)
    (P : global_env_ext -> context -> term -> term -> Type)
    Γ (ci : case_info) md md' idecl idecl' p p' ps motive branches branches' :
  All_local_env (lift_typing1 Src) Γ ->
  declared_inductive Σ.1 ci md idecl ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  All (fun t => ∑ T, Src Γ t T) p.(pparams) ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate idecl = Some idecl' ->
  translate_predicate translate p = Some p' ->
  translate_branches translate branches = Some branches' ->
  case_branch_typing Wf P Σ Γ ci p ps md idecl motive branches ->
  All2 (fun br br' => contexts (inst_case_branch_context p br)
    (inst_case_branch_context p' br')) branches branches'.
Proof.
  intros source_context declared instance typed_params hm hi ep eb source.
  destruct source as [_ walk].
  assert (metadata : (translate_list translate p.(pparams) = Some p'.(pparams)) ×
    (p.(puinst) = p'.(puinst))).
  { unfold translate_predicate in ep.
    destruct (translate_list translate p.(pparams)), (translate_list translate p.(pindices)),
      (translate_context translate p.(pcontext)), (translate p.(preturn)); try discriminate.
    injection ep as <-. cbn. split; reflexivity. }
  destruct metadata as [params_at universe].
  destruct (compile_inductive_component _ _ _ _ hi) as [_ [ctors_at _]].
  pose proof (translate_list_length _ _ _ eb) as length.
  apply translate_list_as_All2 in eb, ctors_at.
  apply All2_from_nth_error; [exact length|].
  intros n br br' bound source_at target_at.
  destruct (All2i_nth_error_r _ _ _ _ _ _ walk source_at) as [cd [ctor_at [cache _]]].
  cbn [Nat.add] in cache.
  destruct (All2_nth_error_Some _ _ ctors_at ctor_at) as [cd' [_ ctor_translated]].
  pose proof (All2_nth_error _ _ _ eb source_at target_at) as branch_translated.
  assert (declared_ctor : declared_constructor Σ.1 (ci.(ci_ind),n) md idecl cd) by (split; assumption).
  assert (canonical : translate_context translate (cstr_branch_context ci md cd) =
    Some (cstr_branch_context ci md' cd')).
  { eapply compile_typed_cstr_branch_context; eassumption. }
  assert (cache_at : translate_context translate br.(bcontext) = Some br'.(bcontext)).
  { unfold translate_branch in branch_translated.
    destruct (translate_context translate br.(bcontext)), (translate br.(bbody)); try discriminate.
    injection branch_translated as <-. reflexivity. }
  destruct (translate_context_upto_names _ _ _ _ cache canonical) as [cache' [translated_cache target_cache]].
  rewrite cache_at in translated_cache. injection translated_cache as <-.
  assert (stable_cache : contexts
    (case_branch_context ci md p (forget_types br.(bcontext)) cd)
    (case_branch_context ci md' p' (forget_types br'.(bcontext)) cd')).
  { eapply stable_typed_case_branch_fields; eassumption. }
  rewrite (PCUICRenameTyp.case_branch_context_eq cache),
    (PCUICRenameTyp.case_branch_context_eq target_cache) in stable_cache.
  exact stable_cache.
Qed.

End TypedMatchSyntax.

Lemma translate_list_app_inv {A B} (f : A -> option B) xs ys zs :
  translate_list f (xs ++ ys) = Some zs ->
  ∑ xs' ys', (zs = xs' ++ ys') ×
    (translate_list f xs = Some xs') × (translate_list f ys = Some ys').
Proof.
  intros h. apply translate_list_as_All2 in h.
  destruct (All2_app_inv_l _ _ _ _ _ _ h) as [xs' [ys' [e [hx hy]]]].
  exists xs', ys'. split; [exact e|]. split; now apply translate_list_as_All2.
Qed.

Lemma translate_case_metadata translate_tFix Σ idecl idecl' :
  translate_one_inductive_body (translate_term translate_tFix Σ) idecl = Some idecl' ->
  (ind_name idecl = ind_name idecl') × (eta_record idecl = eta_record idecl').
Proof.
  set (f := translate_term translate_tFix Σ).
  intros et.
  assert (hn : ind_name idecl = ind_name idecl').
  { unfold translate_one_inductive_body in et.
    repeat match type of et with
    | (let* x := ?a in _) = Some _ => destruct a; try discriminate
    end.
    now injection et as <-. }
  split; [exact hn|].
  destruct (compile_inductive_component _ _ _ _ et) as [ei [ec [ep _]]].
  pose proof (translate_list_length _ _ _ ep) as hprojs.
  unfold eta_record.
  apply translate_list_as_All2 in ec, ei.
  destruct ec as [|cd cd' ctors ctors' hc hctors]; [reflexivity|].
  destruct hctors; [|reflexivity]. destruct ei; [|reflexivity].
  cbn [ind_ctors ind_indices].
  destruct (compile_constructor_fields _ _ _ _ hc) as [eargs _].
  now rewrite hprojs, (translate_context_assumptions f _ _ eargs).
Qed.

Lemma ctx_inst_pair (P Q : context -> term -> term -> Type) Γ args Δ :
  ctx_inst P Γ args Δ -> ctx_inst Q Γ args Δ ->
  ctx_inst (fun Γ t T => P Γ t T × Q Γ t T) Γ args Δ.
Proof.
  intros first. induction first; intros second; inversion second; subst;
    constructor; auto.
Qed.

Section TypedCaseComparisons.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ')
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation SrcConv := (@convSpec0 cf gc_source (@typing cf gc_source) Σ).
Local Abbreviation Conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').
Local Abbreviation contexts := (stable_context translate_tFix Σ').

Local Lemma typed_compile_cache_comparison Γ Γ' Δ Δ' :
  translate_context translate Γ = Some Γ' -> translate_context translate Δ = Some Δ' ->
  eq_context_upto_names Γ Δ -> eq_context_upto_names Γ' Δ'.
Proof.
  intros eΓ eΔ hnames.
  destruct (translate_context_upto_names _ _ _ _ hnames eΔ) as [Γ'' [eΓ' hnames']].
  rewrite eΓ in eΓ'. now injection eΓ' as <-.
Qed.

Lemma translate_typed_conv_predicate Γ Γ' p q p' q' tel tel' ps :
  translate_context translate Γ = Some Γ' ->
  translate_predicate translate p = Some p' ->
  translate_predicate translate q = Some q' ->
  contexts tel tel' ->
  contexts (inst_case_predicate_context p) (inst_case_predicate_context p') ->
  conv_predicate (fun Γ t u T => SrcConv Γ t u T × Pc Γ t u T)
    (eq_universe Σ) Γ p q tel ps ->
  conv_predicate Conv (eq_universe Σ') Γ' p' q' tel' ps.
Proof.
  intros hΓ ep eq telescope predicate_context [hargs [hcmp [hcache [source_ret hret]]]].
  pose proof (stable_context_result _ _ _ _ predicate_context) as epredicate.
  unfold translate_predicate in ep, eq.
  destruct (translate_list translate (pparams p)) eqn:eparams,
    (translate_list translate (pindices p)) eqn:eindices,
    (translate_context translate (pcontext p)) eqn:epctx, (translate (preturn p)) eqn:epret;
    try discriminate. injection ep as <-.
  destruct (translate_list translate (pparams q)) eqn:eparams_q,
    (translate_list translate (pindices q)) eqn:eindices_q,
    (translate_context translate (pcontext q)) eqn:eqctx, (translate (preturn q)) eqn:eqret;
    try discriminate. injection eq as <-.
  unfold conv_predicate. cbn [pparams pindices puinst pcontext preturn].
  split.
  - destruct (translate_stable_conv_ctx_inst _ _ _ wfΣ spec _ _ _ _ _ _ hΓ telescope hargs)
      as [args' [other_args' [eargs [eother hargs']]]].
    rewrite (translate_list_app _ _ _ _ _ eparams eindices) in eargs.
    rewrite (translate_list_app _ _ _ _ _ eparams_q eindices_q) in eother.
    injection eargs as <-. now injection eother as <-.
  - split.
    + rewrite (compile_global_ext_constraints _ _ _ env). exact hcmp.
    + split.
      * eapply typed_compile_cache_comparison; eassumption.
      * destruct (hret _ (translate_context_app _ _ _ _ _ hΓ epredicate))
          as [ret [other_ret [sort [eret [eother [esort compared]]]]]].
        rewrite epret in eret. rewrite eqret in eother.
        injection eret as <-. injection eother as <-.
        change (Some (tSort ps) = Some sort) in esort. now injection esort as <-.
Qed.

Local Lemma typed_branch_translation_fields b b' :
  translate_branch translate b = Some b' ->
  translate_context translate b.(bcontext) = Some b'.(bcontext) ×
  translate b.(bbody) = Some b'.(bbody).
Proof.
  unfold translate_branch. destruct (translate_context translate (bcontext b)),
    (translate (bbody b)); try discriminate. intros [= <-]. now split.
Qed.

Lemma translate_typed_conv_branches Γ Γ' p p' branches other_branches branches' other_branches' types :
  translate_context translate Γ = Some Γ' ->
  translate_branches translate branches = Some branches' ->
  translate_branches translate other_branches = Some other_branches' ->
  All2 (fun br br' => contexts (inst_case_branch_context p br)
    (inst_case_branch_context p' br')) branches branches' ->
  conv_branches Pc Γ p branches other_branches types ->
  ∑ types', conv_branches Conv Γ' p' branches' other_branches' types'.
Proof.
  intros eΓ ebranches eother branch_contexts hbranches.
  unfold translate_branches in ebranches, eother.
  apply translate_list_as_All2 in ebranches, eother.
  unfold conv_branches in *.
  induction hbranches in branches', other_branches', ebranches, eother, branch_contexts |- *.
  - inversion ebranches; inversion eother; subst. exists []; constructor.
  - inversion ebranches as [|? br' ? branches_tail ebranch etail]; subst.
    inversion eother as [|? other_br' ? other_tail eother_branch eother_tail]; subst.
    inversion branch_contexts as [|? ? ? ? stable_head stable_tail]; subst.
    destruct r as [hcache hconv].
    pose proof (stable_context_result _ _ _ _ stable_head) as ectx.
    destruct (hconv _ (translate_context_app _ _ _ _ _ eΓ ectx))
      as [body' [other_body' [type' [ebody [eother_body [_ hconv']]]]]].
    destruct (typed_branch_translation_fields _ _ ebranch) as [ebctx ebbody].
    destruct (typed_branch_translation_fields _ _ eother_branch) as [eoctx eobody].
    rewrite ebbody in ebody. rewrite eobody in eother_body.
    injection ebody as <-. injection eother_body as <-.
    destruct (IHhbranches _ _ etail eother_tail stable_tail) as [types' htail].
    exists (type' :: types'). constructor; [|exact htail].
    split; [eapply typed_compile_cache_comparison; eassumption|exact hconv'].
Qed.
End TypedCaseComparisons.

Section MatchTyping.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ').
Context (wfΣ_env : @wf pc cf gc_source Σ.1)
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ')
  (declaration_subst : forall kn md, declared_minductive Σ.1 kn md ->
    @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix
      (Σ.1,ind_universes md) Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation WfPt := (fun (_ : global_env_ext) Δ => All_local_env (lift_typing1 Pt) Δ).
Local Abbreviation WfTy := (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_target Σ0)) Δ).
Context (inst_ok : compile_tFix_instance translate_tFix Σ').

Lemma translate_typed_case_side_conditions Γ Γ' (ci : case_info) p ps md md' idecl idecl' indices :
  declared_inductive Σ.1 ci md idecl ->
  case_side_conditions (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_source Σ0)) Δ)
    (@typing cf gc_source) Σ Γ ci p ps md idecl indices
      (case_predicate_context ci md idecl p) ->
  translate_context translate Γ = Some Γ' ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate idecl = Some idecl' ->
  let source_predctx := case_predicate_context ci md idecl p in
  case_side_conditions WfPt (fun _ => Pt)
    Σ Γ ci p ps md idecl indices source_predctx ->
  Pt (Γ ,,, source_predctx) p.(preturn) (tSort ps) ->
  ∑ p' indices',
    let target_predctx := case_predicate_context ci md' idecl' p' in
      (translate_predicate translate p = Some p')
    × (translate_list translate indices = Some indices')
    × (translate_context translate source_predctx = Some target_predctx)
    × Ty (Γ' ,,, target_predctx) p'.(preturn) (tSort ps)
    × case_side_conditions WfTy (@typing cf gc_target)
        Σ' Γ' ci p' ps md' idecl' indices' target_predctx.
Proof.
  intros declared source_side eΓ hm hi. cbv zeta.
  destruct source_side as [_ _ source_instance source_context _ _ _ source_args _ _ _ _].
  intros [hn hpred hu hctx heq helim hrel hargs hfin heta hindices hsort] hret.
  destruct (compile_inductive_parameters _ _ _ _ hm) as [_ [eu en]].
  destruct (compile_inductive_component _ _ _ _ hi) as [ei [_ [_ [es [ek er]]]]].
  destruct (translate_case_metadata _ _ _ _ hi) as [ename eeta].
  assert (efin : ind_finite md = ind_finite md').
  { unfold translate_mutual_inductive_body in hm.
    destruct (translate_context translate (ind_params md)),
      (translate_list (translate_one_inductive_body translate) (ind_bodies md));
      try discriminate. now injection hm as <-. }
  pose proof (translate_context_rev _ _ _
    (compile_ind_telescope _ _ inst_ok _ _ _ _ p.(puinst) hm hi)) as etel.
  assert (source_local : All_local_env (lift_typing1 Src) Γ).
  { exact (All_local_env_app_inv source_context).1. }
  assert (stable_telescope : stable_context translate_tFix Σ'
      (List.rev (ind_telescope md idecl p.(puinst)))
      (List.rev (ind_telescope md' idecl' p.(puinst)))).
  { apply stable_context_rev.
    eapply (@stable_ind_telescope pc cf gc_source positivity_stable source_correct
      translate_tFix Σ Σ' wfΣ_env (compilation_fixpoint_substitution _ _ _ spec) Γ);
      [exact source_local|exact declared|exact source_instance|].
    exact (compile_ind_telescope _ _ inst_ok _ _ _ _ p.(puinst) hm hi). }
  destruct (translate_stable_ctx_inst _ _ _ wfΣ_env spec _ _ _ _ _
    eΓ stable_telescope (ctx_inst_pair _ _ _ _ _ source_args hargs))
    as [args' [eargs targs]].
  destruct (translate_list_app_inv _ _ _ _ eargs) as [params' [indices' [-> [ep eis]]]].
  pose proof (compile_typed_ind_predicate_context translate_tFix Σ Σ' wfΣ_env
    declaration_subst ci _ _ _ _ declared hm hi) as ecan.
  pose proof (All_app (ctx_inst_arguments_are_typable Σ _ _ _ source_args)).1 as source_parameters.
  destruct (translate_context_upto_names _ _ _ _ heq ecan) as [cache' [ec hcache]].
  set (pseed := mk_predicate params' indices' p.(psort) p.(puinst) cache' p.(preturn)).
  assert (epctx : translate_context translate (case_predicate_context ci md idecl p) =
    Some (case_predicate_context ci md' idecl' pseed)).
  { apply stable_context_result.
    eapply (stable_typed_case_predicate_fields translate_tFix Σ Σ' wfΣ_env spec inst_ok
      Γ ci md md' idecl idecl' p pseed);
      try eassumption; reflexivity. }
  destruct (hret _ (translate_context_app _ _ _ _ _ eΓ epctx))
    as [ret' [T' [ereturn [et tret]]]].
  change (Some (tSort ps) = Some T') in et. injection et as <-.
  exists (mk_predicate params' indices' p.(psort) p.(puinst) cache' ret'), indices'.
  cbn [pparams pindices puinst psort preturn pcontext].
  split.
  - unfold translate_predicate. rewrite hindices. now rewrite ep, eis, ec, ereturn.
  - split; [exact eis|]. split; [exact epctx|]. split; [exact tret|].
    constructor; try assumption; try reflexivity.
    + now rewrite <- en.
    + unfold wf_predicate, wf_predicate_gen in hpred |- *.
      cbn [pparams pcontext] in *.
      destruct hpred as [hcount hnames]. split.
      * now rewrite <- (translate_list_length _ _ _ ep), <- en.
      * rewrite <- (translate_forget_types _ _ _ ec).
        unfold wf_predicate_gen in hnames. cbn in hnames |- *.
        inversion hnames; subst. constructor.
        -- cbn [idecl_binder decl_name]. now rewrite <- ename, <- er.
        -- apply (proj1 (Forall2_map_right _ decl_name _ _)).
           fold (forget_types (ind_indices idecl')).
           rewrite <- (translate_forget_types _ _ _ ei).
           now apply (proj2 (Forall2_map_right _ decl_name _ _)).
    + rewrite <- eu. eapply compile_consistent_instance; eassumption.
    + eapply translate_local_env_at; [exact hctx|].
      now apply translate_context_app.
    + now rewrite <- ek.
    + now rewrite <- efin.
    + now rewrite <- eeta.
Qed.

Local Definition case_branch_judgment
    (Wf : context -> Type) (typing_judgment : context -> term -> term -> Type)
    Γ (ci : case_info) md idecl p ps motive i cd br :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) ×
  let branch_type := case_branch_type ci md idecl p br motive i cd in
  Wf (Γ ,,, branch_type.1) ×
    (typing_judgment (Γ ,,, branch_type.1) br.(bbody) branch_type.2 ×
     typing_judgment (Γ ,,, branch_type.1) branch_type.2 (tSort ps)).

Local Lemma translate_case_branch Γ Γ' (ci : case_info) p p' ps md md' idecl idecl'
    motive motive' i cd cd' br :
  declared_constructor Σ.1 (ci.(ci_ind),i) md idecl cd ->
  All_local_env (lift_typing1 Src) Γ ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  All (fun t => ∑ T, Src Γ t T) p.(pparams) ->
  Src (Γ ,,, case_predicate_context ci md idecl p) p.(preturn) (tSort ps) ->
  motive = case_motive (case_predicate_context ci md idecl p) p ->
  motive' = case_motive (case_predicate_context ci md' idecl' p') p' ->
  translate_context translate Γ = Some Γ' ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate idecl = Some idecl' ->
  translate_constructor_body translate cd = Some cd' ->
  translate_predicate translate p = Some p' ->
  translate motive = Some motive' ->
  wf_branch cd br ->
  case_branch_judgment (WfPt Σ) Pt Γ ci md idecl p ps motive i cd br ->
  ∑ br', (translate_branch translate br = Some br') ×
    wf_branch cd' br' ×
    case_branch_judgment (WfTy Σ') Ty Γ' ci md' idecl' p' ps motive' i cd' br'.
Proof.
  intros declared source_context instance typed_params return_typed -> ->
    eΓ em ei ec ep emotive hwfb [hcache [hwf [hbody hsort]]].
  assert (ecan : translate_context translate (cstr_branch_context ci md cd) =
    Some (cstr_branch_context ci md' cd')).
  { eapply compile_typed_cstr_branch_context; eassumption. }
  destruct (translate_context_upto_names _ _ _ _ hcache ecan)
    as [cache' [ecache hcache']].
  assert (predicate_params : (translate_list translate p.(pparams) = Some p'.(pparams)) ×
    (p.(puinst) = p'.(puinst))).
  { unfold translate_predicate in ep.
    destruct (translate_list translate p.(pparams)), (translate_list translate p.(pindices)),
      (translate_context translate p.(pcontext)), (translate p.(preturn)); try discriminate.
    injection ep as <-. cbn. split; reflexivity. }
  destruct predicate_params as [eparams euniv].
  assert (ectx : translate_context translate
    (case_branch_context ci md p (forget_types br.(bcontext)) cd) =
    Some (case_branch_context ci md' p' (forget_types cache') cd')).
  { apply stable_context_result.
    eapply stable_typed_case_branch_fields; eassumption. }
  pose proof hbody as hbody_at_case_context.
  rewrite case_branch_type_fst in hbody_at_case_context.
  destruct (hbody_at_case_context _ (translate_context_app _ _ _ _ _ eΓ ectx))
    as [body' [body_type' [ebody [ebody_type tbody]]]].
  set (br' := {| bcontext := cache'; bbody := body' |}).
  assert (ebr : translate_branch translate br = Some br').
  { unfold translate_branch, br'. now rewrite ecache, ebody. }
  exists br'. split; [exact ebr|].
  split.
  - unfold wf_branch, wf_branch_gen in *.
    unfold br'. cbn [bcontext]. rewrite <- (translate_forget_types _ _ _ ecache).
    destruct (compile_constructor_fields _ _ _ _ ec) as [eargs _].
    apply (proj1 (Forall2_map_right _ decl_name _ _)).
    fold (forget_types (cstr_args cd')).
    rewrite <- (translate_forget_types _ _ _ eargs).
    now apply (proj2 (Forall2_map_right _ decl_name _ _)).
  - unfold case_branch_judgment. split; [exact hcache'|].
    destruct (compile_typed_case_branch_type translate_tFix Σ Σ' wfΣ_env spec declaration_subst inst_ok
      Γ ci md md' idecl idecl' p p' br br' ps i cd cd' source_context declared instance
      typed_params return_typed em ei ec ep ebr) as [ebr_ctx ebr_type].
    pose proof (translate_context_app _ _ _ _ _ eΓ ebr_ctx) as ebody_ctx.
    split.
    + eapply translate_local_env_at; eassumption.
    + split.
      * eapply translated_typing_at; [exact ebody_ctx|exact ebody|exact ebr_type|exact hbody].
      * eapply (translated_typing_at _ _ _ _ _ (tSort ps));
          [exact ebody_ctx|exact ebr_type|reflexivity|exact hsort].
Qed.

Local Lemma translate_case_branch_list Γ Γ' (ci : case_info) p p' ps md md' idecl idecl'
    motive motive' start constructors constructors' branches :
  Alli (fun i cd => declared_constructor Σ.1 (ci.(ci_ind),i) md idecl cd) start constructors ->
  All_local_env (lift_typing1 Src) Γ ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  All (fun t => ∑ T, Src Γ t T) p.(pparams) ->
  Src (Γ ,,, case_predicate_context ci md idecl p) p.(preturn) (tSort ps) ->
  motive = case_motive (case_predicate_context ci md idecl p) p ->
  motive' = case_motive (case_predicate_context ci md' idecl' p') p' ->
  translate_context translate Γ = Some Γ' ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate idecl = Some idecl' ->
  All2 (fun cd cd' => translate_constructor_body translate cd = Some cd') constructors constructors' ->
  translate_predicate translate p = Some p' ->
  translate motive = Some motive' ->
  Forall2 wf_branch constructors branches ->
  All2i (case_branch_judgment (WfPt Σ) Pt Γ ci md idecl p ps motive) start constructors branches ->
  ∑ branches', (translate_branches translate branches = Some branches') ×
    Forall2 wf_branch constructors' branches' ×
    All2i (case_branch_judgment (WfTy Σ') Ty Γ' ci md' idecl' p' ps motive')
      start constructors' branches'.
Proof.
  intros declared source_context instance typed_params return_typed source_motive target_motive
    eΓ em ei ectors ep emotive.
  induction ectors in start, branches, declared |- *.
  - intros _ hbranches. inversion hbranches; subst.
    exists []. repeat split; constructor.
  - intros hshape hbranches. destruct branches as [|br branches_tail]; [inversion hbranches|].
    inversion declared as [|? ? declared_head declared_tail]; subst.
    inversion hbranches; subst.
    assert (hwfb : wf_branch x br) by now inversion hshape.
    assert (hwft : Forall2 wf_branch l branches_tail) by now inversion hshape.
    assert (branch_judgment : case_branch_judgment (WfPt Σ) Pt Γ ci md idecl p ps (case_motive (case_predicate_context ci md idecl p) p) start x br)
      by now inversion hbranches.
    assert (tail_judgments : All2i (case_branch_judgment (WfPt Σ) Pt Γ ci md idecl p ps (case_motive (case_predicate_context ci md idecl p) p))
      (S start) l branches_tail) by now inversion hbranches.
    destruct (translate_case_branch Γ Γ' ci p p' ps md md' idecl idecl'
      (case_motive (case_predicate_context ci md idecl p) p)
      (case_motive (case_predicate_context ci md' idecl' p') p') start x y br
      declared_head source_context instance typed_params return_typed eq_refl eq_refl
      eΓ em ei r ep emotive hwfb branch_judgment) as [br' [ebr [hshape' hbranch']]].
    destruct (IHectors (S start) branches_tail declared_tail hwft tail_judgments)
      as [tail' [etail [hshape_tail' htail']]].
    exists (br' :: tail'). split.
    + unfold translate_branches, translate_list in *. cbn [map map_option_out].
      now rewrite ebr, etail.
    + split; constructor; assumption.
Qed.

Lemma translate_case_branch_typing Γ Γ' (ci : case_info) p p' ps md md' idecl idecl'
    motive motive' branches :
  declared_inductive Σ.1 ci md idecl ->
  All_local_env (lift_typing1 Src) Γ ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  All (fun t => ∑ T, Src Γ t T) p.(pparams) ->
  Src (Γ ,,, case_predicate_context ci md idecl p) p.(preturn) (tSort ps) ->
  motive = case_motive (case_predicate_context ci md idecl p) p ->
  motive' = case_motive (case_predicate_context ci md' idecl' p') p' ->
  translate_context translate Γ = Some Γ' ->
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate idecl = Some idecl' ->
  translate_predicate translate p = Some p' ->
  translate motive = Some motive' ->
  case_branch_typing WfPt (fun _ => Pt)
    Σ Γ ci p ps md idecl motive branches ->
  ∑ branches', (translate_branches translate branches = Some branches') ×
    case_branch_typing WfTy (@typing cf gc_target)
      Σ' Γ' ci p' ps md' idecl' motive' branches'.
Proof.
  intros declared source_context instance typed_params return_typed source_motive target_motive
    eΓ em ei ep emotive [hshape hbranches].
  assert (declared_ctors : Alli (fun i cd => declared_constructor Σ.1 (ci.(ci_ind),i) md idecl cd)
      0 idecl.(ind_ctors)).
  { apply forall_nth_error_Alli. intros index ctor selected. cbn. split; assumption. }
  destruct (compile_inductive_component _ _ _ _ ei) as [_ [ectors _]].
  apply translate_list_as_All2 in ectors.
  edestruct translate_case_branch_list as [branches' [ebranches [hshape' hbranches']]];
    try eassumption.
  exists branches'. split; [exact ebranches|]. constructor; assumption.
Qed.

Lemma translate_predicate_parameters p p' :
  translate_predicate translate p = Some p' ->
  (translate_list translate p.(pparams) = Some p'.(pparams)) × (p.(puinst) = p'.(puinst)).
Proof.
  unfold translate_predicate.
  destruct (translate_list translate (pparams p)), (translate_list translate (pindices p)),
    (translate_context translate (pcontext p)), (translate (preturn p)); try discriminate.
  intros [= <-]. split; reflexivity.
Qed.

Lemma translate_type_Case (wfΣ : @wf pc cf gc_source Σ.1) Γ (ci : case_info)
    p c branches indices ps md idecl :
  let predctx := case_predicate_context ci md idecl p in
  let motive := case_motive predctx p in
  declared_inductive Σ.1 ci md idecl ->
  Src (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  Src Γ c (tInd ci p.(puinst) (p.(pparams) ++ indices)) ->
  case_side_conditions (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_source Σ0)) Δ)
    (@typing cf gc_source) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_source Σ0)) Δ)
    (@typing cf gc_source) Σ Γ ci p ps md idecl motive branches ->
  Pt (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  Pt Γ c (tInd ci p.(puinst) (p.(pparams) ++ indices)) ->
  case_side_conditions WfPt (fun _ => Pt) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing WfPt (fun _ => Pt) Σ Γ ci p ps md idecl motive branches ->
  Pt Γ (case_type predctx p indices c) (tSort ps) ->
  Pt Γ (tCase ci p c branches) (case_type predctx p indices c).
Proof.
  cbv zeta.
  intros hd source_ret source_c source_side source_branches hret hscrutinee hside hbranches hsort Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ wfΣ env _ _ _ hd)
    as [md' [idecl' [hd' [em ei]]]].
  destruct (translate_typed_case_side_conditions Γ Γ' ci p ps md md' idecl idecl' indices
    hd source_side eΓ em ei hside hret) as [p' [indices' [ep [eindices [ectx [tret hside']]]]]].
  destruct (translate_predicate_parameters _ _ ep) as [eparams eu].
  pose proof source_side as source_side_data.
  destruct source_side_data as [_ _ source_instance source_context _ _ _ source_args _ _ _ _].
  assert (stable_predicate : stable_context translate_tFix Σ'
    (case_predicate_context ci md idecl p) (case_predicate_context ci md' idecl' p')).
  { eapply (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ_env
      (compilation_fixpoint_substitution _ _ _ spec) Γ); eassumption. }
  pose proof (compile_typed_case_motive translate_tFix Σ' Σ wfΣ_env
    (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ p p' ps
    source_ret stable_predicate ep) as emotive.
  pose proof (All_app (ctx_inst_arguments_are_typable Σ _ _ _ source_args)).1 as source_parameters.
  destruct (translate_case_branch_typing Γ Γ' ci p p' ps md md' idecl idecl' _ _ branches
    hd (All_local_env_app_inv source_context).1 source_instance source_parameters source_ret
    eq_refl eq_refl eΓ em ei ep emotive hbranches) as [branches' [ebranches hbranches']].
  destruct (hscrutinee Γ' eΓ) as [c' [T' [ec [eT tc]]]].
  cbn [translate_term] in eT.
  rewrite (translate_list_app _ _ _ _ _ eparams eindices) in eT.
  injection eT as <-. rewrite eu in tc.
  pose proof (ctx_inst_arguments_are_typable Σ _ _ _ source_args) as source_arguments.
  pose proof (All_app source_arguments).2 as source_indices.
  pose proof (compile_typed_case_type translate_tFix Σ' Σ wfΣ_env
    (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ p p' ps indices indices' c c' _
    source_ret stable_predicate source_indices source_c ep eindices ec) as ecase_type.
  exists (tCase ci p' c' branches'), (case_type (case_predicate_context ci md' idecl' p') p' indices' c').
  split.
  - cbn [translate_term]. now rewrite ep, ec, ebranches.
  - split; [exact ecase_type|].
    eapply type_Case; [exact hd'|exact tret|exact tc| | |].
    + apply (case_side_conditions_c_of (gc := gc_target)).
      destruct hside'. constructor; assumption.
    + apply (case_branch_typing_c_of (gc := gc_target)).
      destruct hbranches'. constructor; assumption.
    + eapply (translated_typing_at _ _ _ _ _ (tSort ps));
        [exact eΓ|exact ecase_type|reflexivity|exact hsort].
Qed.

Lemma translate_predicate_context_field p p' :
  translate_predicate translate p = Some p' ->
  translate_context translate p.(pcontext) = Some p'.(pcontext).
Proof.
  unfold translate_predicate.
  destruct (translate_list translate (pparams p)), (translate_list translate (pindices p)),
    (translate_context translate (pcontext p)), (translate (preturn p)); try discriminate.
  intros [= <-]. reflexivity.
Qed.

Lemma translate_branch_fields b b' :
  translate_branch translate b = Some b' ->
  (translate_context translate b.(bcontext) = Some b'.(bcontext)) ×
  (translate b.(bbody) = Some b'.(bbody)).
Proof.
  unfold translate_branch.
  destruct (translate_context translate (bcontext b)), (translate (bbody b)); try discriminate.
  intros [= <-]. split; reflexivity.
Qed.

Lemma compile_iota_red npars p p' args args' b b' :
  stable_context translate_tFix Σ' (inst_case_branch_context p b) (inst_case_branch_context p' b') ->
  stable_translation translate_tFix Σ' b.(bbody) b'.(bbody) ->
  All2 (stable_translation translate_tFix Σ') args args' ->
  translate (iota_red npars p args b) = Some (iota_red npars p' args' b').
Proof.
  intros context body args_stable. apply stable_translation_result.
  unfold iota_red, expand_lets.
  apply stable_translation_subst.
  - now apply stable_expand_lets_k.
  - apply All2_rev. now apply All2_skipn.
Qed.

Lemma compile_lift_predicate p p' s :
  translate_predicate translate p = Some p' ->
  translate_predicate translate (lift_predicate p s) = Some (lift_predicate p' s).
Proof.
  unfold translate_predicate.
  destruct (translate_list translate (pparams p)) eqn:eparams,
    (translate_list translate (pindices p)) eqn:eindices,
    (translate_context translate (pcontext p)) eqn:ectx, (translate (preturn p)) eqn:eret;
    try discriminate.
  intros [= <-]. cbn [lift_predicate pparams pindices puinst psort pcontext preturn translate_term].
  now rewrite eparams, eindices, ectx, eret.
Qed.

Local Abbreviation Cv := (@translated_conversion cf gc_target translate_tFix Σ').

Lemma translate_conv_case_up Γ (ci : case_info) p c branches s T :
  use_cumulativity = true ->
  wf_sort Σ s ->
  leq_sort (global_ext_constraints Σ) p.(psort) s ->
  Pt Γ (tCase ci (lift_predicate p s) c branches) T ->
  Pt Γ (tCase ci p c branches) T ->
  Cv Γ (tCase ci (lift_predicate p s) c branches) (tCase ci p c branches) T.
Proof.
  intros cumulative hw hl hup hcase Γ' eΓ.
  destruct (hcase _ eΓ) as [case' [T' [ecase [eT tcase]]]].
  destruct (hup _ eΓ) as [case_up' [U' [ecase_up [eU tcase_up]]]].
  cbn [translate_term] in ecase.
  destruct (translate_predicate translate p) as [p'|] eqn:ep,
    (translate c) as [c'|] eqn:ec, (translate_branches translate branches) as [branches'|] eqn:eb;
    try discriminate.
  injection ecase as <-.
  cbn [translate_term] in ecase_up.
  rewrite (compile_lift_predicate _ _ s ep), ec, eb in ecase_up.
  injection ecase_up as <-. rewrite eT in eU. injection eU as <-.
  exists (tCase ci (lift_predicate p' s) c' branches'), (tCase ci p' c' branches'), T'.
  split.
  - cbn [translate_term]. now rewrite (compile_lift_predicate _ _ s ep), ec, eb.
  - split.
    + cbn [translate_term]. now rewrite ep, ec, eb.
    + split; [exact eT|].
      eapply conv_case_up; [exact cumulative|eapply compile_wf_sort; eassumption| |exact tcase_up|exact tcase].
      assert (es : psort p = psort p').
      { unfold translate_predicate in ep.
        destruct (translate_list translate (pparams p)), (translate_list translate (pindices p)),
          (translate_context translate (pcontext p)), (translate (preturn p)); try discriminate.
        now injection ep as <-. }
      rewrite <- es, (compile_global_ext_constraints _ _ _ env). exact hl.
Qed.

Lemma translate_conv_iota_rel (wfΣ : @wf pc cf gc_source Σ.1) Γ (ci : case_info)
    md idecl cd constructor_index u args p ps branches br indices :
  let predctx := case_predicate_context ci md idecl p in
  let motive := case_motive predctx p in
  let scrutinee := tConstruct ci constructor_index u args in
  let scrutinee_type := tInd ci p.(puinst) (p.(pparams) ++ indices) in
  declared_inductive Σ.1 ci md idecl ->
  Src Γ scrutinee scrutinee_type ->
  Src (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_source Σ0)) Δ)
    (@typing cf gc_source) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_source Σ0)) Δ)
    (@typing cf gc_source) Σ Γ ci p ps md idecl motive branches ->
  cmp_universe_instance (eq_universe Σ) u p.(puinst) ->
  idecl.(ind_relevance) = Relevant ->
  Pt Γ scrutinee scrutinee_type ->
  is_relevant (fun _ => Pt) Σ Γ scrutinee_type ->
  nth_error idecl.(ind_ctors) constructor_index = Some cd ->
  ctx_inst (fun Γ t T => Src Γ t T × Pt Γ t T) Γ args (List.rev (cstr_telescope ci md cd p.(puinst))) ->
  cstr_node_type ci md cd p.(puinst) args = scrutinee_type ->
  Pt (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions WfPt (fun _ => Pt) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing WfPt (fun _ => Pt) Σ Γ ci p ps md idecl motive branches ->
  Pt Γ (case_type predctx p indices scrutinee) (tSort ps) ->
  nth_error branches constructor_index = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  Cv Γ (tCase ci p scrutinee branches)
    (iota_red ci.(ci_npar) p args br) (case_type predctx p indices scrutinee).
Proof.
  cbv zeta.
  intros hd source_scrutinee source_ret source_side source_branches hcmp hir hscrutinee [rel_sort [hrel hsr]] hcd hargs hcty
    hret hside hbranches hsort hbr hlength Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ wfΣ env _ _ _ hd)
    as [md' [idecl' [hd' [em ei]]]].
  destruct (compile_inductive_component _ _ _ _ ei) as [_ [ectors [_ [_ [_ er]]]]].
  destruct (translate_list_nth_error _ _ _ _ _ ectors hcd) as [cd' [hcd' ecd]].
  pose proof source_side as [_ _ source_instance source_predctx _ _ _ source_arguments _ _ _ _].
  pose proof source_branches as [_ source_branch_walk].
  pose proof (All2i_nth_error source_branch_walk hcd hbr) as source_branch.
  cbn [Nat.add] in source_branch.
  destruct source_branch as [source_branch_cache [source_branch_context [source_body source_branch_sort]]].
  assert (source_constructor : declared_constructor Σ.1 (ci.(ci_ind),constructor_index) md idecl cd) by (split; assumption).
  pose proof (ctx_inst_arguments_are_typable Σ Γ _ _ source_arguments) as typed_arguments.
  destruct (All_app typed_arguments) as [typed_params typed_indices].
  destruct (translate_typed_case_side_conditions Γ Γ' ci p ps md md' idecl idecl' indices
    hd source_side eΓ em ei hside hret) as [p' [indices' [ep [eindices [ectx [tret hside']]]]]].
  destruct (translate_predicate_parameters _ _ ep) as [eparams eu].
  assert (stable_predicate : stable_context translate_tFix Σ'
    (case_predicate_context ci md idecl p) (case_predicate_context ci md' idecl' p')).
  { eapply (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec) Γ); eassumption. }
  pose proof (compile_typed_case_motive translate_tFix Σ' Σ wfΣ
    (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ p p' ps
    source_ret stable_predicate ep) as emotive.
  destruct (translate_case_branch_typing Γ Γ' ci p p' ps md md' idecl idecl' _ _ branches
    hd (typing_wf_local source_scrutinee) source_instance typed_params source_ret eq_refl eq_refl
    eΓ em ei ep emotive hbranches) as [branches' [ebranches hbranches']].
  destruct (translate_list_nth_error _ _ _ _ _ ebranches hbr) as [br' [hbr' ebr]].
  pose proof (compile_cstr_telescope _ _ inst_ok ci _ _ _ _ p.(puinst) em ecd) as ectx_args.
  assert (stable_arguments_context : stable_context translate_tFix Σ'
    (List.rev (cstr_telescope ci md cd p.(puinst)))
    (List.rev (cstr_telescope ci md' cd' p.(puinst)))).
  { apply stable_context_rev. eapply (stable_cstr_telescope translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec) Γ ci constructor_index md idecl cd p.(puinst));
      [exact (typing_wf_local source_scrutinee)|exact source_constructor|exact source_instance|exact ectx_args]. }
  destruct (translate_stable_ctx_inst _ _ _ wfΣ spec _ _ _ _ _ eΓ
    stable_arguments_context hargs) as [args' [eargs targs]].
  assert (source_args : ctx_inst Src Γ args (List.rev (cstr_telescope ci md cd p.(puinst)))).
  { eapply ctx_inst_impl; [exact hargs|]. intros t T [typed _]. exact typed. }
  set (scrutinee' := tConstruct ci constructor_index u args').
  assert (escrutinee : translate (tConstruct ci constructor_index u args) = Some scrutinee').
  { cbn [translate_term]. now rewrite eargs. }
  assert (escrutinee_type : translate (tInd ci p.(puinst) (p.(pparams) ++ indices)) =
      Some (tInd ci p'.(puinst) (p'.(pparams) ++ indices'))).
  { cbn [translate_term]. rewrite <- eu.
    now rewrite (translate_list_app _ _ _ _ _ eparams eindices). }
  pose proof (compile_typed_case_type translate_tFix Σ' Σ wfΣ
    (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ p p' ps indices indices'
    (tConstruct ci constructor_index u args) scrutinee' _
    source_ret stable_predicate typed_indices source_scrutinee ep eindices escrutinee) as ecase_type.
  destruct (compile_typed_case_branch_type translate_tFix Σ Σ' wfΣ spec declaration_subst inst_ok
    Γ ci md md' idecl idecl' p p' br br' ps constructor_index cd cd'
    (typing_wf_local source_scrutinee) source_constructor source_instance typed_params source_ret
    em ei ecd ep ebr) as [ebr_ctx ebr_ty].
  assert (stable_fields : stable_context translate_tFix Σ'
    (case_branch_type ci md idecl p br (case_motive (case_predicate_context ci md idecl p) p) constructor_index cd).1
    (case_branch_type ci md' idecl' p' br' (case_motive (case_predicate_context ci md' idecl' p') p') constructor_index cd').1).
  { eapply (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec) Γ); eassumption. }
  pose proof hbranches' as [_ target_branch_walk].
  pose proof (All2i_nth_error target_branch_walk hcd' hbr') as target_branch.
  cbn [Nat.add] in target_branch. destruct target_branch as [target_branch_cache _].
  assert (stable_branch_context : stable_context translate_tFix Σ'
    (inst_case_branch_context p br) (inst_case_branch_context p' br')).
  { rewrite !case_branch_type_fst in stable_fields.
    rewrite (PCUICRenameTyp.case_branch_context_eq source_branch_cache),
      (PCUICRenameTyp.case_branch_context_eq target_branch_cache) in stable_fields.
    exact stable_fields. }
  assert (stable_body : stable_translation translate_tFix Σ' br.(bbody) br'.(bbody)).
  { eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ
      (compilation_fixpoint_substitution _ _ _ spec));
      [exact source_body|exact (translate_branch_fields _ _ ebr).2]. }
  pose proof (stable_ctx_inst_arguments translate_tFix Σ Σ' wfΣ
    (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ _ source_args eargs) as stable_args.
  exists (tCase ci p' scrutinee' branches'), (iota_red ci.(ci_npar) p' args' br'),
    (case_type (case_predicate_context ci md' idecl' p') p' indices' scrutinee').
  split.
  - cbn [translate_term]. now rewrite ep, eargs, ebranches.
  - split; [eapply compile_iota_red; eassumption|]. split; [exact ecase_type|].
    unfold scrutinee'.
    eapply conv_iota_rel;
      [exact hd'| | | | |exact hcd'| | |exact tret|exact hside'|exact hbranches'| |exact hbr'|].
    + rewrite <- eu, (compile_global_ext_constraints _ _ _ env). exact hcmp.
    + now rewrite <- er.
    + eapply translated_typing_at; [exact eΓ|exact escrutinee|exact escrutinee_type|exact hscrutinee].
    + exists rel_sort. split; [|exact hsr].
      eapply (translated_typing_at _ _ _ _ _ (tSort rel_sort));
        [exact eΓ|exact escrutinee_type|reflexivity|exact hrel].
    + now rewrite <- eu.
    + pose proof (compile_typed_cstr_node_type _ _ _ wfΣ spec inst_ok
        Γ ci constructor_index md idecl md' cd cd' p.(puinst) args args'
        (typing_wf_local source_scrutinee) source_constructor source_instance source_args em ecd eargs) as ety.
      rewrite hcty, escrutinee_type, eu in ety.
      congruence.
    + eapply (translated_typing_at _ _ _ _ _ (tSort ps));
        [exact eΓ|exact ecase_type|reflexivity|exact hsort].
    + destruct (translate_branch_fields _ _ ebr) as [ebctx _].
      rewrite <- (translate_list_length _ _ _ eargs), <- (translate_context_assumptions _ _ _ ebctx).
      exact hlength.
Qed.

Local Abbreviation Conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').

Local Lemma case_conversion_at Γ Γ' t u A t' u' A' :
  translate_context translate Γ = Some Γ' ->
  translate t = Some t' -> translate u = Some u' -> translate A = Some A' ->
  Cv Γ t u A -> Conv Γ' t' u' A'.
Proof.
  intros eΓ et eu eA ih.
  destruct (ih _ eΓ) as [v [w [V [ev [ew [eV hconv]]]]]].
  rewrite et in ev. rewrite eu in ew. rewrite eA in eV.
  injection ev as <-. injection ew as <-. now injection eV as <-.
Qed.

Local Lemma compile_eq_context_upto_names Γ Γ' Δ Δ' :
  translate_context translate Γ = Some Γ' -> translate_context translate Δ = Some Δ' ->
  eq_context_upto_names Γ Δ -> eq_context_upto_names Γ' Δ'.
Proof.
  intros eΓ eΔ hnames.
  destruct (translate_context_upto_names _ _ _ _ hnames eΔ) as [Γ'' [eΓ' hnames']].
  rewrite eΓ in eΓ'. now injection eΓ' as <-.
Qed.

Lemma translate_conv_Case (wfΣ : @wf pc cf gc_source Σ.1) Γ (ci : case_info)
    p q ps qs c d branches other_branches types indices other_indices md idecl :
  let predctx := case_predicate_context ci md idecl p in
  let motive := case_motive predctx p in
  let other_predctx := case_predicate_context ci md idecl q in
  let other_motive := case_motive other_predctx q in
  let result := case_type predctx p indices c in
  declared_inductive Σ.1 ci md idecl ->
  Src (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  Src (Γ ,,, other_predctx) q.(preturn) (tSort qs) ->
  Src Γ c (tInd ci p.(puinst) (p.(pparams) ++ indices)) ->
  case_side_conditions (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_source Σ0)) Δ)
    (@typing cf gc_source) Σ Γ ci p ps md idecl indices predctx ->
  case_side_conditions (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_source Σ0)) Δ)
    (@typing cf gc_source) Σ Γ ci q qs md idecl other_indices other_predctx ->
  eq_sort Σ ps qs ->
  Pt (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions WfPt (fun _ => Pt) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing WfPt (fun _ => Pt) Σ Γ ci p ps md idecl motive branches ->
  Pt Γ result (tSort ps) ->
  Pt (Γ ,,, other_predctx) q.(preturn) (tSort qs) ->
  case_side_conditions WfPt (fun _ => Pt) Σ Γ ci q qs md idecl other_indices other_predctx ->
  case_branch_typing WfPt (fun _ => Pt) Σ Γ ci q qs md idecl other_motive other_branches ->
  conv_predicate (fun Γ t u T => @convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T × Cv Γ t u T) (eq_universe Σ) Γ p q (List.rev (ind_telescope md idecl p.(puinst))) ps ->
  Cv Γ c d (tInd ci p.(puinst) (p.(pparams) ++ indices)) ->
  conv_branches Cv Γ p branches other_branches types ->
  Pt Γ (tCase ci q d other_branches) result ->
  Cv Γ (tCase ci p c branches) (tCase ci q d other_branches) result.
Proof.
  cbv zeta.
  intros hd source_ret source_other_ret source_c source_side source_other_side hcmp hret hside hbranches hsort hother_ret hother_side hother_branches
    hpred hscrutinee hbranch_conv hother_case Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ wfΣ env _ _ _ hd)
    as [md' [idecl' [hd' [em ei]]]].
  destruct (translate_typed_case_side_conditions Γ Γ' ci p ps md md' idecl idecl' indices
    hd source_side eΓ em ei hside hret) as [p' [indices' [ep [eindices [ectx [tret hside']]]]]].
  destruct (translate_typed_case_side_conditions Γ Γ' ci q qs md md' idecl idecl' other_indices
    hd source_other_side eΓ em ei hother_side hother_ret)
    as [q' [other_indices' [eq [eother_indices [eother_ctx [tother_ret hother_side']]]]]].
  destruct (translate_predicate_parameters _ _ ep) as [eparams eu].
  pose proof source_side as source_side_data.
  destruct source_side_data as [_ _ source_instance source_context _ _ _ source_args _ _ _ _].
  assert (stable_predicate : stable_context translate_tFix Σ'
    (case_predicate_context ci md idecl p) (case_predicate_context ci md' idecl' p')).
  { eapply (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ_env
      (compilation_fixpoint_substitution _ _ _ spec) Γ); eassumption. }
  pose proof (compile_typed_case_motive translate_tFix Σ' Σ wfΣ_env
    (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ p p' ps
    source_ret stable_predicate ep) as emotive.
  pose proof (All_app (ctx_inst_arguments_are_typable Σ _ _ _ source_args)).1 as source_parameters.
  pose proof source_other_side as source_other_side_data.
  destruct source_other_side_data as [_ _ other_source_instance other_source_context _ _ _ other_source_args _ _ _ _].
  assert (other_stable_predicate : stable_context translate_tFix Σ'
    (case_predicate_context ci md idecl q) (case_predicate_context ci md' idecl' q')).
  { eapply (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ_env
      (compilation_fixpoint_substitution _ _ _ spec) Γ); eassumption. }
  pose proof (compile_typed_case_motive translate_tFix Σ' Σ wfΣ_env
    (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ q q' qs
    source_other_ret other_stable_predicate eq) as eother_motive.
  pose proof (All_app (ctx_inst_arguments_are_typable Σ _ _ _ other_source_args)).1 as other_source_parameters.
  destruct (translate_case_branch_typing Γ Γ' ci p p' ps md md' idecl idecl' _ _ branches
    hd (All_local_env_app_inv source_context).1 source_instance source_parameters source_ret
    eq_refl eq_refl eΓ em ei ep emotive hbranches) as [branches' [ebranches hbranches']].
  destruct (translate_case_branch_typing Γ Γ' ci q q' qs md md' idecl idecl' _ _ other_branches
    hd (All_local_env_app_inv other_source_context).1 other_source_instance other_source_parameters source_other_ret
    eq_refl eq_refl eΓ em ei eq eother_motive hother_branches) as [other_branches' [eother_branches hother_branches']].
  destruct (hscrutinee Γ' eΓ) as [c' [d' [A' [ec [ed [eA tcd]]]]]].
  cbn [translate_term] in eA.
  rewrite (translate_list_app _ _ _ _ _ eparams eindices) in eA.
  injection eA as <-. rewrite eu in tcd.
  pose proof (ctx_inst_arguments_are_typable Σ _ _ _ source_args) as source_arguments.
  pose proof (All_app source_arguments).2 as source_indices.
  pose proof (compile_typed_case_type translate_tFix Σ' Σ wfΣ_env
    (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ p p' ps indices indices' c c' _
    source_ret stable_predicate source_indices source_c ep eindices ec) as eresult.

  assert (et : translate (tCase ci p c branches) = Some (tCase ci p' c' branches')).
  { cbn [translate_term]. now rewrite ep, ec, ebranches. }
  assert (eu_case : translate (tCase ci q d other_branches) = Some (tCase ci q' d' other_branches')).
  { cbn [translate_term]. now rewrite eq, ed, eother_branches. }
  pose proof (stable_instantiated_branch_caches translate_tFix Σ Σ' wfΣ_env
    spec declaration_subst inst_ok WfPt (fun _ => Pt) Γ ci md md' idecl idecl'
    p p' ps (case_motive (case_predicate_context ci md idecl p) p) branches branches'
    (All_local_env_app_inv source_context).1 hd source_instance source_parameters
    em ei ep ebranches hbranches) as stable_branch_caches.
  destruct (translate_typed_conv_branches translate_tFix Σ' Γ Γ' p p'
    branches other_branches branches' other_branches' types eΓ ebranches eother_branches
    stable_branch_caches hbranch_conv) as [types' hbranch_conv'].
  exists (tCase ci p' c' branches'), (tCase ci q' d' other_branches'),
    (case_type (case_predicate_context ci md' idecl' p') p' indices' c').
  split; [exact et|]. split; [exact eu_case|]. split; [exact eresult|].
  eapply conv_Case;
    [exact hd'| |exact tret|exact hside'|exact hbranches'| |exact tother_ret|
     exact hother_side'|exact hother_branches'| |exact tcd|exact hbranch_conv'|].
  - rewrite (compile_global_ext_constraints _ _ _ env). exact hcmp.
  - eapply (translated_typing_at _ _ _ _ _ (tSort ps));
      [exact eΓ|exact eresult|reflexivity|exact hsort].
  - assert (stable_telescope : stable_context translate_tFix Σ'
      (List.rev (ind_telescope md idecl p.(puinst)))
      (List.rev (ind_telescope md' idecl' p'.(puinst)))).
    { rewrite <- eu. apply stable_context_rev.
      eapply (@stable_ind_telescope pc cf gc_source positivity_stable source_correct
        translate_tFix Σ Σ' wfΣ_env (compilation_fixpoint_substitution _ _ _ spec) Γ);
        [exact (All_local_env_app_inv source_context).1|exact hd|exact source_instance|].
      exact (compile_ind_telescope _ _ inst_ok _ _ _ _ p.(puinst) em ei). }
    pose proof (stable_typed_inst_case_predicate_context translate_tFix Σ Σ' wfΣ_env
      spec inst_ok Γ ci md md' idecl idecl' p p' ps indices
      hd source_side em ei ep) as stable_cache.
    exact (translate_typed_conv_predicate translate_tFix Σ Σ' wfΣ_env env spec
      Γ Γ' p q p' q' _ _ ps eΓ ep eq stable_telescope stable_cache hpred).
  - eapply translated_typing_at; [exact eΓ|exact eu_case|exact eresult|exact hother_case].
Qed.
Lemma compile_constructor_fields_are_proofs cd cd' :
  translate_constructor_body translate cd = Some cd' ->
  constructor_fields_are_proofs cd = constructor_fields_are_proofs cd'.
Proof.
  intros ecd. destruct (compile_constructor_fields _ _ _ _ ecd) as [eargs _].
  unfold constructor_fields_are_proofs.
  apply translate_list_as_All2 in eargs.
  induction eargs as [|[na [body|] A ds] d' args args' edecl eargs ih];
    [reflexivity| |].
  all: unfold translate_decl, translate_optional in edecl; cbn in edecl;
    destruct (translate A); try discriminate.
  - destruct (translate body); try discriminate. injection edecl as <-. exact ih.
  - injection edecl as <-. cbn [forallb decl_body decl_name]. now rewrite ih.
Qed.
Lemma translate_conv_iota_irrel (wfΣ : @wf pc cf gc_source Σ.1) Γ (ci : case_info)
    md idecl cd indices c p ps branches br s :
  let predctx := case_predicate_context ci md idecl p in
  let motive := case_motive predctx p in
  let result := case_type predctx p indices c in
  let cbty := case_branch_type ci md idecl p br motive 0 cd in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let projections := List.rev (make_projections ci_br c p.(pparams) p.(pindices)
    p.(puinst) p.(pcontext) (cstr_branch_context ci md cd) cbty.1 cbty.1) in
  let scrutinee_type := tInd ci p.(puinst) (p.(pparams) ++ indices) in
  declared_inductive Σ.1 ci md idecl ->
  @typing cf gc_source Σ Γ c scrutinee_type ->
  @typing cf gc_source Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_source Σ0)) Δ)
    (@typing cf gc_source) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_source Σ0)) Δ)
    (@typing cf gc_source) Σ Γ ci p ps md idecl motive branches ->
  @typing cf gc_source Σ Γ result (tSort ps) ->
  idecl.(ind_relevance) = Irrelevant ->
  (forall target_sort, is_allowed_ind_elimination idecl.(ind_kelim) target_sort) ->
  constructor_fields_are_proofs cd = true ->
  Pt Γ c scrutinee_type ->
  is_irrelevant (fun _ => Pt) Σ Γ scrutinee_type ->
  Pt (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions WfPt (fun _ => Pt) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing WfPt (fun _ => Pt) Σ Γ ci p ps md idecl motive branches ->
  Pt Γ result (tSort ps) ->
  nth_error idecl.(ind_ctors) 0 = Some cd ->
  nth_error branches 0 = Some br ->
  Cv (Γ ,,, cbty.1) (lift0 #|cbty.1| result) cbty.2 (tSort s) ->
  Cv Γ (tCase ci p c branches) (iota_red 0 p projections br) result.
Proof.
  cbv zeta.
  intros hd source_c source_ret source_side source_branches source_result
    hir helim hfields hscrutinee [irrel_sort [htir hsir]]
    hret hside hbranches hsort hcd hbr hconv Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ wfΣ env _ _ _ hd)
    as [md' [idecl' [hd' [em ei]]]].
  destruct (compile_inductive_component _ _ _ _ ei) as [_ [ectors [_ [_ [ek er]]]]].
  destruct (translate_list_nth_error _ _ _ _ _ ectors hcd) as [cd' [hcd' ecd]].
  pose proof source_side as [_ _ source_instance source_predctx source_cache _ _ source_args _ _ source_indices _].
  pose proof source_branches as [_ source_branch_walk].
  pose proof (All2i_nth_error source_branch_walk hcd hbr) as source_branch.
  cbn [Nat.add] in source_branch.
  destruct source_branch as [source_branch_cache [source_branch_context [source_body source_branch_sort]]].
  assert (source_constructor : declared_constructor Σ.1 (ci.(ci_ind),0) md idecl cd) by (split; assumption).
  pose proof (ctx_inst_arguments_are_typable Σ Γ _ _ source_args) as typed_arguments.
  destruct (All_app typed_arguments) as [typed_params typed_indices].
  destruct (translate_typed_case_side_conditions Γ Γ' ci p ps md md' idecl idecl' indices
    hd source_side eΓ em ei hside hret) as [p' [indices' [ep [eindices [ectx [tret hside']]]]]].
  destruct (translate_predicate_parameters _ _ ep) as [eparams eu].
  assert (stable_predctx : stable_context translate_tFix Σ'
    (case_predicate_context ci md idecl p) (case_predicate_context ci md' idecl' p')).
  { eapply (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec) Γ); eassumption. }
  pose proof (compile_typed_case_motive translate_tFix Σ' Σ wfΣ
    (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ p p' ps source_ret stable_predctx ep) as emotive.
  destruct (translate_case_branch_typing Γ Γ' ci p p' ps md md' idecl idecl' _ _ branches
    hd (typing_wf_local source_c) source_instance typed_params source_ret eq_refl eq_refl
    eΓ em ei ep emotive hbranches) as [branches' [ebranches hbranches']].
  destruct (translate_list_nth_error _ _ _ _ _ ebranches hbr) as [br' [hbr' ebr]].
  destruct (hscrutinee Γ' eΓ) as [c' [A' [ec [eA tc]]]].
  assert (escrutinee_type : translate (tInd ci p.(puinst) (p.(pparams) ++ indices)) =
      Some (tInd ci p'.(puinst) (p'.(pparams) ++ indices'))).
  { cbn [translate_term]. rewrite <- eu.
    now rewrite (translate_list_app _ _ _ _ _ eparams eindices). }
  rewrite escrutinee_type in eA. injection eA as <-.
  pose proof (compile_typed_case_type translate_tFix Σ' Σ wfΣ
    (compilation_fixpoint_substitution _ _ _ spec) Γ _ _ p p' ps indices indices' c c' _
    source_ret stable_predctx typed_indices source_c ep eindices ec) as eresult.
  destruct (compile_typed_case_branch_type translate_tFix Σ Σ' wfΣ spec declaration_subst inst_ok
    Γ ci md md' idecl idecl' p p' br br' ps 0 cd cd'
    (typing_wf_local source_c) source_constructor source_instance typed_params source_ret
    em ei ecd ep ebr) as [ebr_ctx ebr_ty].
  assert (ecstr_ctx : translate_context translate (cstr_branch_context ci md cd) =
    Some (cstr_branch_context ci md' cd')).
  { eapply compile_typed_cstr_branch_context; eassumption. }
  assert (epindices : translate_list translate p.(pindices) = Some p'.(pindices)).
  { unfold translate_predicate in ep.
    destruct (translate_list translate (pparams p)), (translate_list translate (pindices p)),
      (translate_context translate (pcontext p)), (translate (preturn p)); try discriminate.
    now injection ep as <-. }
  pose proof (translate_predicate_context_field _ _ ep) as epctx.
  set (cbty' := case_branch_type ci md' idecl' p' br'
    (case_motive (case_predicate_context ci md' idecl' p') p') 0 cd').
  set (projs' := List.rev (make_projections
    (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
    c' p'.(pparams) p'.(pindices) p'.(puinst) p'.(pcontext)
    (cstr_branch_context ci md' cd') cbty'.1 cbty'.1)).
  assert (stable_c : stable_translation translate_tFix Σ' c c').
  { eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ
      (compilation_fixpoint_substitution _ _ _ spec)); eassumption. }
  assert (stable_params : All2 (stable_translation translate_tFix Σ') p.(pparams) p'.(pparams)).
  { eapply (@stable_typed_arguments pc cf gc_source
      translate_tFix Σ Σ' wfΣ (compilation_fixpoint_substitution _ _ _ spec)); eassumption. }
  assert (stable_indices : All2 (stable_translation translate_tFix Σ') p.(pindices) p'.(pindices)).
  { rewrite source_indices. rewrite source_indices in epindices.
    eapply (@stable_typed_arguments pc cf gc_source
      translate_tFix Σ Σ' wfΣ (compilation_fixpoint_substitution _ _ _ spec)); eassumption. }
  assert (stable_fields : stable_context translate_tFix Σ'
    (case_branch_type ci md idecl p br (case_motive (case_predicate_context ci md idecl p) p) 0 cd).1
    (case_branch_type ci md' idecl' p' br' (case_motive (case_predicate_context ci md' idecl' p') p') 0 cd').1).
  { eapply (@stable_context_intro_under pc cf gc_source translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec) Γ); eassumption. }
  pose proof hbranches' as [_ target_branch_walk].
  pose proof (All2i_nth_error target_branch_walk hcd' hbr') as target_branch.
  cbn [Nat.add] in target_branch.
  destruct target_branch as [target_branch_cache _].
  assert (stable_branch_context : stable_context translate_tFix Σ'
    (inst_case_branch_context p br) (inst_case_branch_context p' br')).
  { rewrite !case_branch_type_fst in stable_fields.
    rewrite (PCUICRenameTyp.case_branch_context_eq source_branch_cache),
      (PCUICRenameTyp.case_branch_context_eq target_branch_cache) in stable_fields.
    exact stable_fields. }
  assert (stable_body : stable_translation translate_tFix Σ' br.(bbody) br'.(bbody)).
  { eapply (@stable_translation_intro _ _ pc cf gc_source Σ wfΣ
      (compilation_fixpoint_substitution _ _ _ spec));
      [exact source_body|exact (translate_branch_fields _ _ ebr).2]. }
  assert (stable_projection_args : All2 (stable_translation translate_tFix Σ')
    (List.rev (make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
      c p.(pparams) p.(pindices) p.(puinst) p.(pcontext) (cstr_branch_context ci md cd)
      (case_branch_type ci md idecl p br (case_motive (case_predicate_context ci md idecl p) p) 0 cd).1
      (case_branch_type ci md idecl p br (case_motive (case_predicate_context ci md idecl p) p) 0 cd).1)) projs').
  { unfold projs', cbty'. rewrite <- eu. apply All2_rev.
    apply stable_make_projections.
    - exact stable_c.
    - exact stable_params.
    - exact stable_indices.
    - exact epctx.
    - exact ecstr_ctx.
    - exact (translate_list_length _ _ _ ebr_ctx).
    - exact stable_fields. }
  exists (tCase ci p' c' branches'), (iota_red 0 p' projs' br'),
    (case_type (case_predicate_context ci md' idecl' p') p' indices' c').
  split.
  - cbn [translate_term]. now rewrite ep, ec, ebranches.
  - split.
    + apply compile_iota_red; [exact stable_branch_context|exact stable_body|exact stable_projection_args].
    + split; [exact eresult|].
      unfold projs', cbty'.
      eapply conv_iota_irrel;
        [exact hd'| | | |exact tc| |exact tret|exact hside'|exact hbranches'| |
         exact hcd'|exact hbr'|].
      * now rewrite <- er.
      * now rewrite <- ek.
      * now rewrite <- (compile_constructor_fields_are_proofs _ _ ecd).
      * exists irrel_sort. split; [|exact hsir].
        eapply (translated_typing_at _ _ _ _ _ (tSort irrel_sort));
          [exact eΓ|exact escrutinee_type|reflexivity|exact htir].
      * eapply (translated_typing_at _ _ _ _ _ (tSort ps));
          [exact eΓ|exact eresult|reflexivity|exact hsort].
      * eapply (case_conversion_at _ _ _ _ (tSort s));
          [now apply translate_context_app| |exact ebr_ty|reflexivity|exact hconv].
        rewrite <- (translate_list_length _ _ _ ebr_ctx).
        exact (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ Γ _ _ wfΣ
          (compilation_fixpoint_lift _ _ _ spec) source_result _ _ _ eresult).
Qed.
End MatchTyping.

(** * Projections and record η *)

Section Projections.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ')
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').
Context {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation SrcConv := (@convSpec0 cf gc_source (@typing cf gc_source) Σ).
Local Abbreviation inst_ok := (compilation_fixpoint_instance _ _ _ spec).
Local Abbreviation subst_ok := (compilation_fixpoint_substitution _ _ _ spec).

Local Lemma projection_source_arguments Γ args args' Δ :
  conv_ctx_inst (fun Γ t u T => SrcConv Γ t u T × Pc Γ t u T) Γ args args' Δ ->
  ctx_inst Src Γ args Δ.
Proof.
  intros source. induction source as [|na sd T a a' args args' Δ [typed ih] more rest|na sd b T args args' Δ more rest].
  - constructor.
  - constructor; [exact (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ typed).1|exact rest].
  - constructor. exact rest.
Qed.

Lemma translate_conv_Proj Γ p c c' u u' md id cd pd args args' s s' :
  declared_projection Σ.1 p md id cd pd ->
  eq_sort Σ s s' -> wf_sort Σ s' ->
  cmp_universe_instance (eq_universe Σ) u u' ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  #|args| = md.(ind_npars) ->
  Src Γ c (tInd p.(proj_ind) u args) ->
  Pt Γ (subst0 (c :: List.rev args) (subst_instance_constr u pd.(proj_type))) (tSort s) ->
  conv_ctx_inst (fun Γ t u T => SrcConv Γ t u T × Pc Γ t u T) Γ args args' (List.rev (subst_instance u md.(ind_params))) ->
  Pc Γ c c' (tInd p.(proj_ind) u args) ->
  eq_sort Σ (subst_instance_sort u pd.(proj_sort)) s ->
  Pc Γ (tProj p u args s c) (tProj p u' args' s' c')
    (subst0 (c :: List.rev args) (subst_instance_constr u pd.(proj_type))).
Proof.
  intros hd hsort hwf hcmp hu hu' hn source_c ihT hargs ihc he Γ' eΓ.
  destruct (compile_declared_projection _ _ _ wfΣ env _ _ _ _ _ hd)
    as [md' [id' [cd' [pd' [hd' [hm [hp hs]]]]]]].
  destruct (compile_inductive_parameters _ _ _ _ hm) as [epars [eu en]].
  pose proof (translate_context_rev _ _ _
    (translate_subst_instance_context _ _ u _ _ inst_ok epars)) as et.
  pose proof (projection_source_arguments _ _ _ _ hargs) as source_args.
  assert (parameters : stable_context translate_tFix Σ'
    (List.rev (subst_instance u md.(ind_params))) (List.rev (subst_instance u md'.(ind_params)))).
  { apply stable_context_rev.
    eapply (@stable_context_intro_under pc cf gc_source
      translate_tFix Σ Σ' wfΣ subst_ok Γ); [|exact (translate_subst_instance_context _ _ u _ _ inst_ok epars)].
    pose proof (conv_boundary_cstr_telescope (wfΣ := wfΣ) (typing_wf_local source_c) (proj1 hd) hu) as fields.
    unfold cstr_telescope in fields. rewrite app_context_assoc in fields.
    exact (All_local_env_app_inv fields).1. }
  destruct (translate_stable_conv_ctx_inst _ _ _ wfΣ spec _ _ _ _ _ _ eΓ parameters hargs)
    as [target_args [target_args' [eargs [eargs' targs]]]].
  destruct (ihc _ eΓ) as [target_c [target_c' [T' [ec [ec' [eT tc]]]]]].
  cbn [translate_term] in eT. rewrite eargs in eT. injection eT as <-.
  pose proof (compile_projection_type _ _ _ wfΣ env spec Γ p md id cd pd pd' u _ _ _ _
    hd hu source_c source_args hp ec eargs) as eout.
  exists (tProj p u target_args s target_c), (tProj p u' target_args' s' target_c'),
    (subst0 (target_c :: List.rev target_args) (subst_instance_constr u pd'.(proj_type))).
  split; [cbn [translate_term]; now rewrite eargs, ec|].
  split; [cbn [translate_term]; now rewrite eargs', ec'|]. split; [exact eout|].
  eapply conv_Proj; [exact hd'| | | | | | | |exact targs|exact tc|].
  - rewrite (compile_global_ext_constraints _ _ _ env). exact hsort.
  - unfold wf_sort, wf_universe in *. rewrite (compile_global_ext_levels _ _ _ env). exact hwf.
  - rewrite (compile_global_ext_constraints _ _ _ env). exact hcmp.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - now rewrite <- en, <- (translate_list_length _ _ _ eargs).
  - exact (translated_typing_at _ _ _ _ _ (tSort s) _ _ eΓ eout eq_refl ihT).
  - rewrite <- hs, (compile_global_ext_constraints _ _ _ env). exact he.
Qed.

Lemma translate_conv_proj Γ p u pars s md id cd pd args u' arg T :
  Src Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  Pt Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  Pt Γ arg T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  declared_projection Σ.1 p md id cd pd ->
  ctx_inst (fun Γ t T => Src Γ t T × Pt Γ t T) Γ args
    (List.rev (cstr_telescope p.(proj_ind) md cd u)) ->
  cstr_node_type p.(proj_ind) md cd u args = tInd p.(proj_ind) u pars ->
  Pc Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg T.
Proof.
  intros source_proj ihp iha harg hd hargs htype Γ' eΓ.
  destruct (PCUICAnnotatedProjection.annotated_projection_inversion source_proj)
    as [md0 [id0 [cd0 [pd0 [declared0 [hu rest]]]]]].
  destruct (PCUICAnnotatedProjection.annotated_projection_unique hd declared0) as [-> [-> [-> ->]]].
  assert (source_args : ctx_inst Src Γ args (List.rev (cstr_telescope p.(proj_ind) md0 cd0 u))).
  { eapply ctx_inst_impl; [exact hargs|]. intros t A [typed _]. exact typed. }
  destruct (compile_declared_constructor _ _ _ wfΣ env _ _ _ _ _ (proj1 hd))
    as [md' [id' [cd' [hc' [hm [hi ec]]]]]].
  destruct (compile_inductive_parameters _ _ _ _ hm) as [_ [_ em]].
  destruct (compile_inductive_component _ _ _ _ hi) as [_ [_ [hps _]]].
  destruct (translate_list_nth_error _ _ _ _ _ hps (proj1 (proj2 hd))) as [pd' [hp' _]].
  assert (hd' : declared_projection Σ'.1 p md' id' cd' pd').
  { split; [exact hc'|split; [exact hp'|now rewrite <- em; apply (proj2 (proj2 hd))]]. }
  pose proof (translate_context_rev _ _ _
    (compile_cstr_telescope _ _ inst_ok p.(proj_ind) _ _ _ _ u hm ec)) as et.
  assert (telescope : stable_context translate_tFix Σ'
    (List.rev (cstr_telescope p.(proj_ind) md0 cd0 u))
    (List.rev (cstr_telescope p.(proj_ind) md' cd' u))).
  { apply stable_context_rev.
    eapply (@stable_cstr_telescope pc cf gc_source positivity_stable source_correct
      translate_tFix Σ Σ' wfΣ subst_ok Γ);
      [exact (typing_wf_local source_proj)|exact (proj1 hd)|exact hu|].
    exact (compile_cstr_telescope _ _ inst_ok p.(proj_ind) _ _ _ _ u hm ec). }
  destruct (translate_stable_ctx_inst _ _ _ wfΣ spec _ _ _ _ _ eΓ telescope hargs)
    as [args' [eargs targs]].
  destruct (translate_list_nth_error _ _ _ _ _ eargs harg) as [arg' [ha' ea]].
  destruct (ihp _ eΓ) as [p' [T' [ep [eT tp]]]].
  cbn [translate_term] in ep. rewrite eargs in ep.
  destruct (translate_list translate pars) as [pars'|] eqn:epars; try discriminate.
  injection ep as <-.
  exists (tProj p u pars' s (tConstruct p.(proj_ind) 0 u' args')), arg', T'.
  split; [cbn [translate_term]; now rewrite epars, eargs|]. split; [exact ea|].
  split; [exact eT|].
  eapply conv_proj; [exact tp| |exact ha'|exact hd'|exact targs|].
  - exact (translated_typing_at _ _ _ _ _ _ _ _ eΓ ea eT iha).
  - assert (eout : translate (cstr_node_type p.(proj_ind) md0 cd0 u args) =
      Some (cstr_node_type p.(proj_ind) md' cd' u args')).
    { exact (compile_typed_cstr_node_type translate_tFix Σ Σ' wfΣ spec inst_ok Γ
        p.(proj_ind) 0 md0 id0 md' cd0 cd' u args args'
        (typing_wf_local source_proj) (proj1 hd) hu source_args hm ec eargs). }
    rewrite htype in eout. cbn [translate_term] in eout.
    rewrite epars in eout. injection eout as eout. now unfold cstr_node_type; rewrite eout.
Qed.

Local Lemma translate_record_projections ind npars u args args' t t' projs projs' :
  translate_list translate args = Some args' ->
  translate t = Some t' ->
  translate_list (translate_projection_body translate) projs = Some projs' ->
  forall index,
    translate_list translate
      (mapi_rec (fun i pd => tProj (mkProjection ind npars i) u args
        (subst_instance u pd.(proj_sort)) t) projs index) =
    Some (mapi_rec (fun i pd => tProj (mkProjection ind npars i) u args'
        (subst_instance u pd.(proj_sort)) t') projs' index).
Proof.
  intros ea et ep. apply translate_list_as_All2 in ep.
  induction ep as [|pd pd' projs projs' ep eprojs ih]; intros index.
  - reflexivity.
  - assert (es : pd.(proj_sort) = pd'.(proj_sort)).
    { unfold translate_projection_body in ep.
      destruct (translate pd.(proj_type)); try discriminate. now injection ep as <-. }
    specialize (ih (S index)).
    apply translate_list_as_All2 in ih. apply translate_list_as_All2.
    constructor; [|exact ih]. cbn [translate_term]. now rewrite ea, et, es.
Qed.

Local Lemma translate_record_eta ind md md' id id' cd cd' u args args' t t' :
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate id = Some id' ->
  translate_list translate args = Some args' ->
  translate t = Some t' ->
  translate (record_eta ind md id cd u args t) = Some (record_eta ind md' id' cd' u args' t').
Proof.
  intros hm hi ea et.
  destruct (compile_inductive_parameters _ _ _ _ hm) as [_ [_ en]].
  destruct (compile_inductive_component _ _ _ _ hi) as [_ [_ [ep _]]].
  unfold record_eta, record_projections, mapi. cbn [translate_term].
  rewrite <- en. erewrite translate_list_app; [reflexivity|exact ea|].
  eapply translate_record_projections; eassumption.
Qed.

Lemma translate_conv_η_record Γ t u ind md id cd univ args :
  declared_constructor Σ.1 (ind, 0) md id cd ->
  eta_record id = true ->
  Pt Γ t (tInd ind univ args) ->
  Pt Γ u (tInd ind univ args) ->
  Pc Γ (record_eta ind md id cd univ args t) (record_eta ind md id cd univ args u)
    (tInd ind univ args) ->
  Pc Γ t u (tInd ind univ args).
Proof.
  intros hd heta ht hu ih Γ' eΓ.
  destruct (compile_declared_constructor _ _ _ wfΣ env _ _ _ _ _ hd)
    as [md' [id' [cd' [hd' [hm [hi ec]]]]]].
  destruct (translate_case_metadata _ _ _ _ hi) as [_ eeta].
  destruct (ht _ eΓ) as [t' [T' [et [eT tt]]]].
  destruct (hu _ eΓ) as [u' [U' [eu [eU tu]]]].
  rewrite eT in eU. injection eU as <-.
  assert (eargs : ∑ args', translate_list translate args = Some args').
  { cbn [translate_term] in eT.
    destruct (translate_list translate args); [now eexists|discriminate]. }
  destruct eargs as [args' eargs].
  cbn [translate_term] in eT. rewrite eargs in eT. injection eT as <-.
  assert (eT : translate (tInd ind univ args) = Some (tInd ind univ args')).
  { cbn [translate_term]. now rewrite eargs. }
  destruct (ih _ eΓ) as [et' [eu' [T' [eet [eeu [eT' tconv]]]]]].
  rewrite eT in eT'. injection eT' as <-.
  rewrite (translate_record_eta ind _ _ _ _ cd cd' univ _ _ _ _ hm hi eargs et) in eet.
  rewrite (translate_record_eta ind _ _ _ _ cd cd' univ _ _ _ _ hm hi eargs eu) in eeu.
  injection eet as <-. injection eeu as <-.
  exists t', u', (tInd ind univ args'). repeat split; try assumption.
  eapply conv_η_record; [exact hd'|now rewrite <- eeta|exact tt|exact tu|exact tconv].
Qed.
End Projections.

(** * Quotient computation *)

Section Quotients.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').

Local Lemma compile_quotient_constant kn decl tag :
  declared_constant Σ.1 kn decl ->
  decl.(cst_quot) = Some tag ->
  ∑ decl', (declared_constant Σ'.1 kn decl') × (decl'.(cst_quot) = Some tag).
Proof.
  intros hdecl htag.
  pose proof (@declared_constant_to_gen _ _ _ _ _ wfΣ hdecl) as hlookup.
  destruct (compilation_lookup _ _ _ env _ _ hlookup) as [translated [hdecl' htrans]].
  cbn [translate_global_decl] in htrans.
  destruct (translate_constant_body translate decl) as [decl'|] eqn:etrans; cbn in htrans; try discriminate.
  injection htrans as <-.
  exists decl'. split; [now apply declared_constant_from_gen|].
  unfold translate_constant_body in etrans.
  destruct (translate (cst_type decl)), (translate_optional translate (cst_body decl));
    try discriminate. now injection etrans as <-.
Qed.

Local Lemma compile_quotient_annot a a' :
  translate_annot translate a = Some a' ->
  (translate a.(aa_arg) = Some a'.(aa_arg)) × (a.(aa_scod) = a'.(aa_scod)).
Proof.
  unfold translate_annot.
  destruct (translate (aa_dom a)), (translate (aa_cod a)), (translate (aa_arg a)); try discriminate.
  intros [= <-]. split; reflexivity.
Qed.

Local Lemma compile_quotient_spine_cons a args compiled_args :
  translate_spine translate (a :: args) = Some compiled_args ->
  ∑ a' args', (compiled_args = a' :: args') ×
    (translate_annot translate a = Some a') × (translate_spine translate args = Some args').
Proof.
  unfold translate_spine, translate_list. cbn.
  destruct (translate_annot translate a) as [a'|]; try discriminate.
  destruct (map_option_out (map (translate_annot translate) args)) as [args'|]; try discriminate.
  intros [= <-]. exists a', args'. repeat split.
Qed.

(** Extract the translated arguments of the quotient constructor from the
    translated scrutinee, whose head is the same named constant. *)
Local Lemma compile_quotient_mk mk u m1 m2 m3 constructor' :
  translate (mkApps (tConst mk u) [m1; m2; m3]) = Some constructor' ->
  ∑ m1' m2' m3',
    (constructor' = mkApps (tConst mk u) [m1'; m2'; m3']) ×
    (translate m3.(aa_arg) = Some m3'.(aa_arg)) × (m3.(aa_scod) = m3'.(aa_scod)).
Proof.
  intros h.
  destruct (translate_term_mkApps_inv _ _ _ _ _ h)
    as [head' [args' [ehead [eargs ->]]]].
  change (Some (tConst mk u) = Some head') in ehead. injection ehead as <-.
  destruct (compile_quotient_spine_cons _ _ _ eargs) as [m1' [args1 [-> [_ eargs1]]]].
  destruct (compile_quotient_spine_cons _ _ _ eargs1) as [m2' [args2 [-> [_ eargs2]]]].
  destruct (compile_quotient_spine_cons _ _ _ eargs2) as [m3' [args3 [-> [em3 eargs3]]]].
  change (Some [] = Some args3) in eargs3. injection eargs3 as <-.
  exists m1', m2', m3'. split; [reflexivity|now apply compile_quotient_annot].
Qed.

Local Lemma compile_quotient_relevance Γ Γ' T T' :
  translate_context translate Γ = Some Γ' ->
  translate T = Some T' ->
  is_relevant (fun _ => Pt) Σ Γ T ->
  is_relevant (@typing cf gc_target) Σ' Γ' T'.
Proof.
  intros hΓ hT [s [ht hs]].
  exists s. split; [|exact hs].
  exact (translated_typing_at _ _ _ _ T (tSort s) _ _ hΓ hT eq_refl ht).
Qed.

Lemma translate_conv_quot_lift Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T :
  declared_constant Σ.1 lift decl ->
  decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ.1 mk decl' ->
  decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
  fa.(aa_arg) = m3.(aa_arg) ->
  Sort.is_propositional m3.(aa_scod) = false ->
  Pt Γ n6.(aa_arg) Tq ->
  is_relevant (fun _ => Pt) Σ Γ Tq ->
  Pt Γ (mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) T ->
  Pt Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
  Pc Γ (mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args))
    (mkApps n4.(aa_arg) (fa :: args)) T.
Proof.
  intros hdecl htag hdecl' htag' hmk hfa hsort hq hrelevant hredex hreduct Γ' hΓ.
  destruct (compile_quotient_constant _ _ _ hdecl htag) as [lift_decl [hlift hlift_tag]].
  destruct (compile_quotient_constant _ _ _ hdecl' htag') as [mk_decl [hmk_decl hmk_tag]].
  destruct (hq _ hΓ) as [constructor' [Tq' [etranslated_constructor [eTq hq']]]].
  pose proof (compile_quotient_relevance _ _ _ _ hΓ eTq hrelevant) as hrel'.
  pose proof etranslated_constructor as emk. rewrite hmk in emk.
  destruct (compile_quotient_mk _ _ _ _ _ _ emk)
    as [m1' [m2' [m3' [econstructor [em3 esort]]]]].
  destruct (hredex _ hΓ) as [redex' [T' [eredex [eT hredex']]]].
  destruct (hreduct _ hΓ) as [reduct' [T'' [ereduct [eT' hreduct']]]].
  rewrite eT in eT'. injection eT' as <-.
  destruct (translate_term_mkApps_inv _ _ _ _ _ eredex)
    as [lift' [spine' [elift [espine ->]]]].
  change (Some (tConst lift u) = Some lift') in elift. injection elift as <-.
  destruct (compile_quotient_spine_cons _ _ _ espine) as [n1' [spine1 [-> [_ e1]]]].
  destruct (compile_quotient_spine_cons _ _ _ e1) as [n2' [spine2 [-> [_ e2]]]].
  destruct (compile_quotient_spine_cons _ _ _ e2) as [n3' [spine3 [-> [_ e3]]]].
  destruct (compile_quotient_spine_cons _ _ _ e3) as [n4' [spine4 [-> [en4 e4]]]].
  destruct (compile_quotient_spine_cons _ _ _ e4) as [n5' [spine5 [-> [_ e5]]]].
  destruct (compile_quotient_spine_cons _ _ _ e5) as [n6' [args' [-> [en6 eargs]]]].
  destruct (compile_quotient_annot _ _ en4) as [en4arg _].
  destruct (compile_quotient_annot _ _ en6) as [en6arg _].
  rewrite etranslated_constructor in en6arg. injection en6arg as earg.
  destruct (translate_term_mkApps_inv _ _ _ _ _ ereduct)
    as [method' [reduct_args' [emethod [ereduct_args ->]]]].
  rewrite en4arg in emethod. injection emethod as <-.
  destruct (compile_quotient_spine_cons _ _ _ ereduct_args) as [fa' [args'' [-> [efa eargs']]]].
  rewrite eargs in eargs'. injection eargs' as <-.
  destruct (compile_quotient_annot _ _ efa) as [efaarg _].
  rewrite hfa, em3 in efaarg. injection efaarg as efaarg.
  eexists _, _, T'. repeat split; try eassumption.
  eapply conv_quot_lift with (decl := lift_decl) (decl' := mk_decl)
    (mk := mk) (u' := u') (m1 := m1') (m2 := m2') (m3 := m3') (Tq := Tq'); try eassumption.
  - now rewrite <- earg, econstructor.
  - symmetry. exact efaarg.
  - now rewrite <- esort.
  - now rewrite <- earg.
Qed.

Lemma translate_conv_quot_ind Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T :
  declared_constant Σ.1 ind decl ->
  decl.(cst_quot) = Some QuotInd ->
  declared_constant Σ.1 mk decl' ->
  decl'.(cst_quot) = Some QuotMk ->
  n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
  fa.(aa_arg) = m3.(aa_arg) ->
  Pt Γ n5.(aa_arg) Tq ->
  is_relevant (fun _ => Pt) Σ Γ Tq ->
  Pt Γ (mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args)) T ->
  Pt Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
  Pc Γ (mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args))
    (mkApps n4.(aa_arg) (fa :: args)) T.
Proof.
  intros hdecl htag hdecl' htag' hmk hfa hq hrelevant hredex hreduct Γ' hΓ.
  destruct (compile_quotient_constant _ _ _ hdecl htag) as [ind_decl [hind hind_tag]].
  destruct (compile_quotient_constant _ _ _ hdecl' htag') as [mk_decl [hmk_decl hmk_tag]].
  destruct (hq _ hΓ) as [constructor' [Tq' [etranslated_constructor [eTq hq']]]].
  pose proof (compile_quotient_relevance _ _ _ _ hΓ eTq hrelevant) as hrel'.
  pose proof etranslated_constructor as emk. rewrite hmk in emk.
  destruct (compile_quotient_mk _ _ _ _ _ _ emk)
    as [m1' [m2' [m3' [econstructor [em3 _]]]]].
  destruct (hredex _ hΓ) as [redex' [T' [eredex [eT hredex']]]].
  destruct (hreduct _ hΓ) as [reduct' [T'' [ereduct [eT' hreduct']]]].
  rewrite eT in eT'. injection eT' as <-.
  destruct (translate_term_mkApps_inv _ _ _ _ _ eredex)
    as [ind' [spine' [eind [espine ->]]]].
  change (Some (tConst ind u) = Some ind') in eind. injection eind as <-.
  destruct (compile_quotient_spine_cons _ _ _ espine) as [n1' [spine1 [-> [_ e1]]]].
  destruct (compile_quotient_spine_cons _ _ _ e1) as [n2' [spine2 [-> [_ e2]]]].
  destruct (compile_quotient_spine_cons _ _ _ e2) as [n3' [spine3 [-> [_ e3]]]].
  destruct (compile_quotient_spine_cons _ _ _ e3) as [n4' [spine4 [-> [en4 e4]]]].
  destruct (compile_quotient_spine_cons _ _ _ e4) as [n5' [args' [-> [en5 eargs]]]].
  destruct (compile_quotient_annot _ _ en4) as [en4arg _].
  destruct (compile_quotient_annot _ _ en5) as [en5arg _].
  rewrite etranslated_constructor in en5arg. injection en5arg as earg.
  destruct (translate_term_mkApps_inv _ _ _ _ _ ereduct)
    as [method' [reduct_args' [emethod [ereduct_args ->]]]].
  rewrite en4arg in emethod. injection emethod as <-.
  destruct (compile_quotient_spine_cons _ _ _ ereduct_args) as [fa' [args'' [-> [efa eargs']]]].
  rewrite eargs in eargs'. injection eargs' as <-.
  destruct (compile_quotient_annot _ _ efa) as [efaarg _].
  rewrite hfa, em3 in efaarg. injection efaarg as efaarg.
  eexists _, _, T'. repeat split; try eassumption.
  eapply conv_quot_ind with (decl := ind_decl) (decl' := mk_decl)
    (mk := mk) (u' := u') (m1 := m1') (m2 := m2') (m3 := m3') (Tq := Tq'); try eassumption.
  - now rewrite <- earg, econstructor.
  - symmetry. exact efaarg.
  - now rewrite <- earg.
Qed.
End Quotients.

(** * Constructor irrelevance *)

Section ConstructorIrrelevance.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation SrcConv := (@convSpec0 cf gc_source (@typing cf gc_source) Σ).
Context (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ')
  (inst_ok : compile_tFix_instance translate_tFix Σ').

Local Lemma compile_inductive_variance md md' :
  translate_mutual_inductive_body translate md = Some md' ->
  md.(ind_variance) = md'.(ind_variance).
Proof.
  unfold translate_mutual_inductive_body.
  destruct (translate_context translate md.(ind_params)),
    (translate_list (translate_one_inductive_body translate) md.(ind_bodies)); try discriminate.
  now intros [= <-].
Qed.

Lemma translate_conv_Construct_irr Γ ind k u u' pars pars' fields fields' md id cd v T :
  All_local_env (lift_typing1 Src) Γ ->
  All_local_env (lift_typing1 Pt) Γ ->
  declared_constructor Σ.1 (ind, k) md id cd ->
  md.(ind_variance) = Some v ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  #|pars| = md.(ind_npars) -> #|pars'| = md.(ind_npars) ->
  Pt Γ (tConstruct ind k u (pars ++ fields)) T ->
  Pt Γ (tConstruct ind k u' (pars' ++ fields')) T ->
  conv_ctx_inst (fun Γ t u T => SrcConv Γ t u T × Pc Γ t u T) Γ (pars ++ fields) (pars ++ fields')
    (List.rev (cstr_telescope ind md cd u)) ->
  Pc Γ (tConstruct ind k u (pars ++ fields)) (tConstruct ind k u' (pars' ++ fields')) T.
Proof.
  intros source_context hΓ hd hv hu hu' hcmp hn hn' ih_first ih_second hwalk Γ' eΓ.
  destruct (compile_declared_constructor _ _ _ wfΣ env _ _ _ _ _ hd)
    as [md' [id' [cd' [hd' [hm [hi hc]]]]]].
  destruct (compile_inductive_parameters _ _ _ _ hm) as [_ [eu en]].
  pose proof (translate_context_rev _ _ _
    (compile_cstr_telescope _ _ inst_ok ind _ _ _ _ u hm hc)) as et.
  assert (stable_telescope : stable_context translate_tFix Σ'
      (List.rev (cstr_telescope ind md cd u)) (List.rev (cstr_telescope ind md' cd' u))).
  { apply stable_context_rev. eapply (stable_cstr_telescope translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec) Γ ind k md id cd u _ source_context hd hu).
    now apply compile_cstr_telescope. }
  destruct (translate_stable_conv_ctx_inst translate_tFix Σ Σ' wfΣ spec _ _ _ _ _ _ eΓ stable_telescope hwalk)
    as [first_args [compared_args [e_first_args [e_compared_args target_walk]]]].
  destruct (translate_list_app_inv _ _ _ _ e_first_args)
    as [first_pars [first_fields [-> [e_first_pars e_first_fields]]]].
  destruct (translate_list_app_inv _ _ _ _ e_compared_args)
    as [compared_pars [second_fields [-> [e_compared_pars e_second_fields]]]].
  rewrite e_first_pars in e_compared_pars. injection e_compared_pars as <-.
  destruct (ih_first _ eΓ) as [first_constructor [target_type [e_first [eT t_first]]]].
  cbn [translate_term] in e_first. rewrite e_first_args in e_first. injection e_first as <-.
  destruct (ih_second _ eΓ) as [second_constructor [target_type' [e_second [eT' t_second]]]].
  rewrite eT in eT'. injection eT' as <-.
  cbn [translate_term] in e_second.
  destruct (translate_list translate (pars' ++ fields')) as [second_args|] eqn:e_second_args; try discriminate.
  injection e_second as <-.
  destruct (translate_list_app_inv _ _ _ _ e_second_args)
    as [second_pars [translated_fields [-> [e_second_pars e_translated_fields]]]].
  rewrite e_second_fields in e_translated_fields. injection e_translated_fields as <-.
  exists (tConstruct ind k u (first_pars ++ first_fields)),
    (tConstruct ind k u' (second_pars ++ second_fields)), target_type.
  split; [cbn [translate_term]; now rewrite e_first_args|].
  split; [cbn [translate_term]; now rewrite e_second_args|]. split; [exact eT|].
  eapply conv_Construct_irr; [|exact hd'| | | | | | |exact t_first|exact t_second|exact target_walk].
  - exact (translate_local_env_at _ _ _ _ hΓ eΓ).
  - rewrite <- (compile_inductive_variance _ _ hm). exact hv.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite (compile_global_ext_constraints _ _ _ env). exact hcmp.
  - now rewrite <- en, <- (translate_list_length _ _ _ e_first_pars).
  - now rewrite <- en, <- (translate_list_length _ _ _ e_second_pars).
Qed.
End ConstructorIrrelevance.

(** * Rejection of source cofixpoints *)

Section CofixRejection.
Context {cf : checker_flags} {gc_source : GuardChecker} {Σ : global_env_ext}.
Context (reject_cofix : forall Γ defs, @cofix_guard gc_source Σ Γ defs -> False).
Local Abbreviation Src := (@typing cf gc_source Σ).

Lemma reject_typed_cofix Γ defs idx T : Src Γ (tCoFix defs idx) T -> False.
Proof.
  intro ht. depind ht; eauto.
Qed.

Local Lemma typing_app_head Γ na dom_sort cod_sort dom cod head arg T :
  Src Γ (tApp na dom_sort cod_sort dom cod head arg) T ->
  ∑ A, Src Γ head A.
Proof.
  intro ht. depind ht; eauto.
Qed.

Local Lemma reject_typed_cofix_spine Γ defs idx args T :
  Src Γ (mkApps (tCoFix defs idx) args) T -> False.
Proof.
  revert T. induction args as [|arg args ih] using rev_ind; intros T ht.
  - exact (reject_typed_cofix _ _ _ _ ht).
  - rewrite mkApps_app in ht. cbn in ht.
    destruct (typing_app_head _ _ _ _ _ _ _ _ _ ht) as [A hA].
    exact (ih _ hA).
Qed.

Lemma reject_typed_cofix_projection Γ p u pars s defs idx args T :
  Src Γ (tProj p u pars s (mkApps (tCoFix defs idx) args)) T -> False.
Proof.
  intro ht. pose proof reject_typed_cofix_spine as reject_spine.
  depind ht; eauto.
Qed.

Lemma reject_typed_cofix_case Γ ci predicate defs idx args branches T :
  Src Γ (tCase ci predicate (mkApps (tCoFix defs idx) args) branches) T -> False.
Proof.
  intro ht. pose proof reject_typed_cofix_spine as reject_spine.
  depind ht; eauto.
Qed.
End CofixRejection.

(** * Arity raising *)

Section ArityConversion.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').

Lemma translate_conv_UpA Γ T U s t g h sU :
  use_cumulativity = true ->
  @typing cf gc_source Σ Γ (tUpA T s g) (arity_up T s) ->
  Pt Γ (tUpA T s g) (arity_up T s) ->
  Pt Γ (tUpA U t h) (arity_up T s) ->
  Pc Γ T U (tSort sU) ->
  eq_sort Σ' s t ->
  Pc Γ g h T ->
  Pc Γ (tUpA T s g) (tUpA U t h) (arity_up T s).
Proof.
  intros cumulative hsource ihg ihh ihTU hsort ihgh Γ' eΓ.
  destruct (typing_tUpA_arity hsource) as [sT hconcl].
  destruct (ihTU _ eΓ) as [T' [U' [S' [eT [eU [eS hTU]]]]]].
  change (Some (tSort sU) = Some S') in eS. injection eS as <-.
  destruct (ihgh _ eΓ) as [g' [h' [V' [eg [eh [eV hgh]]]]]].
  rewrite eT in eV. injection eV as <-.
  pose proof (translate_arity_up _ _ _ _ _ s hconcl eT) as earity.
  assert (eUpg : translate (tUpA T s g) = Some (tUpA T' s g')).
  { cbn [translate_term]. now rewrite eT, eg. }
  assert (eUph : translate (tUpA U t h) = Some (tUpA U' t h')).
  { cbn [translate_term]. now rewrite eU, eh. }
  exists (tUpA T' s g'), (tUpA U' t h'), (arity_up T' s).
  split; [exact eUpg|]. split; [exact eUph|]. split; [exact earity|].
  eapply conv_UpA; [exact cumulative| | |exact hTU|exact hsort|exact hgh].
  - eapply translated_typing_at; eassumption.
  - eapply translated_typing_at; eassumption.
Qed.

Context {pc : PositivityCriterion} (wfΣ : @wf pc cf gc_source Σ.1)
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).

Local Lemma translate_up_at T T' s s' g g' :
  arity_concl T = Some s ->
  translate T = Some T' ->
  translate g = Some g' ->
  translate (up_at T s' g) = Some (up_at T' s' g').
Proof.
  destruct T; cbn [arity_concl]; try discriminate.
  - intros _ eT eg. injection eT as <-. cbn [up_at translate_term]. now rewrite eg.
  - intros _ eT eg.
    cbn [translate_term] in eT.
    destruct (translate T1) eqn:eA, (translate T2) eqn:eB; try discriminate.
    injection eT as <-. cbn [up_at translate_term]. now rewrite eA, eB, eg.
Qed.

Lemma translate_conv_upA_beta Γ na sA sB A B na_arity sA_arity sB_arity A_arity B_arity s s' g a :
  use_cumulativity = true ->
  let arity := tProd na_arity sA_arity sB_arity A_arity B_arity in
  let head := tUpA arity s' g in
  let redex := tApp na sA sB A B head a in
  let reduct := up_at (B_arity {0 := a}) s' (tApp na_arity sA_arity sB_arity A_arity B_arity g a) in
  Src (Γ ,, vass na sA A) B (tSort sB) ->
  Src Γ a A ->
  Src Γ head (tProd na sA sB A B) ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt Γ a A ->
  arity_concl B_arity = Some s ->
  Pt Γ head (tProd na sA sB A B) ->
  Pt Γ reduct (B {0 := a}) ->
  Pc Γ redex reduct (B {0 := a}).
Proof.
  cbv zeta.
  intros cumulative source_B source_a source_head ihA ihB iha hconcl ihhead ihreduct Γ' eΓ.
  destruct (PCUICAlphaAdmissible.inversion_tUpA source_head)
    as (na0 & sa0 & sb0 & A0 & B0 & s0 & sT & sU & arity_eq & source_g & source_arity & rest).
  injection arity_eq as <- <- <- <- <-.
  destruct (PCUICAlphaAdmissible.inversion_tProd source_arity) as [_ source_B_arity].
  destruct (translate_assumption _ _ _ _ _ _ _ eΓ ihA) as [A' [eA hA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' eΓ eA) as eΓA.
  destruct (ihB _ eΓA) as [B' [S' [eB [eS hB]]]].
  change (Some (tSort sB) = Some S') in eS. injection eS as <-.
  destruct (iha _ eΓ) as [a' [T' [ea [eT ha]]]].
  rewrite eA in eT. injection eT as <-.
  destruct (ihhead _ eΓ) as [head' [U' [ehead [eU hhead]]]].
  cbn [translate_term] in eU. rewrite eA, eB in eU. injection eU as <-.
  cbn [translate_term] in ehead.
  destruct (translate A_arity) as [A_arity'|] eqn:eA_arity,
    (translate B_arity) as [B_arity'|] eqn:eB_arity,
    (translate g) as [g'|] eqn:eg; try discriminate.
  injection ehead as <-.
  assert (ea_list : translate_list translate [a] = Some [a']).
  { unfold translate_list. cbn [map map_option_out]. now rewrite ea. }
  assert (lift_a : All (fun t => forall n k t', translate t = Some t' ->
    translate (lift n k t) = Some (lift n k t')) [a]).
  { constructor; [|constructor].
    exact (@translate_typed_term_lift pc cf gc_source translate_tFix Σ' Σ Γ a A wfΣ
      (compilation_fixpoint_lift _ _ _ spec) source_a). }
  pose proof (@translate_typed_substitution pc cf gc_source translate_tFix Σ' [a] [a'] ea_list lift_a
    Σ wfΣ _ _ _ source_B (compilation_fixpoint_substitution _ _ _ spec) 0 _ eB) as eresult.
  pose proof (@translate_typed_substitution pc cf gc_source translate_tFix Σ' [a] [a'] ea_list lift_a
    Σ wfΣ _ _ _ source_B_arity (compilation_fixpoint_substitution _ _ _ spec) 0 _ eB_arity) as esub.
  pose proof (translate_arity_concl _ _ _ _ _ hconcl eB_arity) as hconcl'.
  assert (ereduct : translate (up_at (B_arity {0 := a}) s'
      (tApp na_arity sA_arity sB_arity A_arity B_arity g a)) =
    Some (up_at (B_arity' {0 := a'}) s'
      (tApp na_arity sA_arity sB_arity A_arity' B_arity' g' a'))).
  { eapply translate_up_at; [now apply subst_arity_concl|exact esub|].
    cbn [translate_term]. now rewrite eA_arity, eB_arity, eg, ea. }
  exists (tApp na sA sB A' B' (tUpA (tProd na_arity sA_arity sB_arity A_arity' B_arity') s' g') a'),
    (up_at (B_arity' {0 := a'}) s' (tApp na_arity sA_arity sB_arity A_arity' B_arity' g' a')),
    (B' {0 := a'}).
  split.
  - cbn [translate_term]. now rewrite eA, eB, eA_arity, eB_arity, eg, ea.
  - split; [exact ereduct|]. split; [exact eresult|].
    eapply conv_upA_beta; [exact cumulative|exact hA|exact hB|exact ha|exact hconcl'|exact hhead|].
    eapply translated_typing_at; [exact eΓ|exact ereduct|exact eresult|exact ihreduct].
Qed.
End ArityConversion.

(** * Congruence of compiled fixpoints *)

Section FixpointCongruenceRule.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ')
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ').
Context {pc : PositivityCriterion} (wfΣ : @wf pc cf gc_source Σ.1).
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Head := (@compiled_fixpoint_head cf gc_source gc_target translate_tFix Σ Σ').
Local Abbreviation TPack := (fun Γ t T =>
  (Src Γ t T × @typing_compilation_motive cf gc_source gc_target translate_tFix Σ Σ' Γ t T)%type).
Local Abbreviation CPack := (fun Γ t u T =>
  (@convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T × Pc Γ t u T)%type).
Local Lemma compile_fixpoint_head_from_pack Γ defs i d :
  nth_error defs i = Some d ->
  All_local_env (lift_typing1 TPack) Γ ->
  @fix_guard gc_source Σ Γ defs ->
  All (on_def_type (lift_typing1 TPack) Γ) defs ->
  All (on_def_body (lift_typing1 TPack) (fix_context defs) Γ) defs ->
  All_local_env (lift_typing1 TPack) (Γ ,,, fix_context defs) ->
  wf_fixpoint Σ defs ->
  (@typed_fixpoint_block cf gc_source Σ Γ defs × Head Γ (tFix defs i)).
Proof.
  intros hindex hΓ hguard htypes hbodies hfixctx hshape.
  assert (hsrc : @typed_fixpoint_block cf gc_source Σ Γ defs).
  { constructor; try assumption.
    - exact (wfl_conj_fst hΓ).
    - apply All_def_type_c_of. eapply All_impl; [exact htypes|].
      intros def. apply lt_conj_fst.
    - apply All_def_body_c_of. eapply All_impl; [exact hbodies|].
      intros def. apply lt_conj_fst. }
  assert (target_binder : forall Δ j, lift_typing1 TPack Δ j -> lift_typing1 Pt Δ j).
  { intros Δ j h. eapply lift_typing_impl; [exact h|].
    intros term ty [_ ih]. exact ih.1. }
  split; [exact hsrc|].
  enough (@typing_compilation_motive cf gc_source gc_target translate_tFix Σ Σ' Γ (tFix defs i) d.(dtype))
    as compiled by exact compiled.2.
  eapply (compile_type_Fix _ _ _ spec wfΣ); try eassumption.
  - eapply All_local_env_impl; [exact hΓ|exact target_binder].
  - eapply All_local_env_impl; [exact hfixctx|exact target_binder].
  - eapply All_impl; [exact htypes|]. intros def. apply target_binder.
  - eapply All_impl; [exact hbodies|]. intros def. apply target_binder.
Qed.

Context {stable : @PositivityStable pc}
  {gcc_target : @GuardCheckerCorrect cf gc_target}
  (wfΣ' : @wf pc cf gc_target Σ'.1).
Lemma compile_conv_Fix_rule Γ defs other_defs i d :
  nth_error defs i = Some d ->
  All_local_env (lift_typing1 TPack) Γ ->
  @fix_guard gc_source Σ Γ defs ->
  @fix_guard gc_source Σ Γ other_defs ->
  All (on_def_type (lift_typing1 TPack) Γ) defs ->
  All (on_def_body (lift_typing1 TPack) (fix_context defs) Γ) defs ->
  All (on_def_type (lift_typing1 TPack) Γ) other_defs ->
  All (on_def_body (lift_typing1 TPack) (fix_context other_defs) Γ) other_defs ->
  All_local_env (lift_typing1 TPack) (Γ ,,, fix_context defs) ->
  All_local_env (lift_typing1 TPack) (Γ ,,, fix_context other_defs) ->
  wf_fixpoint Σ defs ->
  wf_fixpoint Σ other_defs ->
  conv_mfixpoint CPack (eq_sort Σ) Γ defs other_defs ->
  Pc Γ (tFix defs i) (tFix other_defs i) d.(dtype).
Proof.
  intros hindex hΓ hguard other_guard htypes hbodies other_types other_bodies
    hfixctx other_fixctx hshape other_shape hconv.
  destruct (All2_nth_error_Some _ _ hconv hindex) as [other_def [other_index _]].
  destruct (compile_fixpoint_head_from_pack _ _ _ _ hindex hΓ hguard htypes hbodies
    hfixctx hshape) as [hsrc hhead].
  destruct (compile_fixpoint_head_from_pack _ _ _ _ other_index hΓ other_guard
    other_types other_bodies other_fixctx other_shape)
    as [other_src other_head].
  eapply (translate_conv_Fix _ _ _ env spec wfΣ' wfΣ); try eassumption.
  eapply conv_mfixpoint_impl; [exact hconv|]. intros Δ t u T [_ ih]. exact ih.
Qed.
End FixpointCongruenceRule.

(** * Inductive universe lifting *)

(** The syntactic fragment read by the movability tests, after erasing
    annotations. In particular a fixpoint can occur in an ignored
    annotation but cannot contribute to one of these shapes. *)
Inductive movable_erasure : term -> Prop :=
| movable_rel n : movable_erasure (tRel n)
| movable_sort s : movable_erasure (tSort s)
| movable_const c u : movable_erasure (tConst c u)
| movable_prod na sA sB A B :
    movable_erasure A -> movable_erasure B -> movable_erasure (tProd na sA sB A B)
| movable_app na sA sB A B h a :
    movable_erasure h -> movable_erasure a -> movable_erasure (tApp na sA sB A B h a)
| movable_ind i u args :
    Forall movable_erasure args -> movable_erasure (tInd i u args)
| movable_construct i k u :
    movable_erasure (tConstruct i k u []).

#[local] Hint Constructors movable_erasure Forall : core.

Section Erasure.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').

Local Lemma compile_movable_erasure_list xs ys :
  All (fun t => forall t', translate t = Some t' -> movable_erasure (ea t) -> ea t = ea t') xs ->
  translate_list translate xs = Some ys ->
  Forall movable_erasure (map ea xs) ->
  map ea xs = map ea ys.
Proof.
  intros hall ht. apply translate_list_as_All2 in ht.
  induction ht; [reflexivity|]. cbn in *.
  inversion hall as [|? ? hhead htail]; subst.
  intros hx. inversion hx as [|? ? hx' hxs']; subst.
  f_equal; [exact (hhead _ r hx')|now apply IHht].
Qed.

Local Ltac decompose_translation :=
  repeat match goal with
  | [ h : (let* x := ?a in _) = Some _ |- _ ] =>
    let e := fresh "e" in destruct a eqn:e; cbv beta iota in h; try discriminate h
  | [ h : option_map _ ?a = Some _ |- _ ] =>
    let e := fresh "e" in destruct a eqn:e; cbn [option_map] in h; try discriminate h
  end;
  match goal with h : Some _ = Some _ |- _ => injection h as <- end.

Local Lemma compile_movable_erasure t t' :
  translate t = Some t' -> movable_erasure (ea t) -> ea t = ea t'.
Proof.
  revert t'.
  apply (term_forall_list_ind
    (fun t => forall t', translate t = Some t' -> movable_erasure (ea t) -> ea t = ea t')).
  all: intros; cbn [erase_annotations] in *; cbn [translate_term] in *.
  all: try solve [match goal with h : movable_erasure _ |- _ => inversion h end].
  all: try solve [decompose_translation; reflexivity].
  all: try solve [decompose_translation; cbn [erase_annotations];
      match goal with h : movable_erasure _ |- _ => inversion h; subst end;
      f_equal; eauto using compile_movable_erasure_list].
  all: try solve [decompose_translation; cbn [erase_annotations]; eauto].
  match goal with h : movable_erasure _ |- _ => inversion h end.
  destruct args; [|discriminate].
  decompose_translation.
  match goal with h : translate_list _ [] = Some _ |- _ => inversion h end.
  reflexivity.
Qed.

Local Lemma first_order_erasure k t :
  first_order k t = true -> movable_erasure t.
Proof.
  destruct t; cbn [first_order]; try discriminate; auto.
  all: match goal with |- _ -> movable_erasure (tInd _ _ ?args) => destruct args; auto; discriminate
    | |- _ -> movable_erasure (tConstruct _ _ _ ?args) => destruct args; auto; discriminate end.
Qed.

Local Lemma entry_movable_erasure pre t :
  entry_movable pre t = true -> movable_erasure (ea t).
Proof.
  intros h. apply entry_movable_inv in h as [[[ [s ->] | [j [s [-> _]]]]
    | [na [sa [sb [j [s [s' [-> _]]]]]]]] | h]; auto.
  destruct h as [[h _]]. exact (first_order_erasure _ _ h).
Qed.

Local Lemma is_rels_erasure k n args :
  is_rels k n args = true -> Forall movable_erasure args.
Proof.
  revert n. induction args as [|a args ih]; [destruct n; cbn; auto|].
  intros [|n]; cbn; [destruct a; discriminate|].
  destruct a; try discriminate. intros h.
  apply andb_true_iff in h as [_ h]. constructor; [constructor|exact (ih n h)].
Qed.

Local Lemma field_ok_erasure own i md k ty :
  field_ok own i md k ty = true -> movable_erasure (ea ty).
Proof.
  unfold field_ok, field_atom, arity_field_ok, own_occurrence.
  intros h. apply orb_true_iff in h as [h|h].
  - apply orb_true_iff in h as [h|h].
    + apply orb_true_iff in h as [h|h].
      * exact (first_order_erasure _ _ h).
      * destruct (ea ty); try discriminate; auto.
    + destruct (ea ty); cbn in h; try discriminate.
      destruct t3; try discriminate.
      apply andb_true_iff in h as [h _].
      apply andb_true_iff in h as [h _].
      constructor; [constructor|exact (first_order_erasure _ _ h)].
  - destruct (ea ty); try solve [auto]; cbn in h; try discriminate.
    all: destruct own; cbn in h; try discriminate.
    repeat apply andb_true_iff in h as [_ h].
    constructor. exact (is_rels_erasure _ _ _ h).
Qed.

Local Lemma index_ok_erasure md k t :
  index_ok md k t = true -> movable_erasure (ea t).
Proof.
  unfold index_ok. intros h. apply orb_true_iff in h as [h|h].
  - exact (first_order_erasure _ _ h).
  - destruct (ea t); try discriminate; auto.
Qed.

Local Definition has_body (d : context_decl) := match d.(decl_body) with Some _ => true | None => false end.

Local Lemma translate_decl_shape d d' :
  translate_decl translate d = Some d' ->
  (translate d.(decl_type) = Some d'.(decl_type)) ×
  (has_body d = has_body d').
Proof.
  destruct d as [na [body|] ty sort]; unfold translate_decl;
    cbn [translate_optional decl_type decl_body decl_name].
  - destruct (translate ty) eqn:hty, (translate body); try discriminate.
    intros h. injection h as <-. now split.
  - destruct (translate ty) eqn:hty; try discriminate.
    intros h. injection h as <-. now split.
Qed.

Local Definition decl_shape d := (has_body d, ea d.(decl_type)).

Local Lemma compile_movable_tel pre Γ Γ' :
  translate_context translate Γ = Some Γ' ->
  movable_tel pre Γ = true ->
  map decl_shape Γ = map decl_shape Γ' /\ movable_tel pre Γ' = true.
Proof.
  unfold translate_context. intros ht. apply translate_list_as_All2 in ht.
  revert pre. induction ht as [|d d' Γ Γ' hd hΓ ih]; intros pre h; cbn in *; auto.
  apply andb_true_iff in h as [hhead htail].
  destruct (translate_decl_shape _ _ hd) as [hty hbody].
  pose proof hbody as hbody_eq. unfold has_body in hbody_eq.
  destruct (decl_body d), (decl_body d'); try discriminate.
  pose proof (compile_movable_erasure _ _ hty (entry_movable_erasure _ _ hhead)) as he.
  specialize (ih _ htail) as [htel hm].
  unfold decl_shape in *. cbn [map]. rewrite hbody, he, htel.
  split; [reflexivity|]. apply andb_true_iff; split.
  - rewrite <- (entry_movable_ea _ _ _ he). exact hhead.
  - now rewrite <- he.
Qed.
Local Lemma field_ok_ea own i md md' k ty ty' :
  #|md.(ind_params)| = #|md'.(ind_params)| ->
  map (fun d => ea d.(decl_type)) md.(ind_params) =
    map (fun d => ea d.(decl_type)) md'.(ind_params) ->
  md.(ind_universes) = md'.(ind_universes) ->
  ea ty = ea ty' ->
  field_ok own i md k ty = field_ok own i md' k ty'.
Proof.
  intros hlen hparams hu he.
  unfold field_ok, arity_field_ok, own_occurrence.
  rewrite !he. destruct (ea ty'); try reflexivity.
  all: try (destruct t3; try reflexivity).
  all: rewrite ?hu, ?hlen, <- ?nth_error_map, ?hparams; reflexivity.
Qed.

Local Lemma index_ok_ea md md' k ty ty' :
  map (fun d => ea d.(decl_type)) md.(ind_params) =
    map (fun d => ea d.(decl_type)) md'.(ind_params) ->
  ea ty = ea ty' ->
  index_ok md k ty = index_ok md' k ty'.
Proof.
  intros hparams he. unfold index_ok, other_entry; rewrite he.
  destruct (ea ty'); try reflexivity.
  pose proof (f_equal (fun xs => nth_error xs (n-k)) hparams) as h.
  cbn beta in h. rewrite !nth_error_map in h.
  destruct (nth_error (ind_params md) (n-k)), (nth_error (ind_params md') (n-k));
    cbn in h |- *; try discriminate; auto.
  now injection h as ->.
Qed.

Local Lemma compile_fields_ok own i md md' k Γ Γ' :
  #|md.(ind_params)| = #|md'.(ind_params)| ->
  map (fun d => ea d.(decl_type)) md.(ind_params) =
    map (fun d => ea d.(decl_type)) md'.(ind_params) ->
  md.(ind_universes) = md'.(ind_universes) ->
  translate_context translate Γ = Some Γ' ->
  fields_ok own i md k Γ = true ->
  fields_ok own i md' k Γ' = true.
Proof.
  intros hlen hparams hu hΓ. unfold translate_context in hΓ.
  apply translate_list_as_All2 in hΓ.
  revert k. induction hΓ as [|d d' Γ Γ' hd hΓ ih]; intros k h; [reflexivity|].
  cbn in h |- *. apply andb_true_iff in h as [hhead htail].
  destruct (translate_decl_shape _ _ hd) as [hty hbody].
  unfold has_body in hbody.
  destruct (decl_body d), (decl_body d'); try discriminate.
  pose proof (compile_movable_erasure _ _ hty (field_ok_erasure _ _ _ _ _ hhead)) as he.
  rewrite <- (field_ok_ea _ _ _ _ _ _ _ hlen hparams hu he), hhead.
  apply ih; exact htail.
Qed.

Local Lemma compile_ctor_movable own i md md' cd cd' :
  #|md.(ind_params)| = #|md'.(ind_params)| ->
  map (fun d => ea d.(decl_type)) md.(ind_params) =
    map (fun d => ea d.(decl_type)) md'.(ind_params) ->
  md.(ind_universes) = md'.(ind_universes) ->
  translate_constructor_body translate cd = Some cd' ->
  ctor_movable own i md cd = true ->
  ctor_movable own i md' cd' = true.
Proof.
  intros hlen hparams hu hc hm.
  destruct (compile_constructor_fields _ _ _ _ hc) as [hargs [hidx _]].
  unfold ctor_movable in *. apply andb_true_iff in hm as [hfields hindices].
  apply andb_true_iff; split.
  - eapply compile_fields_ok; eauto using translate_context_rev.
  - pose proof (translate_list_length _ _ _ hargs) as hl.
    rewrite <- hl.
    set (k := #|cstr_args cd|) in *.
    apply translate_list_as_All2 in hidx.
    induction hidx as [|t t' xs xs' ht hxs ih]; cbn in *; auto.
    apply andb_true_iff in hindices as [hhead htail].
    pose proof (compile_movable_erasure _ _ ht (index_ok_erasure _ _ _ hhead)) as he.
    rewrite <- (index_ok_ea _ _ _ _ _ hparams he), hhead. now apply ih.
Qed.

Local Lemma map_decl_shape_split Γ Δ Γ' Δ' :
  #|Γ| = #|Γ'| ->
  map decl_shape (Γ ++ Δ) = map decl_shape (Γ' ++ Δ') ->
  map decl_shape Γ = map decl_shape Γ' /\ map decl_shape Δ = map decl_shape Δ'.
Proof.
  revert Γ'. induction Γ as [|d Γ ih]; intros [|d' Γ'] hlen h; try discriminate.
  - split; auto.
  - injection h as hb hty ht.
    destruct (ih _ (Nat.succ_inj _ _ hlen) ht) as [hΓ hΔ].
    split; [cbn [map]; f_equal; [unfold decl_shape; now rewrite hb, hty|exact hΓ]|exact hΔ].
Qed.

Local Lemma translate_ind_movable_flags md md' id id' :
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate id = Some id' ->
  md.(ind_finite) = md'.(ind_finite) /\ eta_record id = eta_record id'.
Proof.
  intros hm hi. split.
  - unfold translate_mutual_inductive_body in hm. decompose_translation; reflexivity.
  - destruct (translate_case_metadata _ _ _ _ hi) as [_ h]. exact h.
Qed.
Local Definition own_shape (shape : bool * term) : bool :=
  if fst shape then false else
  match snd shape with
  | tSort _ => true
  | tInd _ uj [] => closedu_instance 0 uj
  | _ => false
  end.

Local Definition other_shape (shape : bool * term) : bool :=
  match snd shape with
  | tSort _ => false
  | tProd _ _ _ (tRel _) (tSort _) => false
  | _ => true
  end.

Local Lemma own_shape_params Γ :
  forallb own_shape (map decl_shape Γ) =
  forallb (fun d => match d.(decl_body) with
                    | Some _ => false | None => own_entry d.(decl_type) end) Γ.
Proof.
  rewrite forallb_map. apply forallb_ext. intros d.
  unfold own_shape, decl_shape, has_body, own_entry. cbn.
  now destruct (decl_body d).
Qed.

Lemma translate_ind_movable i md md' id id' :
  translate_mutual_inductive_body translate md = Some md' ->
  translate_one_inductive_body translate id = Some id' ->
  ind_movable i md id = true ->
  ind_movable i md' id' = true.
Proof.
  intros hmd hid hm.
  destruct (compile_inductive_parameters _ _ _ _ hmd) as [hp [hu hnpars]].
  destruct (compile_inductive_component _ _ _ _ hid) as [hi [hc [hprojs _]]].
  destruct (translate_ind_movable_flags _ _ _ _ hmd hid) as [hf he].
  unfold ind_movable in *.
  rewrite <- hf, <- he.
  destruct (eta_record id), (isCoFinite (ind_finite md)), (ind_projs id);
    try discriminate.
  apply translate_list_as_All2 in hprojs. inversion hprojs; subst.
  repeat rewrite andb_true_iff in hm |- *.
  destruct hm as [[htel hother] hctors].
  pose proof (translate_context_app _ _ _ _ _ hp hi) as hpi.
  pose proof (translate_context_rev _ _ _ hpi) as hr.
  destruct (compile_movable_tel _ _ _ hr htel) as [hshape htelt].
  pose proof (translate_list_length _ _ _ hp) as hplen.
  pose proof (translate_list_length _ _ _ hi) as hilen.
  unfold app_context in hshape.
  rewrite !map_rev in hshape. apply (f_equal (@List.rev _)) in hshape.
  rewrite !List.rev_involutive in hshape.
  destruct (map_decl_shape_split _ _ _ _ hilen hshape) as [hishape hpshape].
  pose proof (f_equal (map (@snd bool term)) hpshape) as hparams.
  rewrite !map_map in hparams.
  change (map (fun d => ea d.(decl_type)) (ind_params md) =
          map (fun d => ea d.(decl_type)) (ind_params md')) in hparams.
  split.
  - split; [exact htelt|].
    change (forallb (fun d => other_shape (decl_shape d)) (ind_indices id')).
    rewrite <- forallb_map, <- hishape, forallb_map. exact hother.
  - assert (hown : own_params md id = own_params md' id').
    { unfold own_params.
      destruct (ind_indices id), (ind_indices id'); try discriminate; auto.
      rewrite <- !own_shape_params.
      now rewrite hpshape. }
    rewrite <- hown.
    apply translate_list_as_All2 in hc.
    induction hc as [|cd cd' xs xs' ht hxs ih]; cbn in *; auto.
    apply andb_true_iff in hctors as [hhead htail].
    rewrite (compile_ctor_movable _ _ _ _ _ _ hplen hparams hu ht hhead).
    now apply ih.
Qed.
End Erasure.

Section InductiveConversion.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ').
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation SrcConv := (@convSpec0 cf gc_source (@typing cf gc_source) Σ).
Context (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ')
  (inst_ok : compile_tFix_instance translate_tFix Σ').

Local Lemma translate_up_shape t u t' u' :
  translate t = Some t' -> translate u = Some u' -> up_shape t u -> up_shape t' u'.
Proof.
  intros ht hu h. destruct h; cbn [translate_term] in hu.
  - rewrite ht in hu. injection hu as <-. constructor.
  - rewrite ht in hu. injection hu as <-. constructor.
  - rewrite ht in hu.
    match type of hu with context [translate ?T] => destruct (translate T) end; try discriminate.
    injection hu as <-. constructor.
Qed.

Local Lemma translate_up_shapes ts us ts' us' :
  translate_list translate ts = Some ts' ->
  translate_list translate us = Some us' ->
  All2 up_shape ts us -> All2 up_shape ts' us'.
Proof.
  intros ht hu h. apply translate_list_as_All2 in ht, hu.
  revert ts' us' ht hu.
  induction h; intros ts' us' ht hu; inversion ht; inversion hu; subst; constructor.
  - eapply translate_up_shape; eassumption.
  - eapply IHh; eassumption.
Qed.

Lemma translate_conv_up_Ind Γ i u u' args args' md id v s' :
  use_cumulativity = true ->
  All_local_env (lift_typing1 Src) Γ ->
  All_local_env (lift_typing1 Pt) Γ ->
  declared_inductive Σ.1 i md id ->
  md.(ind_variance) = Some v ->
  ind_movable i md id = true ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  ctx_inst (fun Γ t T => Src Γ t T × Pt Γ t T) Γ args (List.rev (ind_telescope md id u)) ->
  ctx_inst (fun Γ t T => Src Γ t T × Pt Γ t T) Γ args' (List.rev (ind_telescope md id u')) ->
  All2 up_shape args args' ->
  wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) (id.(ind_sort)@[u]) s' ->
  eq_sort Σ (id.(ind_sort)@[u']) s' ->
  Pc Γ (tUp (id.(ind_sort)@[u]) s' (tInd i u args)) (tInd i u' args') (tSort s').
Proof.
  intros cumulative source_context hΓ hd hv hm hu hu' hcmp hargs hargs' hshape hw hs hs' Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ wfΣ env _ _ _ hd)
    as [md' [id' [hd' [emd eid]]]].
  destruct (compile_inductive_parameters _ _ _ _ emd) as [_ [eu _]].
  destruct (compile_inductive_component _ _ _ _ eid) as [_ [_ [_ [es _]]]].
  assert (ev : md.(ind_variance) = md'.(ind_variance)).
  { unfold translate_mutual_inductive_body in emd.
    destruct (translate_context translate md.(ind_params)),
      (translate_list (translate_one_inductive_body translate) md.(ind_bodies)); try discriminate.
    now injection emd as <-. }
  assert (et : forall inst, translate_context translate (List.rev (ind_telescope md id inst)) =
                  Some (List.rev (ind_telescope md' id' inst))).
  { intros inst. apply translate_context_rev. now apply compile_ind_telescope. }
  assert (stable_telescope : forall universe_instance, consistent_instance_ext Σ md.(ind_universes) universe_instance ->
      stable_context translate_tFix Σ' (List.rev (ind_telescope md id universe_instance))
        (List.rev (ind_telescope md' id' universe_instance))).
  { intros universe_instance instance. apply stable_context_rev.
    eapply (stable_ind_telescope translate_tFix Σ Σ' wfΣ
      (compilation_fixpoint_substitution _ _ _ spec) Γ i md id universe_instance _ source_context hd instance).
    now apply compile_ind_telescope. }
  destruct (translate_stable_ctx_inst translate_tFix Σ Σ' wfΣ spec _ _ _ _ _ eΓ (stable_telescope u hu) hargs)
    as [ts [ets ht]].
  destruct (translate_stable_ctx_inst translate_tFix Σ Σ' wfΣ spec _ _ _ _ _ eΓ (stable_telescope u' hu') hargs')
    as [us [eus htu]].
  exists (tUp (id.(ind_sort)@[u]) s' (tInd i u ts)), (tInd i u' us), (tSort s').
  split; [cbn [translate_term]; now rewrite ets|].
  split; [cbn [translate_term]; now rewrite eus|]. split; [reflexivity|].
  rewrite es.
  eapply conv_up_Ind; [exact cumulative| |exact hd'| | | | | |exact ht|exact htu| | | |].
  - exact (translate_local_env_at _ _ _ _ hΓ eΓ).
  - now rewrite <- ev.
  - eapply translate_ind_movable; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite (compile_global_ext_constraints _ _ _ env). exact hcmp.
  - eapply translate_up_shapes; eassumption.
  - eapply compile_wf_sort; eassumption.
  - now rewrite <- es, (compile_global_ext_constraints _ _ _ env).
  - now rewrite <- es, (compile_global_ext_constraints _ _ _ env).
Qed.
End InductiveConversion.

End ConversionRules.

(** * Simultaneous induction and the compilation theorem *)

Section Preservation.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}
  {target_correct : @GuardCheckerCorrect cf gc_target}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext)
  (wfΣ : @wf pc cf gc_source Σ.1) (wfΣ' : @wf pc cf gc_target Σ'.1)
  (env : translated_declarations (translate_term translate_tFix) Σ Σ')
  (spec : FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ')
  (declaration_subst : forall kn md, declared_minductive Σ.1 kn md ->
    @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix
      (Σ.1, ind_universes md) Σ')
  (reject_cofix : forall Γ defs, @cofix_guard gc_source Σ Γ defs -> False).
(** Declaration-local stability is derived from the universally quantified
    local specification in the assembly proof below. *)
Local Abbreviation F := (translate_term translate_tFix Σ').
Local Abbreviation P := (@typing_compilation_motive cf gc_source gc_target translate_tFix Σ Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target translate_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target translate_tFix Σ').
Local Abbreviation src := (@typing cf gc_source Σ).
Local Abbreviation TP := (fun Γ t T => ((src Γ t T) × P Γ t T)%type).
Local Abbreviation CP := (fun Γ t u T => ((@convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T) × Pc Γ t u T)%type).
Local Abbreviation inst_ok := (compilation_fixpoint_instance _ _ _ spec).

Local Lemma typing_ih_under_binder Γ j :
  lift_typing1 TP Γ j -> lift_typing1 Pt Γ j.
Proof.
  intros h. eapply lift_typing_impl; [exact h|].
  intros t T [_ ih]. exact ih.1.
Qed.

Local Lemma typing_ih_context Γ :
  All_local_env (lift_typing1 TP) Γ -> All_local_env (lift_typing1 Pt) Γ.
Proof. intros h. eapply All_local_env_impl; [exact h|]. apply typing_ih_under_binder. Qed.

Local Lemma typing_ih_ctx_inst Γ args Δ :
  ctx_inst TP Γ args Δ -> ctx_inst Pt Γ args Δ.
Proof. intros h. eapply ctx_inst_impl; [exact h|]. intros t T [_ ih]; exact ih.1. Qed.

Local Lemma conv_ih_ctx_inst Γ args args' Δ :
  conv_ctx_inst CP Γ args args' Δ -> conv_ctx_inst Pc Γ args args' Δ.
Proof. intros h. eapply conv_ctx_inst_impl; [exact h|]. intros t u T [_ ih]; exact ih. Qed.

(** Retain source derivations when a telescope operation needs typed stability. *)
Local Lemma typing_source_ctx_inst Γ args Δ :
  ctx_inst TP Γ args Δ -> ctx_inst src Γ args Δ.
Proof.
  intros h. eapply ctx_inst_impl; [exact h|].
  intros t T [typed _]. exact typed.
Qed.

Local Lemma typing_ih_ctx_inst_with_source Γ args Δ :
  ctx_inst TP Γ args Δ ->
  ctx_inst (fun Γ t T => src Γ t T × Pt Γ t T) Γ args Δ.
Proof.
  intros h. eapply ctx_inst_impl; [exact h|].
  intros t T [typed ih]. exact (typed, ih.1).
Qed.

Local Lemma typing_ih_def_types Γ defs :
  All (on_def_type (lift_typing1 TP) Γ) defs ->
  All (on_def_type (lift_typing1 Pt) Γ) defs.
Proof. intros h. eapply All_impl; [exact h|]. intros d. apply typing_ih_under_binder. Qed.

Local Lemma typing_ih_def_bodies Γ Δ defs :
  All (on_def_body (lift_typing1 TP) Δ Γ) defs ->
  All (on_def_body (lift_typing1 Pt) Δ Γ) defs.
Proof. intros h. eapply All_impl; [exact h|]. intros d. apply typing_ih_under_binder. Qed.

Local Ltac project_typing :=
  let ih := fresh "typing_ih" in
  intros ? ? ? _ ih; exact ih.1.
Local Ltac project_conversion :=
  intros ? ? ? ? _ ?; assumption.
Local Ltac transport_sort :=
  first [eapply compile_wf_sort; eassumption
        |now rewrite (compile_global_ext_constraints _ _ _ env)].
Local Ltac project_case :=
  first [eapply (csc_conj_impl (gc := gc_source));
          [eassumption|auto|apply typing_ih_context|project_typing]
        |eapply (cbt_conj_impl (gc := gc_source));
          [eassumption|apply typing_ih_context|project_typing]].
Local Ltac project_source_case :=
  first [eapply (csc_conj_impl Σ P (gc := gc_source));
          [eassumption|intros; assumption|intros ?; apply wfl_conj_fst|intros; assumption]
        |eapply (cbt_conj_impl Σ P (gc := gc_source));
          [eassumption|intros ?; apply wfl_conj_fst|intros; assumption]].

Local Ltac project_relevance :=
  first [eapply (is_relevant_conj_impl (gc := gc_source)); [eassumption|project_typing]
        |eapply (is_irrelevant_conj_impl (gc := gc_source)); [eassumption|project_typing]].

Local Ltac solve_no_fix_head :=
  intros defs i e; discriminate e.

Lemma typing_conversion_compilation :
  (forall Γ t T, src Γ t T -> P Γ t T) ×
  (forall Γ t u T, @convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T -> Pc Γ t u T).
Proof.
  apply (typing_convSpec0_ind Σ P Pc).
  (* Variables and sorts. *)
  - intros Γ n d hΓ hn. split; [|solve_no_fix_head].
    eapply (translate_type_Rel _ _ Σ wfΣ (compilation_fixpoint_lift _ _ _ spec));
      [exact (wfl_conj_fst hΓ)|now apply typing_ih_context|exact hn].
  - intros Γ s hΓ hs. split; [|solve_no_fix_head].
    eapply translate_type_Sort; [now apply typing_ih_context|].
    eapply compile_wf_sort; eassumption.
  (* Products, lambdas, let binders and applications. *)
  - intros Γ na A B sA sB hA _ ihB. split; [|solve_no_fix_head].
    apply translate_type_Prod; [now apply typing_ih_under_binder|exact ihB.1].
  - intros Γ na A t B sA sB hA _ ihB _ iht. split; [|solve_no_fix_head].
    apply translate_type_Lambda; [now apply typing_ih_under_binder|exact ihB.1|exact iht.1].
  - intros Γ na b B t A s sA hB source_type ihA _ iht. split; [|solve_no_fix_head].
    eapply (translate_type_LetIn _ _ Σ wfΣ spec);
      [exact source_type|exact hB.1.1|now apply typing_ih_under_binder|exact ihA.1|exact iht.1].
  - intros Γ t na A B sA sB u hA source_type ihB _ iht source_arg ihu. split.
    + eapply (translate_type_App _ _ Σ wfΣ spec);
        [exact source_type|exact source_arg|now apply typing_ih_under_binder|exact ihB.1|exact iht.1|exact ihu.1].
    + now apply compiled_fixpoint_head_App, iht.
  (* Constants, inductives and constructors. *)
  - intros Γ kn u cd hΓ hd hu. split; [|solve_no_fix_head].
    eapply (translate_type_Const _ _ _ wfΣ env inst_ok); try eassumption. now apply typing_ih_context.
  - intros Γ ind u args md id hΓ hd hu ha. split; [|solve_no_fix_head].
    eapply (translate_type_Ind _ _ _ wfΣ env spec inst_ok); try eassumption.
    + exact (wfl_conj_fst hΓ).
    + now apply typing_ih_context.
    + now apply typing_ih_ctx_inst_with_source.
  - intros Γ ind k u args md id cd hΓ hd hu ha. split; [|solve_no_fix_head].
    eapply (translate_type_Construct _ _ _ wfΣ env spec inst_ok); try eassumption.
    + exact (wfl_conj_fst hΓ).
    + now apply typing_ih_context.
    + now apply typing_ih_ctx_inst_with_source.
  (* Case and projection use the translated declaration schemas. *)
  - cbv zeta.
    intros Γ ci p c brs indices ps md idecl hd source_ret ihret source_c ihc hs hb source_sort ihsort.
    split; [|solve_no_fix_head].
    eapply (translate_type_Case _ _ _ env wfΣ spec declaration_subst inst_ok wfΣ);
      [exact hd|exact source_ret|exact source_c|project_source_case|project_source_case
      |exact ihret.1|exact ihc.1|project_case|project_case|exact ihsort.1].
  - intros Γ p c u md id cd pd args s hd hu source_c ihc hl ha _ ihs heq.
    split; [|solve_no_fix_head].
    eapply (translate_type_Proj _ _ _ wfΣ env spec);
      try eassumption; [now apply typing_source_ctx_inst|exact ihc.1|now apply typing_ih_ctx_inst_with_source|exact ihs.1].
  (* Fixpoints and absence of source cofixpoints. *)
  - intros Γ defs i d hΓ hg hi htypes hbodies hfixctx hwf _.
    eapply (compile_type_Fix _ _ _ spec wfΣ); try eassumption.
    + now apply typing_ih_context.
    + now apply typing_ih_context.
    + constructor; try eassumption.
      * exact (wfl_conj_fst hΓ).
      * apply All_def_type_c_of. eapply All_impl; [exact htypes|].
        intros d'. apply lt_conj_fst.
      * apply All_def_body_c_of. eapply All_impl; [exact hbodies|].
        intros d'. apply lt_conj_fst.
    + now apply typing_ih_def_types.
    + now apply typing_ih_def_bodies.
  - intros Γ defs i d _ hguard. contradiction (reject_cofix _ _ hguard).
  - intros Γ p key cd hΓ hk hd hi hp. split; [|solve_no_fix_head].
    eapply (translate_type_Prim _ _ _ env wfΣ); try eassumption.
    + now apply typing_ih_context.
    + eapply (prim_hyps_conj_impl (gc := gc_source)); [exact hp|auto|].
      intros Δ t T _ ih; exact ih.1.
  - intros Γ t A B s _ iht _ ihB _ ihc. split; [|exact iht.2].
    eapply translate_type_Conv; [exact iht.1|exact ihB.1|exact ihc].
  - intros Γ A s s' cumulative _ ihA hs he. split; [|solve_no_fix_head].
    apply translate_type_Up; [exact cumulative|exact ihA.1|eapply compile_wf_sort; eassumption|].
    now rewrite (compile_global_ext_constraints _ _ _ env).
  - intros Γ t A s s' cumulative _ iht _ ihA hs he. split; [|exact iht.2].
    apply translate_type_Raise; [exact cumulative|exact iht.1|exact ihA.1|eapply compile_wf_sort; eassumption|].
    now rewrite (compile_global_ext_constraints _ _ _ env).
  - intros Γ t A s s' cumulative _ iht _ ihA hs he. split; [|exact iht.2].
    eapply translate_type_Lower; [exact cumulative|exact iht.1|exact ihA.1|eapply compile_wf_sort; eassumption|].
    now rewrite (compile_global_ext_constraints _ _ _ env).
  - intros Γ na sa sb A B s s' sT sU t cumulative _ _ iht _ ihT hcon hrel hs hle _ ihU.
    split; [|solve_no_fix_head].
    eapply translate_type_UpA; [exact cumulative|exact iht.1|exact ihT.1|exact hcon|exact hrel|
      eapply compile_wf_sort; eassumption|now rewrite (compile_global_ext_constraints _ _ _ env)|exact ihU.1].
  - intros Γ key value md view hΓ hd. split; [|solve_no_fix_head].
    eapply (translate_type_Nat _ _ _ env Γ key value md view); [now apply typing_ih_context|exact hd].
  - intros Γ name payload expansion hΓ _ ih hr hshape. split; [|solve_no_fix_head].
    eapply (translate_type_Str _ _ _ env); [exact ih.1|exact hr|exact hshape].
  (* Conversion. *)
  - intros Γ t u v A _ _ ih1 _ ih2. eapply translate_conv_Trans; eassumption.
  - intros Γ t u A _ ih. now apply translate_conv_Sym.
  - intros Γ t A _ ih. exact (translate_conv_Refl _ _ Γ t A ih.1).
  - intros Γ t u A B s _ ih _ ihB _ ihAB.
    eapply translate_conv_Conv; [exact ih|exact ihB.1|exact ihAB].
  - intros Γ ind u u' args args' md id hΓ hd hu hu' he ha.
    eapply (translate_conv_Ind _ _ _ wfΣ env spec inst_ok); try eassumption.
    + exact (wfl_conj_fst hΓ).
    + now apply typing_ih_context.
  - intros Γ ind k u u' args args' md id cd hΓ hd hu hu' he ha.
    eapply (translate_conv_Construct _ _ _ wfΣ env spec inst_ok); try eassumption.
    + exact (wfl_conj_fst hΓ).
    + now apply typing_ih_context.
  - intros Γ s s' hΓ hs hs' he. apply translate_conv_Sort.
    + now apply typing_ih_context.
    + eapply compile_wf_sort; eassumption.
    + eapply compile_wf_sort; eassumption.
    + now rewrite (compile_global_ext_constraints _ _ _ env).
  - intros Γ kn cd u u' hΓ hd hu hu' hcmp Γ' eΓ.
    destruct (compile_declared_constant _ _ _ wfΣ env _ _ hd)
      as [cd' [hd' [eT [_ hdecl_universes]]]].
    exists (tConst kn u), (tConst kn u'), (subst_instance_constr u cd'.(cst_type)).
    repeat split; try reflexivity.
    + exact (translate_term_subst_instance _ _ inst_ok _ u _ eT).
    + eapply conv_Const; [|exact hd'| | |].
      * eapply translate_local_env_at; [now apply typing_ih_context|exact eΓ].
      * rewrite <- hdecl_universes. eapply compile_consistent_instance; eassumption.
      * rewrite <- hdecl_universes. eapply compile_consistent_instance; eassumption.
      * change (cmp_universe_instance (eq_universe Σ') u u').
        unfold eq_universe in *. now rewrite (compile_global_ext_constraints _ _ _ env).
  - intros Γ na na' t t' u u' A A' B B' sa sa' sb sb'
      hn hsa wsa hsb wsb hbind _ ihA source_B ihB _ iht source_u ihu.
    eapply (translate_conv_App _ _ _ wfΣ spec); try eassumption;
      first [exact (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ source_B).1
            |exact (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ source_u).1
            |apply typing_ih_under_binder; exact hbind
            |eapply compile_wf_sort; eassumption
            |now rewrite (compile_global_ext_constraints _ _ _ env)].
  - intros Γ na na' A A' B B' sa sa' sb sb' t t'
      hn hsa wsa hsb wsb hbind _ ihA _ ihB _ iht.
    eapply translate_conv_Lambda; try eassumption;
      first [apply typing_ih_under_binder; exact hbind
            |eapply compile_wf_sort; eassumption
            |now rewrite (compile_global_ext_constraints _ _ _ env)].
  - intros Γ na na' A A' B B' sa sa' sb sb'
      hn hsa wsa hsb wsb hbind _ ihA _ ihB.
    eapply translate_conv_Prod; try eassumption;
      first [apply typing_ih_under_binder; exact hbind
            |eapply compile_wf_sort; eassumption
            |now rewrite (compile_global_ext_constraints _ _ _ env)].
  - intros Γ na na' b b' A A' B B' sa sa' sb t t'
      hn hsa wsa hbind source_a ihb _ ihA source_B ihB _ iht.
    eapply (translate_conv_LetIn _ _ _ wfΣ spec); try eassumption;
      first [exact (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ source_B).1
            |exact (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ source_a).1
            |apply typing_ih_under_binder; exact hbind
            |eapply compile_wf_sort; eassumption
            |now rewrite (compile_global_ext_constraints _ _ _ env)].
  - cbv zeta.
    intros Γ ci p q ps qs c d brs brs' typs indices indices' md id hd he
      source_ret ihp hs hb source_sort ihsort source_other_ret ihq hs' hb' hp source_c ihc hbr source_other_case ihcase.
    apply (translate_conv_Case _ _ _ env wfΣ spec declaration_subst inst_ok wfΣ
      Γ ci p q ps qs c d brs brs' typs indices indices' md id);
      try eassumption; try project_source_case; try project_case.
    + exact (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ source_c).1.
    + exact ihp.1.
    + exact ihsort.1.
    + exact ihq.1.
    + eapply (conv_branches_conj_impl (gc := gc_source)); [exact hbr|project_conversion].
    + exact ihcase.1.
  - intros Γ p c c' u u' md id cd pd args args' s s' hd he hs hcmp hu hu' hlen
      _ ihs ha source_c ihc hps.
    eapply (translate_conv_Proj _ _ _ wfΣ env spec);
      try eassumption; [exact (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ source_c).1|exact ihs.1].
  - intros Γ defs other i d selected ctx guard other_guard types bodies
      other_types other_bodies fix_ctx other_fix_ctx shape other_shape comparison _ _.
    exact (compile_conv_Fix_rule _ _ _ env spec wfΣ wfΣ' Γ defs other i d
      selected ctx guard other_guard types bodies other_types other_bodies
      fix_ctx other_fix_ctx shape other_shape comparison).
  - intros Γ defs defs' i d hi hΓ hg. contradiction (reject_cofix _ _ hg).
  - intros Γ p q key cd hΓ hk hd hi hp hq hc.
    apply (translate_conv_Prim _ _ _ env wfΣ Γ p q key cd);
      try eassumption.
    + now apply typing_ih_context.
    + eapply (prim_hyps_conj_impl (gc := gc_source)); [exact hp|auto|project_typing].
    + eapply (prim_hyps_conj_impl (gc := gc_source)); [exact hq|auto|project_typing].
    + eapply conv_prims_impl; [exact hc|]. intros Δ t u T [_ ih]; exact ih.
  - intros Γ na A t a B sa sb na' A' B' sa' sb' hbind source_B ihB source_t iht source_a iha _ ihlam.
    eapply (translate_conv_beta _ _ _ wfΣ spec);
      [exact source_B|exact source_t|exact source_a|now apply typing_ih_under_binder|exact ihB.1|exact iht.1|exact iha.1|exact ihlam.1].
  - intros Γ na A t a B sa sb hbind source_t iht source_B ihB.
    eapply (translate_conv_zeta _ _ _ wfΣ spec);
      [exact hbind.1.1|exact source_t|exact source_B|now apply typing_ih_under_binder|exact iht.1|exact ihB.1].
  - intros Γ i body d hΓ hi hb.
    eapply (translate_conv_rel _ _ _ wfΣ spec);
      [exact (wfl_conj_fst hΓ)|now apply typing_ih_context|exact hi|exact hb].
  - cbv zeta.
    intros Γ ci md id cd k u args p ps brs br indices hd hcmp hrel source_c ihc hir
      hcd ha hcty source_ret ihret hs hb source_sort ihsort hbr hlen.
    apply (translate_conv_iota_rel _ _ _ env wfΣ spec declaration_subst inst_ok wfΣ
      Γ ci md id cd k u args p ps brs br indices);
      try eassumption; try project_source_case; try project_case; try project_relevance.
    + exact ihc.1.
    + now apply typing_ih_ctx_inst_with_source.
    + exact ihret.1.
    + exact ihsort.1.
  - cbv zeta.
    intros Γ ci md id cd indices c p ps brs br s hd hir helim hfields source_c ihc hirr
      source_ret ihret hs hb source_sort ihsort hcd hbr _ ihconv.
    apply (translate_conv_iota_irrel _ _ _ env wfΣ spec declaration_subst inst_ok wfΣ
      Γ ci md id cd indices c p ps brs br s);
      try eassumption; try project_source_case; try project_case; try project_relevance.
    + exact ihc.1.
    + exact ihret.1.
    + exact ihsort.1.
  - intros Γ defs i args narg fn arg Targ T ht iht hunf hcon ha hta _ hr.
    eapply (compile_conv_fix _ _ _ spec wfΣ' wfΣ); try eassumption.
    eapply (is_relevant_conj_impl (gc := gc_source)); [exact hr|intros Δ t A h _; exact h].
  - intros Γ p u pars s defs i args narg fn T ht.
    contradiction (reject_typed_cofix_projection reject_cofix Γ p u pars s defs i args T ht).
  - intros Γ kn cd body hd u _ iht hb.
    eapply (translate_conv_delta _ _ _ wfΣ env inst_ok); [exact hd|exact iht.1|exact hb].
  - intros Γ p u pars sp md id cd pd args u' arg T source_proj ihproj _ iharg hn hd ha he.
    eapply (translate_conv_proj _ _ _ wfΣ env spec); try eassumption;
      [exact ihproj.1|exact iharg.1|now apply typing_ih_ctx_inst_with_source].
  - intros Γ lift u cd mk u' cd' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
      hd hl hd' hm hn hf hs _ ihq hr _ iht _ ihr.
    apply (translate_conv_quot_lift _ _ _ wfΣ env Γ lift u cd mk u' cd'
      n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T);
      [exact hd|exact hl|exact hd'|exact hm|exact hn|exact hf|exact hs|exact ihq.1|
       |exact iht.1|exact ihr.1].
    destruct hr as [s [[_ ihs] hrel]]. exact (s; (ihs.1, hrel)).
  - intros Γ ind u cd mk u' cd' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
      hd hl hd' hm hn hf _ ihq hr _ iht _ ihr.
    apply (translate_conv_quot_ind _ _ _ wfΣ env Γ ind u cd mk u' cd'
      n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T);
      [exact hd|exact hl|exact hd'|exact hm|exact hn|exact hf|exact ihq.1|
       |exact iht.1|exact ihr.1].
    destruct hr as [s [[_ ihs] hrel]]. exact (s; (ihs.1, hrel)).
  - intros Γ t u A _ iht _ ihu hir.
    apply translate_conv_PI; [exact iht.1|exact ihu.1|].
    destruct hir as [s [[_ ihs] hrel]]. exact (s; (ihs.1, hrel)).
  - intros Γ na t u A B sa sb hbind source_B ihB source_t iht source_u ihu _ ih.
    eapply (translate_conv_eta_fun _ _ _ wfΣ spec); try eassumption;
      [exact (lt_conj_fst hbind)|now apply typing_ih_under_binder|exact ihB.1|exact iht.1|exact ihu.1].
  - intros Γ t u ind md id cd univ args hd he _ iht _ ihu _ ih.
    eapply (translate_conv_η_record _ _ _ wfΣ env); try eassumption;
      [exact iht.1|exact ihu.1].
  - intros Γ t u A s s' cumulative _ ih _ ihA hs he.
    eapply translate_conv_Raise; [exact cumulative|exact ih|exact ihA.1|transport_sort|transport_sort].
  - intros Γ t u A s s' cumulative _ ih _ ihA hs he.
    eapply translate_conv_Lower; [exact cumulative|exact ih|exact ihA.1|transport_sort|transport_sort].
  - intros Γ A A' s s' t t' cumulative hs hs' ht ht' he he' hl hl' _ ih.
    eapply translate_conv_Up; try exact cumulative; try exact ih; transport_sort.
  - intros Γ A s s' cumulative _ ih hs he.
    eapply translate_conv_up_refl; [exact cumulative|exact ih.1|transport_sort|transport_sort].
  - intros Γ A s s' s'' cumulative _ ih hs hs' he he'.
    eapply translate_conv_up_up; try exact cumulative; try exact ih.1; transport_sort.
  - intros Γ na A B sa sb s' cumulative hbind _ ih hs he.
    eapply translate_conv_up_Prod; [exact cumulative|now apply typing_ih_under_binder|exact ih.1|transport_sort|transport_sort].
  - intros Γ na A B s1 s1' s2 cumulative hbind _ ih _ ih' hs hs' he.
    eapply translate_conv_up_dom;
      [exact cumulative|now apply typing_ih_under_binder|exact ih.1|exact ih'.1|transport_sort|transport_sort|transport_sort].
  - intros Γ ci p c brs s T cumulative hs he _ ih _ ih'.
    eapply (translate_conv_case_up _ _ _ env); [exact cumulative|exact hs|exact he|exact ih.1|exact ih'.1].
  - intros Γ defs defs' i T cumulative _ ih' _ ih hm.
    eapply (translate_conv_fix_up _ _ _ env spec wfΣ' wfΣ); [exact cumulative|exact ih|exact ih'|].
    eapply (conv_mfixpoint_up_conj_impl (gc := gc_source)); [exact hm|project_conversion].
  - intros Γ defs defs' i T _ ht.
    contradiction (reject_typed_cofix reject_cofix Γ defs' i T ht).
  - intros Γ T T' s t f f' sU cumulative htf ihf _ ihf' _ ihT he _ ih.
    eapply (@translate_conv_UpA cf gc_source gc_target translate_tFix Σ Σ'); [exact cumulative|exact htf|exact ihf.1|exact ihf'.1|exact ihT|
      transport_sort|exact ih].
  - intros Γ na sa sb A B na' sa' sb' A' B' s s' f a cumulative hbind source_B ihB source_a iha
      hcon source_head ihf _ ihr.
    eapply (translate_conv_upA_beta _ _ _ wfΣ spec);
      [exact cumulative|exact source_B|exact source_a|exact source_head|now apply typing_ih_under_binder|exact ihB.1|exact iha.1|exact hcon|exact ihf.1|exact ihr.1].
  - intros Γ ind u u' args args' md id v s cumulative hΓ hd hv hm hu hu' hcmp ha ha' hshape hs hle heq.
    eapply (translate_conv_up_Ind _ _ _ wfΣ env spec inst_ok);
      try eassumption; [exact (wfl_conj_fst hΓ)|now apply typing_ih_context|now apply typing_ih_ctx_inst_with_source|now apply typing_ih_ctx_inst_with_source].
  - intros Γ i k u u' pars pars' fields fields' md id cd v T hΓ hd hv hu hu' hc hl hl'
      _ iht _ iht' ha.
    eapply (translate_conv_Construct_irr _ _ _ wfΣ env spec inst_ok);
      try eassumption; [exact (wfl_conj_fst hΓ)|now apply typing_ih_context|exact iht.1|exact iht'.1].
  - intros Γ ind n T _ ihn _ ihview. apply translate_conv_nat_view; [exact ihn.1|exact ihview.1].
  - intros Γ name payload expansion T _ ih _ ihexp.
    apply translate_conv_str_view; [exact ih.1|exact ihexp.1].
Qed.
Local Lemma compile_well_formed_context Γ :
  All_local_env (lift_typing1 src) Γ ->
  ∑ Γ', (translate_context F Γ = Some Γ') × All_local_env (lift_typing1 (@typing cf gc_target Σ')) Γ'.
Proof.
  intros hΓ. apply translate_local_env.
  eapply All_local_env_impl; [exact hΓ|].
  intros Δ j hj. eapply lift_typing_impl; [exact hj|].
  intros t T ht. exact (typing_conversion_compilation.1 _ _ _ ht).1.
Qed.

(** A source conversion supplies a translated context, both translated
    terms, and their translated common type. *)
Theorem fixpoint_compilation_preserves_conversion Γ t u T :
  @convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T ->
  ∑ Γ' t' u' T',
      (translate_context F Γ = Some Γ')
    × (F t = Some t') × (F u = Some u') × (F T = Some T')
    × @convSpec0 cf gc_target (@typing cf gc_target) Σ' Γ' t' u' T'.
Proof.
  intros h.
  destruct (compile_well_formed_context _ (convSpec0_wf_local h)) as [Γ' [hΓ _]].
  destruct (typing_conversion_compilation.2 _ _ _ _ h _ hΓ)
    as [t' [u' [T' [et [eu [eT h']]]]]].
  exists Γ', t', u', T'. exact (hΓ, (et, (eu, (eT, h')))).
Qed.

End Preservation.

(** * Construction of the compilation specification *)

Section FixpointCompilation.
Context {cf : checker_flags} {pc : PositivityCriterion} {gc_source gc_target : GuardChecker}
  (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Local Abbreviation compile := (translate_term translate_tFix).
Context
  (preserve_environment : compilation_preserves_environment cf pc gc_source gc_target compile)
  (preserve_typing : compilation_preserves_typing cf pc gc_source gc_target compile).

Definition fixpoint_compilation_specification :
  GuardCompilationSpecification cf pc gc_source gc_target compile.
Proof.
  refine {| compilation_environment := preserve_environment;
            compilation_typing := preserve_typing |}.
  intros Σ' na s propositional.
  exists (False_impredicative na s). split.
  - apply translate_term_false_impredicative.
  - intros consistent. exact (consistent na s propositional).
Defined.
End FixpointCompilation.

Section FixpointCompilationAssembly.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}
  {target_correct : @GuardCheckerCorrect cf gc_target}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Local Abbreviation compile := (translate_term translate_tFix).
Local Abbreviation Declarations := (translated_declarations compile).
Local Abbreviation LocalSpec := (FixpointCompilationSpecification cf gc_source gc_target translate_tFix).
Local Abbreviation RejectCofix Σ := (forall Γ defs, @cofix_guard gc_source Σ Γ defs -> False).
Context
  (preserve_environment : compilation_preserves_environment cf pc gc_source gc_target compile)
  (prefix_coherent : compile_tFix_prefix_coherent translate_tFix)
  (local_spec : forall Σ Σ', @wf_ext pc cf gc_source Σ -> @wf_ext pc cf gc_target Σ' ->
    translate_environment compile Σ = Some Σ' ->
    Declarations Σ Σ' -> LocalSpec Σ Σ')
  (reject_cofix : forall Σ, @wf_ext pc cf gc_source Σ -> RejectCofix Σ).

Theorem fixpoint_compilation_preserves_typing :
  compilation_preserves_typing cf pc gc_source gc_target compile.
Proof.
  intros Σ Σ' Γ t T wf_source henv ht.
  destruct (preserve_environment Σ wf_source) as [target [htarget wf_target]].
  rewrite henv in htarget. injection htarget as <-.
  pose proof (wf_ext_wf _ wf_source) as wf_source_env.
  pose proof (wf_ext_wf _ wf_target) as wf_target_env.
  assert (names : NoDup (map fst Σ'.1.(declarations))).
  { destruct wf_target_env as [_ hdecls]. eapply NoDup_on_global_decls; exact hdecls. }
  pose proof (translate_environment_declarations _ _ _ prefix_coherent henv names) as e_decls.
  pose proof (local_spec _ _ wf_source wf_target henv e_decls) as spec.
  assert (declaration_stability : forall kn md, declared_minductive Σ.1 kn md ->
    @FixpointCompilationIsStableUnderSubstitution cf gc_source translate_tFix
      (Σ.1, ind_universes md) Σ').
  { intros kn md declared.
    eapply (declaration_substitution_law translate_tFix prefix_coherent local_spec
      Σ Σ' kn (InductiveDecl md)); try eassumption.
    unshelve eapply declared_minductive_to_gen in declared; eauto. }
  pose proof (typing_conversion_compilation _ _ _ wf_source_env wf_target_env e_decls spec declaration_stability
    (reject_cofix _ wf_source)).1 as translate_typing.
  destruct (compile_well_formed_context _ _ _ wf_source_env wf_target_env
    e_decls spec declaration_stability (reject_cofix _ wf_source) _ (typing_wf_local ht)) as [Γ' [eΓ _]].
  destruct ((translate_typing _ _ _ ht).1 _ eΓ) as [t' [T' [et [eT ht']]]].
  exists Γ', t', T'. exact (eΓ, (et, (eT, ht'))).
Qed.

(** Fixpoint compilation preserves typing for source guards that reject
    cofixpoints, provided the translated declarations are well-formed and
    compilation respects extension of the declaration prefix. *)
Definition compile_fixpoints_correct
    (source_empty : forall Σ defs, @guard_obligations gc_source Σ defs = [])
    (target_empty : forall Σ defs, @guard_obligations gc_target Σ defs = []) :
  GuardCompilationSpecification cf pc gc_source gc_target compile :=
  fixpoint_compilation_specification translate_tFix preserve_environment
    fixpoint_compilation_preserves_typing.
End FixpointCompilationAssembly.

(** * Reflection and relative consistency *)

Section Reflection.
Context {cf pc gc_source gc_target compile}
  (spec : GuardCompilationSpecification cf pc gc_source gc_target compile).

Theorem reflect_uninhabited Σ Σ' T T' :
  @wf_ext pc cf gc_source Σ ->
  translate_environment compile Σ = Some Σ' ->
  compile Σ' T = Some T' ->
  uninhabited cf gc_target Σ' T' ->
  uninhabited cf gc_source Σ T.
Proof.
  intros wfΣ env translated empty t typed.
  destruct (compilation_typing spec Σ Σ' [] t T wfΣ env typed)
    as (Γ' & t' & U & ctx & _ & ty & typed').
  change (Some [] = Some Γ') in ctx. injection ctx as <-.
  rewrite translated in ty. injection ty as <-. exact (empty t' typed').
Qed.

Theorem relative_consistency Σ :
  @wf_ext pc cf gc_source Σ ->
  (forall Σ', translate_environment compile Σ = Some Σ' ->
    @wf_ext pc cf gc_target Σ' -> consistency cf gc_target Σ') ->
  consistency cf gc_source Σ.
Proof.
  intros wfΣ consistent na s prop.
  destruct (compilation_environment spec Σ wfΣ) as (Σ' & env & wfΣ').
  destruct (compilation_false_impredicative spec Σ' na s prop)
    as (T' & translated & empty).
  exact (reflect_uninhabited Σ Σ' _ T' wfΣ env translated
    (empty (consistent Σ' env wfΣ'))).
Qed.

End Reflection.

Section FixpointCompilation.
Context {cf : checker_flags} {pc : PositivityCriterion} {gc_source gc_target : GuardChecker}
  (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Local Abbreviation compile := (translate_term translate_tFix).
Context
  (preserve_environment : compilation_preserves_environment cf pc gc_source gc_target compile)
  (preserve_typing : compilation_preserves_typing cf pc gc_source gc_target compile).

Theorem fixpoint_relative_consistency Σ :
  @wf_ext pc cf gc_source Σ ->
  (forall Σ', translate_environment compile Σ = Some Σ' ->
    @wf_ext pc cf gc_target Σ' -> consistency cf gc_target Σ') ->
  consistency cf gc_source Σ.
Proof. exact (relative_consistency (fixpoint_compilation_specification translate_tFix preserve_environment preserve_typing) Σ). Qed.
End FixpointCompilation.
