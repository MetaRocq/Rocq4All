(* Distributed under the terms of the MIT license. *)
(** Operational equations for ordered closure of nested recursors. *)
From Stdlib Require Import List Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanListElimination.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversion
  TemplateConversionDeltaHeights TemplateBetaSpine.
From MetaRocq.SafeChecker.GuardChecker Require Import
  TemplateNestedStructuralGuard TemplateListEliminationSoundness TemplateListGuardSoundness.
Import ListNotations TemplateDeltaHeights ListElimination ListGuard.
Set Default Goal Selector "!".

Module ListClosure.

Lemma replace_mkApps k v d f xs :
  nested_replace k v d (mkApps f xs) =
    mkApps (nested_replace k v d f) (map (nested_replace k v d) xs).
Proof.
  destruct xs as [|x xs]; [reflexivity|].
  destruct f; cbn [mkApps nested_replace app]; try reflexivity.
  now rewrite map_app, mkApps_app.
Qed.

Local Lemma undo_lift v d t :
  Ast.subst [v] d (lift 1 d t) = Ast.subst [] d t.
Proof.
  pose proof (beta_subst_lift [v] 0 d d t (le_n _) (le_n _)) as E.
  now rewrite syntax_zero_lift in E.
Qed.

Local Ltac solve_maps :=
  unfold Ast.map_predicate, Ast.map_branch, TemplateBasicAst.map_def;
  unfold Ast.tCasePredProp, TemplateSyntaxEquality.tCaseBrsType, TemplateSyntaxEquality.tFixType in *;
  cbn in *;
  try (match goal with |- context [Ast.pinvert ?p] =>
    let o := fresh in set (o := Ast.pinvert p) in *; clearbody o; destruct o; cbn in * end);
  repeat match goal with H : (_ * _)%type |- _ => destruct H end;
  rewrite ?map_map, ?length_map;
  repeat first [
    reflexivity
  | solve [match goal with
      | H : forall _ : nat, _ |- _ => first [apply H | rewrite Nat.add_comm; apply H]; lia
    end]
  | eapply All_map_eq; [eassumption|intros ? Hx; cbn in Hx |- *;
      try match type of Hx with (_ * _)%type => destruct Hx end]
  | progress f_equal ].

(** The extra binder introduced by [nested_tie] disappears on unfolding.
    Even for open bodies the resulting substitution is capture avoiding.
    [Ast.subst [] d] accounts for the flattening of application spines. *)
Lemma undo_tie k v d t :
  Ast.subst [v] d (nested_replace k (tRel 0) d (lift 1 d t)) =
  nested_replace k v d (Ast.subst [] d t).
Proof.
  induction t in d |- * using TemplateSyntaxEquality.term_forall_list_rect;
    try solve [
      lazymatch goal with
      | |- Ast.subst _ _ (nested_replace _ _ _ (lift _ _ ?t)) = _ =>
        exact (undo_lift v d t)
      end ];
    cbn [Ast.subst Ast.lift nested_replace app];
    try rewrite replace_mkApps, beta_subst_mkApps; try solve [solve_maps].
  - destruct (Nat.leb_spec d n).
    + cbn. destruct (Nat.leb_spec d (S n)); [|lia].
      replace (S n - d) with (S (n - d)) by lia.
      destruct (n - d); cbn; now rewrite Nat.sub_0_r.
    + destruct (Nat.leb_spec d n); [lia|reflexivity].
  - destruct (Kername.eqb k s); [|reflexivity].
    cbn. rewrite Nat.add_0_r. now rewrite Nat.leb_refl, Nat.sub_diag.
Qed.

Theorem nested_tie_unfold inline k d body closed :
  nested_tie inline (k, d) body = IOk closed ->
  (nested_occurs k body = false /\ closed = body) \/
  (nested_occurs k body = true /\ exists ds,
    closed = tFix ds 0 /\
    template_unfold false ds 0 = Some (B.rarg d, nested_replace k closed 0 (norm body))).
Proof.
  unfold nested_tie. destruct (nested_occurs k body).
  - destruct (existsb _ _); [discriminate|].
    injection 1 as <-. right. split; [reflexivity|].
    eexists. split; [reflexivity|].
    unfold template_unfold, template_recursive_subst.
    cbn [nth_error option_map length B.dbody B.rarg].
    rewrite shared_subst_exact. unfold rel, LeanQuotient.lift0.
    now rewrite undo_tie.
  - injection 1 as <-. now left.
Qed.

Local Lemma lift_above n k d t : d <= k -> k <= n + d ->
  lift 1 k (lift n d t) = lift (S n) d t.
Proof.
  induction t in k, d |- * using TemplateSyntaxEquality.term_forall_list_rect;
    intros lo hi; cbn [Ast.lift]; try solve [solve_maps].
  destruct (Nat.leb_spec d n0); cbn;
    [destruct (Nat.leb_spec k (n + n0))|destruct (Nat.leb_spec k n0)];
    [reflexivity|lia|lia|reflexivity].
Qed.

Lemma replace_lift k v d j t : j <= d ->
  nested_replace k v (S d) (lift 1 j t) = lift 1 j (nested_replace k v d t).
Proof.
  induction t in d, j |- * using TemplateSyntaxEquality.term_forall_list_rect;
    intros le; cbn [nested_replace Ast.lift app];
    try rewrite beta_lift_mkApps; unfold app; try solve [solve_maps].

  destruct (Kername.eqb k s); [|reflexivity].
  symmetry. apply lift_above; lia.
Qed.

(** The laws needed by the generated List.rec application. No law is
    imposed on the replacements of any other recursor in the block. *)
Record compatible (key : kername) (R : nat -> term -> term) : Prop := {
  keep_head : forall d u, R d (tConst key u) = tConst key u;
  keep_rel : forall d i, R d (tRel i) = tRel i;
  map_lambda : forall d n a b,
    R d (tLambda n a b) = tLambda n (R d a) (R (S d) b);
  map_apps : forall d f xs,
    R d (mkApps f xs) = mkApps (R d f) (map (R d) xs);
  map_lift : forall d t, R (S d) (lift 1 0 t) = lift 1 0 (R d t)
}.

Lemma compatible_comp key R T :
  compatible key R -> compatible key T ->
  compatible key (fun d t => T d (R d t)).
Proof.
  intros [hr rr lr ar wr] [ht rt lt at' wt].
  constructor; intros; now rewrite ?hr, ?rr, ?lr, ?ar, ?wr, ?ht, ?rt, ?lt,
    ?at', ?wt, ?map_map.
Qed.

Lemma compatible_replace key k v :
  Kername.eqb k key = false -> compatible key (nested_replace k v).
Proof.
  intro diff. constructor.
  - intros. cbn. now rewrite diff.
  - reflexivity.
  - reflexivity.
  - apply replace_mkApps.
  - intros. apply replace_lift. lia.
Qed.

Local Lemma norm_depth d j t :
  Ast.subst [] d t = Ast.subst [] j t.
Proof.
  induction t in d, j |- * using TemplateSyntaxEquality.term_forall_list_rect;
    cbn [Ast.subst]; try solve [solve_maps].
  destruct (d <=? n), (j <=? n); try reflexivity;
    destruct (n - d), (n - j); cbn; now rewrite Nat.sub_0_r.
Qed.

Lemma compatible_norm key : compatible key (Ast.subst []).
Proof.
  constructor.
  - reflexivity.
  - intros. cbn. destruct (Nat.leb _ _); [|reflexivity].
    destruct (i - d); cbn; now rewrite Nat.sub_0_r.
  - reflexivity.
  - apply beta_subst_mkApps.
  - intros. rewrite (norm_depth (S d) 0), (norm_depth d 0).
    exact (beta_subst_lift [] 1 0 0 t (le_n _) (Nat.le_0_l _)).
Qed.

Fixpoint many (reps : list (kername * term)) (d : nat) (t : term) :=
  match reps with
  | [] => t
  | (k, v) :: rest => many rest d (nested_replace k v d t)
  end.

Lemma many_zero rs t : many rs 0 t = nested_subst_all rs t.
Proof.
  induction rs as [|[k v] rs IH] in t |- *; [reflexivity|]. apply IH.
Qed.

Definition apart {A} key (rs : list (kername * A)) :=
  Forall (fun kv => Kername.eqb (fst kv) key = false) rs.

Lemma compatible_many key rs : apart key rs -> compatible key (many rs).
Proof.
  induction rs as [|[k v] rs IH]; intro apart_keys.
  - constructor; cbn; intros; try reflexivity. now rewrite map_id.
  - inversion apart_keys. apply (compatible_comp key (nested_replace k v) (many rs)).
    + now apply compatible_replace.
    + now apply IH.
Qed.

Lemma ordered_many key fuel inline later t body :
  apart key later -> nested_ordered_body fuel inline later t = IOk body ->
  exists rs, apart key rs /\ body = many rs 0 t.
Proof.
  destruct fuel as [|fuel]; [discriminate|].
  cbn [nested_ordered_body].
  match goal with
    | |- _ -> ibind (?reps later []) _ = _ -> _ =>
      set (compute := reps)
  end.
  intros away success.
  assert (safe : forall todo acc rs,
    apart key todo -> apart key acc -> compute todo acc = IOk rs -> apart key rs).
  { induction todo as [|[k d] rest IH]; intros acc rs todo_ok acc_ok ok.
    - injection ok as <-. exact acc_ok.
    - inversion todo_ok. unfold compute in ok at 1; fold compute in ok.
      destruct (existsb _ _) in ok.
      + destruct (nested_ordered_body _ _ _ _) in ok; try discriminate.
        cbn [ibind] in ok.
        destruct (nested_tie _ _ _) in ok; try discriminate.
        eapply IH; [eassumption| |exact ok].
        unfold apart. rewrite List.Forall_app. split; [assumption|].
        constructor; [assumption|constructor].
      + eapply IH; eassumption. }
  destruct (compute later []) as [rs| | ] eqn:chosen; try discriminate.
  injection success as <-. exists rs. split.
  - eapply safe; [exact away|constructor|exact chosen].
  - symmetry. apply many_zero.
Qed.

(** The root term after closure is either a plain definition or a
    fixpoint. In the latter case the equation is about its actual unfolding
    (which still requires an appropriate major to reduce). *)
Definition exposes (arg : nat) (closed body : term) :=
  closed = body \/ exists ds,
    closed = tFix ds 0 /\ template_unfold false ds 0 = Some (arg, body).

(** [R] is a sequence of nested replacements that produces the ordered
    body, followed, exactly when a tie is needed, by normalization and
    replacement of the self constant by the resulting fixpoint. *)
Definition closure_action key fuel inline later self d closed R :=
  exists rs, apart key rs /\
    nested_ordered_body fuel inline later (B.dbody d) = IOk (many rs 0 (B.dbody d)) /\
    R = if nested_occurs self (many rs 0 (B.dbody d))
        then fun j t => nested_replace self closed j (Ast.subst [] j (many rs j t))
        else many rs.

Lemma closed_compatible key fuel inline later self d closed :
  Kername.eqb self key = false ->
  apart key later ->
  close_ordered fuel inline later (self, d) = IOk closed ->
  exists R,
    closure_action key fuel inline later self d closed R /\
    compatible key R /\ exposes (B.rarg d) closed (R 0 (B.dbody d)).
Proof.
  intros ne away. unfold close_ordered. cbn [snd].
  destruct (nested_ordered_body _ _ _ _) as [body| | ] eqn:ordered; try discriminate.
  destruct (ordered_many _ _ _ _ _ _ away ordered) as [rs [apart_rs ->]].
  intro tie. destruct (nested_tie_unfold _ _ _ _ _ tie) as
    [[free plain]|[occurs tied]].
  - exists (many rs). split.
    + exists rs. split; [exact apart_rs|]. split; [exact ordered|now rewrite free].
    + split; [now apply compatible_many|now left].
  - exists (fun j t => nested_replace self closed j (Ast.subst [] j (many rs j t))).
    split; [exists rs; split; [exact apart_rs|]; split; [exact ordered|now rewrite occurs]|].
    split; [|now right].
    apply (compatible_comp _ _ (nested_replace self closed)).
    + apply (compatible_comp _ (many rs) (Ast.subst [])).
      * now apply compatible_many.
      * apply compatible_norm.
    + now apply compatible_replace.
Qed.

Lemma compatible_lambdas key R depth ds t :
  compatible key R ->
  strip_rec_lambdas #|ds| (R depth (lambdas ds t)) = Some (R (#|ds| + depth) t).
Proof.
  intro C. induction ds as [|decl ds IH] in depth |- *; [reflexivity|].
  cbn [length lambdas fold_right]. rewrite (map_lambda _ _ C).
  cbn [strip_rec_lambdas Nat.add]. rewrite <- Nat.add_succ_r. apply IH.
Qed.

(** The substituted callback uses precisely the substituted minor arguments.
    Their depth is the parameter context plus head and tail, because the
    final induction hypothesis is inserted by a separate lift. *)
Lemma map_step key R d n m k a b c minor args (C : compatible key R) :
  R d (tLambda n a (tLambda m b (tLambda k c
    (mkApps (tRel (S minor)) (map (lift 1 0) args ++ [tRel 0]))))) =
  tLambda n (R d a) (tLambda m (R (S d) b) (tLambda k (R (S (S d)) c)
    (mkApps (tRel (S minor)) (map (lift 1 0) (map (R (S (S d))) args) ++ [tRel 0])))).
Proof.
  rewrite !(map_lambda _ _ C), (map_apps _ _ C), map_app, !map_map.
  cbn [map]. rewrite !(keep_rel _ _ C).
  do 5 f_equal. apply map_ext. intro x. apply (map_lift _ _ C).
Qed.

Definition preserves_after R self own depth branches elem actuals :=
  exists nilb consb motive step minor args call u,
    branches = [nilb; consb] /\
    map (R depth) actuals = [R depth elem; motive; R depth (bbody nilb); step; tRel 0] /\
    deapp (bbody consb) = (tRel minor, args ++ [call]) /\
    Instance.eqb u own = true /\
    deapp call = (tConst self u, vars (depth - 1) (depth - 1 + 3) ++ [tRel 0]) /\
    forall h t ih, beta_apply (norm step) [h; t; ih] =
      mkApps (Ast.subst [norm t; norm h] 0
        (mkApps (tRel minor) (map (R (S (S depth))) args))) [ih].

Lemma plan_compatible key R self own ds result branches elem ty s args :
  compatible key R ->
  list_rec_plan self own ds result branches elem ty = Some (s, args) ->
  preserves_after R self own #|ds| branches elem args.
Proof.
  intros C. unfold list_rec_plan.
  repeat match goal with
    | |- (match ?v with _ => _ end = _) -> _ => first [is_var v; destruct v | destruct v eqn:?]; try discriminate
  end.
  injection 1 as <- <-.
  lazymatch goal with
  | Rv : rev ?actuals = ?call :: ?rest,
    D : deapp (bbody ?br) = (tRel ?i, ?actuals),
    Ck : _ && list_tail_call _ _ _ ?call = true |- _ =>
    rename D into branch; rename Ck into checked;
    apply (f_equal (@rev term)) in Rv; rewrite rev_invol, rev_cons in Rv;
    subst actuals;
    unfold preserves_after; do 4 eexists; exists i, (rev rest), call
  end.
  apply andb_true_iff in checked as [_ tail].
  destruct (list_tail_call_arguments _ _ _ _ tail) as [u [instance_eq call_eq]].
  exists u. split; [reflexivity|]. split.
  - cbn [map]. unfold app, rel, LeanQuotient.lift0.
    rewrite (map_step _ _ _ _ _ _ _ _ _ _ _ C), !(keep_rel _ _ C). reflexivity.
  - split; [exact branch|]. split; [exact instance_eq|]. split; [exact call_eq|].
    intros hd_value tl_value ih. apply ListElimination.replay_step.
Qed.

(** The definition emitted for the transformed auxiliary, after the
    possible outer fixpoint unfolds and the parameter telescope is peeled,
    computes on arbitrary finite constructor spines. The interpretation on
    the right is the original nil rule and the original cons minor applied
    to its prefix, both subjected to the same closure substitutions. *)
Theorem closed_plan_runs key u self own ds result branches elem ty s args
    fuel inline later d closed body ind br :
  list_rec_plan self own ds result branches elem ty = Some (s, args) ->
  B.dbody d = lambdas ds (app (tConst key u) args) ->
  Kername.eqb self key = false ->
  apart key later ->
  close_ordered fuel inline later (self, d) = IOk closed ->
  list_fold_case body = Some (ind, br) ->
  exists R nilb consb motive step minor prefix call inst exposed,
    let A := R #|ds| elem in
    let base := R #|ds| (bbody nilb) in
    closure_action key fuel inline later self d closed R /\
    compatible key R /\
    branches = [nilb; consb] /\
    deapp (bbody consb) = (tRel minor, prefix ++ [call]) /\
    Instance.eqb inst own = true /\
    deapp call = (tConst self inst, vars (#|ds| - 1) (#|ds| - 1 + 3) ++ [tRel 0]) /\
    exposes (B.rarg d) closed exposed /\
    strip_rec_lambdas #|ds| exposed =
      Some (app (tConst key u) [A; motive; base; step; tRel 0]) /\
    forall us xs,
      runs ind (shared_instance u body) A motive base step (spine ind us A xs)
        (open_rules ind us A base minor (map (R (S (S #|ds|))) prefix) xs).
Proof.
  intros plan generated different away close fold.
  destruct (closed_compatible _ _ _ _ _ _ _ different away close) as (R & action & C & expose).
  destruct (plan_compatible _ _ _ _ _ _ _ _ _ _ _ C plan) as
    (nilb & consb & motive & step & minor & prefix & call & inst &
     branch_eq & actual_eq & deapp_eq & levels & tail & replay).
  exists R, nilb, consb, motive, step, minor, prefix, call, inst, (R 0 (B.dbody d)).
  cbv zeta.
  split; [exact action|]. split; [exact C|].
  split; [exact branch_eq|]. split; [exact deapp_eq|].
  split; [exact levels|]. split; [exact tail|]. split; [exact expose|]. split.
  - rewrite generated, (compatible_lambdas _ _ _ _ _ C), Nat.add_0_r.
    unfold app. now rewrite (map_apps _ _ C), (keep_head _ _ C), actual_eq.
  - intros us xs.
    destruct (list_fold_equations _ _ _ u (R #|ds| elem) motive
      (R #|ds| (bbody nilb)) step fold) as [E N].
    apply ListGuard.run_spine; [exact E|exact N|reflexivity|exact replay].
Qed.

End ListClosure.
