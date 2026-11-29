(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Arith Lia BinPos.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax.
Import ListNotations.

Module TemplateLNClosing.
Import TemplateLN.

(** These two reference-syntax identities are proved locally so the M0 core
    does not depend on conversion-checker correctness or its assumptions. *)
Lemma lift_mkApps n k f args :
  Ast.lift n k (Ast.mkApps f args) =
  Ast.mkApps (Ast.lift n k f) (map (Ast.lift n k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  now rewrite map_app.
Qed.

Lemma subst_mkApps values k f args :
  Ast.subst values k (Ast.mkApps f args) =
  Ast.mkApps (Ast.subst values k f) (map (Ast.subst values k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  rewrite map_app. now rewrite <- AstUtils.mkApps_app.
Qed.

(** Locally closed arguments can move under binders without touching their
    free names. Closing performs exactly the reference de Bruijn lifting. *)
Lemma close_lift t : forall k n rho,
  scoped k t ->
  close_at (k + n) rho t = Ast.lift n k (close_at k rho t).
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros k n rho H;
    cbn [scoped close_at Ast.lift] in *; try reflexivity.
  - assert (Nat.leb k i = false) as small by (apply Nat.leb_gt; lia).
    now rewrite small.
  - assert (Nat.leb k (k + rho fv) = true) as large by (apply Nat.leb_le; lia).
    rewrite large. f_equal. lia.
  - destruct H as [HA HB]. f_equal; [apply IHA; assumption|].
    replace (S (k + n)) with (S k + n) by lia. now apply IHB.
  - destruct H as [HA Hb]. f_equal; [apply IHA; assumption|].
    replace (S (k + n)) with (S k + n) by lia. now apply IHB.
  - destruct H as [Hv [HA Hb]]. f_equal; try (apply IHv; assumption);
      try (apply IHA; assumption).
    replace (S (k + n)) with (S k + n) by lia. now apply IHB.
  - destruct H as [Hf Hargs]. apply fold_scoped_Forall in Hargs. rewrite lift_mkApps. f_equal.
    + now apply IHf.
    + rewrite map_map. apply map_ext_in. intros a present.
      pose proof ((proj1 (Forall_forall _ _) IHargs) a present) as IH.
      apply IH. now apply (proj1 (Forall_forall _ _) Hargs).
  - f_equal. now apply IHc.
Qed.

(** Main M0 substitution identity. The source closing depth reserves the
    binders removed by parallel substitution; values are newest binder first.
    Local closure of values is essential, but free names are allowed. *)
Theorem close_instantiate_at t : forall k values rho,
  Forall locally_closed values ->
  close_at k rho (instantiate_at k values t) =
  Ast.subst (map (close rho) values) k
    (close_at (k + length values) rho t).
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros k values rho Hclosed;
    cbn [instantiate_at close_at Ast.subst]; try reflexivity.
  - destruct (Nat.leb k i) eqn:inside; [|reflexivity].
    rewrite nth_error_map.
    destruct (nth_error values (i - k)) eqn:found; cbn.
    + apply nth_error_In in found as present.
      apply (proj1 (Forall_forall _ _) Hclosed) in present.
      exact (close_lift t 0 k rho present).
    + now rewrite length_map.
  - assert (Nat.leb k (k + length values + rho fv) = true) as large
      by (apply Nat.leb_le; lia).
    rewrite large.
    assert (nth_error (map (close rho) values)
      (k + length values + rho fv - k) = None) as outside.
    { apply nth_error_None. rewrite length_map. lia. }
    rewrite outside, length_map. f_equal. lia.
  - f_equal; [now apply IHA|].
    replace (S (k + length values)) with (S k + length values) by lia.
    now apply IHB.
  - f_equal; [now apply IHA|].
    replace (S (k + length values)) with (S k + length values) by lia.
    now apply IHB.
  - f_equal; try (now apply IHv); try (now apply IHA).
    replace (S (k + length values)) with (S k + length values) by lia.
    now apply IHB.
  - rewrite subst_mkApps. f_equal; [now apply IHf|].
    rewrite !map_map. apply map_ext_in. intros a present.
    pose proof ((proj1 (Forall_forall _ _) IHargs) a present) as IH.
    now apply IH.
  - f_equal. now apply IHc.
Qed.

Corollary close_instantiate_spine body args rho :
  Forall locally_closed args ->
  close rho (instantiate_spine args body) =
  Ast.subst (rev (map (close rho) args)) 0 (close_at (length args) rho body).
Proof.
  intro closed. unfold instantiate_spine, instantiate, close.
  rewrite close_instantiate_at.
  - now rewrite length_rev, map_rev.
  - now apply Forall_rev.
Qed.

(** Single beta and zeta substitution use exactly the reference operation.
    This is a syntactic identity, not yet the typed PCUIC [reaches] theorem. *)
Corollary close_single_substitution body value rho :
  locally_closed value ->
  close rho (instantiate [value] body) =
  Ast.subst [close rho value] 0 (close_at 1 rho body).
Proof.
  intro closed. apply (close_instantiate_at body 0 [value] rho).
  now constructor; [|constructor].
Qed.

Theorem close_abstract t : forall x k rho,
  close_at (S k) rho (abstract_at x k t) = close_at k (extend x rho) t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros x k rho;
    cbn [abstract_at close_at]; try reflexivity.
  - unfold extend. destruct (Pos.eqb x fv); cbn; f_equal; lia.
  - f_equal; [apply IHA|apply IHB].
  - f_equal; [apply IHA|apply IHB].
  - f_equal; [apply IHv|apply IHA|apply IHB].
  - f_equal; [apply IHf|].
    rewrite map_map. apply map_ext_in. intros a present.
    exact ((proj1 (Forall_forall _ _) IHargs) a present x k rho).
  - f_equal. apply IHc.
Qed.

Theorem instantiate_abstract t : forall x k,
  scoped k t -> instantiate_at k [fvar x] (abstract_at x k t) = t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros x k closed;
    cbn [scoped abstract_at instantiate_at] in *; try reflexivity.
  - assert (Nat.leb k i = false) as small by (apply Nat.leb_gt; lia).
    now rewrite small.
  - destruct (Pos.eqb x fv) eqn:same; [|reflexivity].
    apply Pos.eqb_eq in same; subst. cbn [instantiate_at].
    now rewrite Nat.leb_refl, Nat.sub_diag.
  - destruct closed. f_equal; [now apply IHA|now apply IHB].
  - destruct closed. f_equal; [now apply IHA|now apply IHB].
  - destruct closed as [? [? ?]]. f_equal;
      [now apply IHv|now apply IHA|now apply IHB].
  - destruct closed as [Hf Hargs]. apply fold_scoped_Forall in Hargs. f_equal; [now apply IHf|].
    rewrite map_map. transitivity (map (fun a => a) args).
    + apply map_ext_in. intros a present.
      pose proof ((proj1 (Forall_forall _ _) IHargs) a present) as IH.
      apply IH. now apply (proj1 (Forall_forall _ _) Hargs).
    + apply map_id.
  - f_equal. now apply IHc.
Qed.

Lemma instantiate_empty t : forall k, instantiate_at k [] t = t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intro k;
    cbn [instantiate_at]; try reflexivity.
  - destruct (Nat.leb k i); [destruct (i - k); cbn; f_equal; lia|reflexivity].
  - now rewrite IHA, IHB.
  - now rewrite IHA, IHB.
  - now rewrite IHv, IHA, IHB.
  - rewrite IHf. f_equal. transitivity (map (fun a => a) args).
    + apply map_ext_in. intros a present.
      exact ((proj1 (Forall_forall _ _) IHargs) a present k).
    + apply map_id.
  - now rewrite IHc.
Qed.

(** Closing already canonicalizes application spines. This matters because
    the reference beta-spine algorithm applies empty substitution to earlier
    arguments while accumulating a simultaneous substitution. *)
Lemma close_subst_empty t rho : Ast.subst [] 0 (close rho t) = close rho t.
Proof.
  pose proof (close_instantiate_at t 0 [] rho (Forall_nil _)) as same.
  cbn [length map] in same. rewrite instantiate_empty in same.
  now symmetry.
Qed.

Theorem abstract_instantiate_fresh t : forall x k,
  scoped (S k) t -> fresh x t ->
  abstract_at x k (instantiate_at k [fvar x] t) = t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros x k bounded unused;
    cbn [scoped fresh instantiate_at abstract_at] in *; try reflexivity.
  - destruct (Nat.leb k i) eqn:inside; [|reflexivity].
    apply Nat.leb_le in inside. assert (i = k) by lia. subst i.
    rewrite Nat.sub_diag. cbn [nth_error abstract_at]. now rewrite Pos.eqb_refl.
  - assert (Pos.eqb x fv = false) as different by (apply Pos.eqb_neq; assumption).
    now rewrite different.
  - destruct bounded, unused. f_equal; [now apply IHA|now apply IHB].
  - destruct bounded, unused. f_equal; [now apply IHA|now apply IHB].
  - destruct bounded as [? [? ?]], unused as [? [? ?]]. f_equal;
      [now apply IHv|now apply IHA|now apply IHB].
  - destruct bounded as [Hf Hargs], unused as [Uf Uargs].
    apply fold_scoped_Forall in Hargs. apply fold_fresh_Forall in Uargs.
    f_equal; [now apply IHf|].
    rewrite map_map. transitivity (map (fun a => a) args).
    + apply map_ext_in. intros a present.
      apply ((proj1 (Forall_forall _ _) IHargs) a present).
      * exact ((proj1 (Forall_forall _ _) Hargs) a present).
      * exact ((proj1 (Forall_forall _ _) Uargs) a present).
    + apply map_id.
  - f_equal. now apply IHc.
Qed.

(** Entering a binder with a fresh free variable and closing in the extended
    assignment recovers precisely the original body under that binder. *)
Theorem close_open_fresh t x k rho : scoped (S k) t -> fresh x t ->
  close_at k (extend x rho) (instantiate_at k [fvar x] t) = close_at (S k) rho t.
Proof.
  intros bounded unused. rewrite <- close_abstract.
  now rewrite abstract_instantiate_fresh.
Qed.

End TemplateLNClosing.
