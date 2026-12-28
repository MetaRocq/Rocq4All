(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICSigmaCalculus
     PCUICFixObligation PCUICGuardObligations.
Local Open Scope sigma_scope.

(** * The syntactic depth of a definition

    [matched_depth b T] counts the leading abstractions of the body [b]
    that face a product of the type [T] (read through lifts): the largest
    depth whose shape test [dom_shape] succeeds.  A guard whose
    [guard_depth] is this count satisfies the shape law by construction,
    and the count is stable under renaming, universe instantiation and
    raising.  Under instantiation it is stable when the abstractions of the
    body run out before the products of the type do, which is what the
    lemma [matched_depth_inst] asks. *)

Fixpoint matched_depth (b T : term) {struct b} : nat :=
  match b with
  | tLambda _ _ _ _ _ b' =>
    match head_prod T with
    | Some B => S (matched_depth b' B)
    | None => 0
    end
  | _ => 0
  end.

Definition def_depth (d : def sort term) : nat := matched_depth d.(dbody) d.(dtype).

Lemma dom_shape_matched b : forall T, dom_shape (matched_depth b T) b T.
Proof.
  induction b; intro T; cbn; try reflexivity.
  destruct (head_prod T) as [B|] eqn:e; cbn; [|reflexivity].
  rewrite e. apply IHb3.
Qed.

Lemma matched_depth_ge n : forall b T, dom_shape n b T -> n <= matched_depth b T.
Proof.
  induction n as [|n ih]; intros b T h; [lia|].
  cbn in h. destruct (head_prod T) as [B|] eqn:e; [|discriminate].
  destruct b; try discriminate. cbn. rewrite e.
  apply le_n_S. now apply ih.
Qed.

Lemma head_prod_inst T : forall σ B, head_prod T = Some B ->
  ∑ σ', head_prod T.[σ] = Some B.[σ'].
Proof.
  induction T; intros σ B h; cbn in h; try discriminate.
  - cbn. now apply IHT.
  - injection h as <-. cbn. eexists. reflexivity.
Qed.

Lemma dom_shape_inst n : forall b T σ τ, dom_shape n b T -> dom_shape n b.[τ] T.[σ].
Proof.
  induction n as [|n ih]; intros b T σ τ h; [reflexivity|].
  cbn in h. destruct (head_prod T) as [B|] eqn:e; [|discriminate].
  destruct b; try discriminate.
  destruct (head_prod_inst T σ B e) as [σ' e'].
  cbn. rewrite e'. now apply ih.
Qed.

Lemma head_prod_rename T : forall f, 
  head_prod (rename f T) = option_map (rename (shiftn 1 f)) (head_prod T).
Proof.
  induction T; intro f; cbn; try reflexivity.
  apply IHT.
Qed.

Lemma matched_depth_rename b : forall T f g,
  matched_depth (rename g b) (rename f T) = matched_depth b T.
Proof.
  induction b; intros T f g; cbn; try reflexivity.
  rewrite head_prod_rename. destruct (head_prod T); cbn; [|reflexivity].
  f_equal. apply IHb3.
Qed.

Lemma head_prod_si T u :
  head_prod (subst_instance u T) = option_map (subst_instance u) (head_prod T).
Proof.
  induction T; cbn; try reflexivity.
  apply IHT.
Qed.

Lemma matched_depth_si u b : forall T,
  matched_depth (subst_instance u b) (subst_instance u T) = matched_depth b T.
Proof.
  induction b; intros T; cbn; try reflexivity.
  rewrite head_prod_si. destruct (head_prod T); cbn; [|reflexivity].
  f_equal. apply IHb3.
Qed.

(** The laws of [def_depth] that hold for every block. *)
Lemma def_depth_rename mfix f : map def_depth (rename_mfix mfix f) = map def_depth mfix.
Proof.
  unfold rename_mfix. rewrite map_map. apply map_ext. intro d.
  unfold def_depth. cbn. apply matched_depth_rename.
Qed.

Lemma def_depth_si mfix u : map def_depth (subst_instance_mfix mfix u) = map def_depth mfix.
Proof.
  unfold subst_instance_mfix. rewrite map_map. apply map_ext. intro d.
  unfold def_depth. cbn. apply matched_depth_si.
Qed.

Lemma def_depth_raise mfix mfix' : raised_mfix mfix mfix' -> map def_depth mfix' = map def_depth mfix.
Proof.
  induction 1 as [|d d' l l' h _ ih]; cbn; [reflexivity|]. f_equal; [|exact ih].
  destruct h as [->|[s ->]]; [reflexivity|].
  unfold def_depth, up_def. cbn. destruct (dbody d); reflexivity.
Qed.

Lemma def_depth_shape mfix :
  forallb (fun d => dom_shape (def_depth d) d.(dbody) d.(dtype)) mfix.
Proof.
  induction mfix as [|d l ih]; cbn; [reflexivity|].
  apply andb_true_intro. split; [apply dom_shape_matched|exact ih].
Qed.

(** Instantiation, for a definition whose depth is [n] and whose
    instantiated body has no more than [n] leading abstractions. *)
Lemma def_depth_inst_at n b T σ τ :
  dom_shape n b T -> matched_depth b T <= n -> matched_depth b.[τ] T.[σ] <= n ->
  matched_depth b.[τ] T.[σ] = matched_depth b T.
Proof.
  intros h l l'. pose proof (matched_depth_ge n _ _ h).
  pose proof (matched_depth_ge n _ _ (dom_shape_inst n b T σ τ h)). lia.
Qed.
