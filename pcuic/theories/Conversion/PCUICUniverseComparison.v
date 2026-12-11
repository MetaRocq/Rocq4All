(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICEquality
  PCUICUnivSubst PCUICLiftSubst PCUICUnivSubstitutionConv.

(** Pointwise equal universe instances give syntactically equal instantiated
    terms. Cached case and branch contexts are schemas and remain unchanged. *)
Lemma eq_term_subst_instance {cf : checker_flags} φ (t : term) u u' :
  cmp_universe_instance (compare_universe φ Conv) u u' ->
  eq_term empty_global_env φ (subst_instance u t) (subst_instance u' t).
Proof.
  intro instances.
  assert (sorts : forall s, compare_sort φ Conv
    (subst_instance_sort u s) (subst_instance_sort u' s)).
  { intro s. now apply compare_sort_instances_agree. }
  assert (universes : forall v, cmp_universe_instance (compare_universe φ Conv)
    (subst_instance_instance u v) (subst_instance_instance u' v)).
  { intro v. eapply subst_equal_inst_inst; [typeclasses eauto|exact instances]. }
  change (eq_term_upto_univ_napp empty_global_env (compare_universe φ)
    (compare_sort φ) Conv 0 (subst_instance u t) (subst_instance u' t)).
  generalize 0 as napp.
  induction t using term_forall_list_ind; intro napp; cbn.
  all: try constructor; eauto.
  all: try reflexivity.
  all: try solve [eapply All2_map; eapply All_All2; eauto].
  - unfold cmp_global_instance_gen. cbn. exact (universes u0).
  - unfold cmp_global_instance_gen. cbn. exact (universes u0).
  - destruct X as [parameters [indices [context result]]].
    unfold eq_predicate. cbn. repeat split; eauto; try reflexivity; try apply sorts; try apply universes.
    + apply All2_map. eapply All_All2; eauto.
    + apply All2_map. eapply All_All2; eauto.
  - unfold eq_branches, eq_branch. eapply All2_map.
    eapply All_All2; [exact X0|]. intros br [context body]. cbn.
    split; [reflexivity|apply body].
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All_All2; [exact X|]. intros def [ty body]. cbn.
    repeat split; eauto; try reflexivity; apply sorts.
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All_All2; [exact X|]. intros def [ty body]. cbn.
    repeat split; eauto; try reflexivity; apply sorts.
  - destruct p as [? []]; cbn in *; constructor; cbn in *; intuition eauto.
    + now apply eq_universe_instances_agree.
    + apply All2_map. eapply All_All2; eauto.
Qed.

(** Lifting preserves syntactic comparison, including cached binder depths. *)
Lemma eq_term_lift {cf : checker_flags} φ n k napp (t t' : term) :
  eq_term_upto_univ_napp empty_global_env (compare_universe φ) (compare_sort φ) Conv napp t t' ->
  eq_term_upto_univ_napp empty_global_env (compare_universe φ) (compare_sort φ) Conv napp
    (lift n k t) (lift n k t').
Proof.
  induction t in t', k, napp |- * using term_forall_list_ind;
    intro compared; inversion compared; subst; cbn; constructor; eauto.
  all: try solve [eapply All2_map; eapply All2_impl'; [eassumption|];
    eapply All_impl; [eassumption|]; eauto].
  all: try solve [rw length_map; assumption].
  - destruct X as [parameters [indices [context result]]].
    destruct X1 as [pars [inds [sorts [instances [contexts returns]]]]].
    unfold eq_predicate. cbn. repeat split; eauto.
    + eapply All2_map. eapply All2_impl'; [exact pars|].
      eapply All_impl; [exact parameters|]. eauto.
    + eapply All2_map. eapply All2_impl'; [exact inds|].
      eapply All_impl; [exact indices|]. eauto.
    + rw (All2_length contexts). now apply result.
  - unfold eq_branches, eq_branch. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X0|].
    intros br [context body] br' [contexts bodies]. cbn.
    split; [exact contexts|]. rw (All2_length contexts). now apply body.
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X|].
    intros def [ty body] def' [types [bodies [rargs [names sorts]]]]. cbn.
    repeat split; eauto. rw (All2_length X0). now apply body.
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X|].
    intros def [ty body] def' [types [bodies [rargs [names sorts]]]]. cbn.
    repeat split; eauto. rw (All2_length X0). now apply body.
  - depelim X0; cbn in X; constructor; cbn in *; intuition eauto.
    eapply All2_map. eapply All2_impl'; [eassumption|].
    eapply All_impl; [eassumption|]. eauto.
Qed.

(** Parallel substitution preserves syntactic comparison when its values are
    compared pairwise. This includes the zeta types threaded by lambda folds. *)
Lemma eq_term_subst {cf : checker_flags} φ (values values' : list term) k napp t t' :
  All2 (eq_term empty_global_env φ) values values' ->
  eq_term_upto_univ_napp empty_global_env (compare_universe φ) (compare_sort φ) Conv napp t t' ->
  eq_term_upto_univ_napp empty_global_env (compare_universe φ) (compare_sort φ) Conv napp
    (subst values k t) (subst values' k t').
Proof.
  intros substitutions.
  induction t in t', k, napp |- * using term_forall_list_ind;
    intro compared; inversion compared; subst; cbn.
  1: { destruct (Nat.leb k n); [|constructor].
    destruct (nth_error values (n - k)) as [value|] eqn:found.
    + destruct (All2_nth_error_Some (n - k) value substitutions found) as [value' [found' compared']].
      rw found'. apply eq_term_lift.
      eapply eq_term_upto_univ_empty_impl; try exact compared';
        intros x y same; exact same.
    + assert (found' : nth_error values' (n - k) = None).
      { apply nth_error_None. apply nth_error_None in found.
        now rw -(All2_length substitutions). }
      rw found' (All2_length substitutions). constructor. }
  all: constructor; eauto.
  all: try solve [eapply All2_map; eapply All2_impl'; [eassumption|];
    eapply All_impl; [eassumption|]; eauto].
  all: try solve [rw length_map; assumption].
  - destruct X as [parameters [indices [context result]]].
    destruct X1 as [pars [inds [sorts [instances [contexts returns]]]]].
    unfold eq_predicate. cbn. repeat split; eauto.
    + eapply All2_map. eapply All2_impl'; [exact pars|].
      eapply All_impl; [exact parameters|]. eauto.
    + eapply All2_map. eapply All2_impl'; [exact inds|].
      eapply All_impl; [exact indices|]. eauto.
    + rw (All2_length contexts). now apply result.
  - unfold eq_branches, eq_branch. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X0|].
    intros br [context body] br' [contexts bodies]. cbn.
    split; [exact contexts|]. rw (All2_length contexts). now apply body.
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X|].
    intros def [ty body] def' [types [bodies [rargs [names sorts]]]]. cbn.
    repeat split; eauto. rw (All2_length X0). now apply body.
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X|].
    intros def [ty body] def' [types [bodies [rargs [names sorts]]]]. cbn.
    repeat split; eauto. rw (All2_length X0). now apply body.
  - depelim X0; cbn in X; constructor; cbn in *; intuition eauto.
    eapply All2_map. eapply All2_impl'; [eassumption|].
    eapply All_impl; [eassumption|]. eauto.
Qed.

(** Unlike declaration comparison at a fixed recorded sort, this raw relation
    allows universe-equivalent sort annotations in a generated telescope. *)
Definition eq_decl_upto_universes {cf : checker_flags} φ
    (decl decl' : context_decl) : Type :=
  eq_binder_annot decl.(decl_name) decl'.(decl_name) ×
  compare_sort φ Conv decl.(decl_sort) decl'.(decl_sort) ×
  rel_option (eq_term empty_global_env φ) decl.(decl_body) decl'.(decl_body) ×
  eq_term empty_global_env φ decl.(decl_type) decl'.(decl_type).

(** Product sort annotations follow comparison of their domain and codomain. *)
Lemma eq_sort_product {cf : checker_flags} φ sA sA' sB sB' :
  compare_sort φ Conv sA sA' -> compare_sort φ Conv sB sB' ->
  compare_sort φ Conv (Sort.sort_of_product sA sB) (Sort.sort_of_product sA' sB').
Proof.
  intros domains codomains. apply leq_sort_antisym; apply leq_sort_product_mon;
    apply eq_leq_sort; auto; now symmetry.
Qed.

(** Abstracting universe-equivalent declarations preserves comparison of the
    body and of its threaded type, including zeta substitution at let binders. *)
(** Universe substitution preserves each declaration's shape while comparing
    its instantiated body, type, and recorded sort. *)
(** Matching telescope lengths give the same lifting cutoff at each binder. *)
