(* Distributed under the terms of the MIT license. *)
(** * The kernel rule on recursive arguments, for the block passes

    [on_inductive] demands [ind_rec_args_independent kn mdecl]
    ([onRecArgsIndependent]): no let-in field of a constructor mentions the
    block, and no field mentions the variable of an earlier recursive field.
    The tests are on the computational skeleton ([no_ind_occ],
    [noccur_plain]).

    This file proves the facts the block passes need:
    - [ctx_rec_args_independent_map]: a map of fields that preserves the
      three elementary tests preserves the rule;
    - [rec_args_ok_independent]: the model condition [rec_args_ok], which
      reads annotations too ([noccur_between]), together with block-free
      let-in fields, implies the rule.  The converse does not hold, since
      [noccur_plain] does not inspect annotations;
    - [ctx_rec_args_independent_smash]: expanding the let-in fields
      ([smash_context]) preserves the rule. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICOnFreeVars.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityPlainOccurrence.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SupportedSpec.
Set Default Goal Selector "!".

(** ** Maps of fields *)

Lemma rec_vars_absent_map kn (f : context_decl -> context_decl) :
  (forall d, decl_is_rec_arg kn (f d) = decl_is_rec_arg kn d) ->
  forall (g : context_decl -> context_decl) i Γ d,
  (forall i, decl_noccur_var i (g d) = decl_noccur_var i d) ->
  rec_vars_absent kn i (map f Γ) (g d) = rec_vars_absent kn i Γ d.
Proof.
  intros hf g i Γ d hg. induction Γ as [|e Γ IH] in i |- *; [reflexivity|].
  cbn. rw hf hg IH. reflexivity.
Qed.

Lemma ctx_rec_args_independent_map kn (f : context_decl -> context_decl) :
  (forall d, decl_is_rec_arg kn (f d) = decl_is_rec_arg kn d) ->
  (forall i d, decl_noccur_var i (f d) = decl_noccur_var i d) ->
  (forall d, option_default (no_ind_occ kn) (f d).(decl_body) true =
             option_default (no_ind_occ kn) d.(decl_body) true) ->
  forall Γ, ctx_rec_args_independent kn (map f Γ) = ctx_rec_args_independent kn Γ.
Proof.
  intros h1 h2 h3 Γ. induction Γ as [|d Γ IH]; [reflexivity|].
  cbn. rw h3 (rec_vars_absent_map kn f h1 f 0 Γ d (fun i => h2 i d)) IH. reflexivity.
Qed.

Lemma ctx_rec_args_independent_app_tail kn acc Γ :
  ctx_rec_args_independent kn (acc ++ Γ) -> ctx_rec_args_independent kn Γ.
Proof.
  induction acc as [|a acc IH]; cbn; [easy|]. move/andP => [_ h]. exact (IH h).
Qed.

(** Fields appended outside (before) the others keep the rule when none of
    them is recursive and their let-in bodies are block-free. *)
Definition decl_nonrec (kn : kername) (d : context_decl) : bool :=
  negb (decl_is_rec_arg kn d) && option_default (no_ind_occ kn) d.(decl_body) true.

Lemma rec_vars_absent_nonrec kn Δ d : forallb (decl_nonrec kn) Δ ->
  forall i, rec_vars_absent kn i Δ d.
Proof.
  induction Δ as [|e Δ IH]; cbn; [reflexivity|].
  move/andP => [/andP [he _] h] i. rw (negbTE he) /=. exact (IH h (S i)).
Qed.

Lemma rec_vars_absent_app_nonrec kn Γ Δ d : forallb (decl_nonrec kn) Δ ->
  forall i, rec_vars_absent kn i Γ d -> rec_vars_absent kn i (Γ ++ Δ) d.
Proof.
  intros hΔ. induction Γ as [|e Γ IH]; intros i; cbn.
  - intros _. exact (rec_vars_absent_nonrec kn Δ d hΔ i).
  - move/andP => [h1 h2]. apply/andP; split; [exact h1|exact (IH _ h2)].
Qed.

Lemma ctx_rec_args_independent_app_nonrec kn Γ Δ :
  ctx_rec_args_independent kn Γ -> forallb (decl_nonrec kn) Δ ->
  ctx_rec_args_independent kn (Γ ++ Δ).
Proof.
  intros h hΔ. induction Γ as [|d Γ IH]; cbn.
  - clear h. induction Δ as [|e Δ IH]; cbn; [reflexivity|].
    move/andP: hΔ => [/andP [he hb] hΔ].
    rw hb (rec_vars_absent_nonrec kn Δ e hΔ 0) /=. exact (IH hΔ).
  - cbn in h. move/andP: h => [/andP [h1 h2] h3].
    rw h1 (rec_vars_absent_app_nonrec kn Γ Δ d hΔ 0 h2) /=. exact (IH h3).
Qed.

Lemma test_context_decl_nonrec kn Γ : test_context (no_ind_occ kn) Γ -> forallb (decl_nonrec kn) Γ.
Proof.
  induction Γ as [|d Γ IH]; cbn; [reflexivity|].
  move/andP => [h hd]. rw (IH h) andb_true_r. move: hd.
  rw /test_decl /decl_nonrec /decl_is_rec_arg. destruct (decl_body d); cbn.
  - now move/andP => [-> _].
  - intros ->. reflexivity.
Qed.

Lemma decl_nonrec_firstn kn n Γ : forallb (decl_nonrec kn) Γ -> forallb (decl_nonrec kn) (firstn n Γ).
Proof.
  induction Γ as [|d Γ IH] in n |- *; destruct n; cbn; try reflexivity.
  move/andP => [-> h]. exact (IH _ h).
Qed.

(** ** From the model condition *)

Lemma noccur_plain_zero t : forall k, noccur_plain k 0 t.
Proof.
  induction t using term_forall_list_ind; intros k; cbn; try reflexivity.
  1: { apply/orP. destruct (Nat.ltb_spec n k) as [h|h]; [now left|right; apply Nat.leb_le; lia]. }
  all: try solve [solve_all].
  all: generalize (#|m| + k) as k'; intros k'.
  all: induction X as [|d m' [h1 h2] _ IH]; cbn; [reflexivity|].
  all: unfold test_def at 1; now rw h1 h2 IH.
Qed.

Lemma noccur_between_plain t : forall k n, noccur_between k n t -> noccur_plain k n t.
Proof.
  induction t using term_forall_list_ind; intros k nn; cbn; try easy.
  all: try solve [solve_all].
  - destruct X as (hpars & _ & _ & hret).
    move/andP => [/andP [hp hc] hb].
    move: hp. unfold test_predicate_k. move/andP => [/andP [/andP [/andP [_ hp] _] _] hr].
    rw (IHt _ _ hc) (hret _ _ hr).
    apply/andP; split; [apply/andP; split; [apply/andP; split; [|reflexivity]|reflexivity]|].
    + solve_all.
    + move: hb. unfold test_branches_k, test_branch_k.
      induction X0 as [|x l' [_ hx] _ IH]; cbn; [easy|].
      move/andP => [/andP [_ h] tl]. apply/andP; split; [exact (hx _ _ h)|exact (IH tl)].
  - generalize (#|m| + k) as k'; intros k'.
    induction X as [|d m' [h1 h2] _ IH]; cbn; [easy|].
    move/andP => [hd tl]. unfold test_def in hd. move/andP: hd => [a b].
    apply/andP; split; [|exact (IH tl)]. unfold test_def. now rw (h1 _ _ a) (h2 _ _ b).
  - generalize (#|m| + k) as k'; intros k'.
    induction X as [|d m' [h1 h2] _ IH]; cbn; [easy|].
    move/andP => [hd tl]. unfold test_def in hd. move/andP: hd => [a b].
    apply/andP; split; [|exact (IH tl)]. unfold test_def. now rw (h1 _ _ a) (h2 _ _ b).
Qed.

Lemma rec_args_ok_spec kn T : forall recs, rec_args_ok kn recs T ->
  forall a d, nth_error T a = Some d ->
  (forall r, In r recs -> decl_noccur_var (r + a) d) /\
  (forall a' e, a' < a -> nth_error T a' = Some e -> decl_is_rec_arg kn e ->
    decl_noccur_var (a - S a') d).
Proof.
  induction T as [|t0 T IH]; intros recs h a d ha; [destruct a; discriminate|].
  cbn in h. move/andP: h => [h1 h2].
  change (is_true (rec_args_ok kn
    (if decl_is_rec_arg kn t0 then 0 :: map S recs else map S recs) T)) in h2.
  destruct a as [|a]; cbn in ha.
  - injection ha as ->. split; [|intros; lia]. intros r hr. rw Nat.add_0_r.
    move/forallb_forall: h1 => h1. specialize (h1 r hr). move/andP: h1 => [x y].
    apply/andP; split; [exact (noccur_between_plain _ _ _ x)|].
    destruct (decl_body d); cbn in *; [exact (noccur_between_plain _ _ _ y)|reflexivity].
  - destruct (IH _ h2 a d ha) as [i1 i2]. split.
    + intros r hr. rw -plus_n_Sm. change (S (r + a)) with (S r + a). apply i1.
      destruct (decl_is_rec_arg kn t0); [right|]; now apply in_map.
    + intros a' e lt ha' he. destruct a' as [|a']; cbn in ha'.
      * injection ha' as ->. move: (i1 0). rw he. intros q.
        replace (S a - 1) with (0 + a) by lia. apply q. now left.
      * exact (i2 a' e ltac:(lia) ha' he).
Qed.

(** [rec_args_ok] and block-free let-in fields imply the kernel rule. *)
Lemma rec_args_ok_independent kn Γ :
  rec_args_ok kn [] (List.rev Γ) ->
  forallb (fun d => option_default (no_ind_occ kn) d.(decl_body) true) Γ ->
  ctx_rec_args_independent kn Γ.
Proof.
  intros h hl. apply ctx_rec_args_independent_of_nth. intros p d hp. split.
  - move/forallb_forall: hl => hl. apply (hl d). exact (nth_error_In _ _ hp).
  - apply rec_vars_absent_of_nth. intros j e hj he. cbn.
    rw nth_error_skipn in hj.
    pose proof (nth_error_Some_length hp) as lp. pose proof (nth_error_Some_length hj) as lq.
    destruct (rec_args_ok_spec kn _ _ h (#|Γ| - S p) d) as [_ i2].
    { rw -nth_error_rev; [exact lp|exact hp]. }
    specialize (i2 (#|Γ| - S (S p + j)) e ltac:(lia)).
    rw -nth_error_rev in i2; [exact lq|].
    replace (#|Γ| - S p - S (#|Γ| - S (S p + j))) with j in i2 by lia.
    exact (i2 hj he).
Qed.

(** ** Substituting a let-in field *)

Ltac noccP_cases :=
  intros v; rw /substP /strengthenP /noccP; cbv beta; rw ?Nat.add_1_r;
  repeat match goal with
  | |- context [Nat.ltb ?a ?b] => destruct (Nat.ltb_spec a b)
  | |- context [Nat.leb ?a ?b] => destruct (Nat.leb_spec a b)
  end; cbn; solve [easy | intros; lia].

Lemma noccur_plain_subst_low b K i t :
  i < K -> noccur_plain i 1 t -> noccur_plain i 1 (subst [b] K t).
Proof.
  intros lt h.
  rw (plain_view_noccur _ (noccP i 1) i 1 (fun _ => eq_refl)) plain_view_subst.
  rw (plain_view_noccur _ (noccP i 1) i 1 (fun _ => eq_refl)) in h.
  assert (hb : on_free_vars_terms (noccP 0 0) (map plain_view [b])).
  { cbn. rw -(plain_view_noccur b (noccP 0 0) 0 0 (fun _ => eq_refl)) (noccur_plain_zero b 0).
    reflexivity. }
  eapply on_free_vars_impl; [|exact (on_free_vars_subst_gen _ _ _ K _ hb h)].
  noccP_cases.
Qed.

Lemma noccur_plain_subst_high b K j t :
  noccur_plain (S (K + j)) 1 t -> noccur_plain j 1 b ->
  noccur_plain (K + j) 1 (subst [b] K t).
Proof.
  intros h hb.
  rw (plain_view_noccur _ (noccP (K + j) 1) (K + j) 1 (fun _ => eq_refl)) plain_view_subst.
  rw (plain_view_noccur _ (noccP (S (K + j)) 1) (S (K + j)) 1 (fun _ => eq_refl)) in h.
  assert (hb' : on_free_vars_terms (noccP j 1) (map plain_view [b])).
  { cbn. rw -(plain_view_noccur b (noccP j 1) j 1 (fun _ => eq_refl)) hb. reflexivity. }
  eapply on_free_vars_impl; [|exact (on_free_vars_subst_gen _ _ _ K _ hb' h)].
  noccP_cases.
Qed.

Lemma decl_noccur_var_subst_low b K i a :
  i < K -> decl_noccur_var i a -> decl_noccur_var i (map_decl (subst [b] K) a).
Proof.
  intros lt. destruct a as [na [bd|] ty s]; rw /decl_noccur_var /=.
  - move/andP => [h1 h2]. apply/andP; split; now apply noccur_plain_subst_low.
  - rw !andb_true_r. now apply noccur_plain_subst_low.
Qed.

Lemma decl_noccur_var_subst_high b K j a :
  decl_noccur_var (S (K + j)) a -> noccur_plain j 1 b ->
  decl_noccur_var (K + j) (map_decl (subst [b] K) a).
Proof.
  destruct a as [na [bd|] ty s]; rw /decl_noccur_var /=.
  - move/andP => [h1 h2] hb. apply/andP; split; now apply noccur_plain_subst_high.
  - rw !andb_true_r. intros h hb. now apply noccur_plain_subst_high.
Qed.

Lemma decl_is_rec_arg_subst kn b K a :
  no_ind_occ kn b ->
  decl_is_rec_arg kn (map_decl (subst [b] K) a) = decl_is_rec_arg kn a.
Proof.
  intros hb. destruct a as [na [bd|] ty s]; rw /decl_is_rec_arg /=; [reflexivity|].
  f_equal. destruct (no_ind_occ kn ty) eqn:e.
  - apply (PCUICNestedPositivitySyntax.PCUICPositivityPreservation.no_ind_occ_subst kn ty [b] K); [cbn; now rw hb|exact e].
  - destruct (no_ind_occ kn (subst [b] K ty)) eqn:e'; [|reflexivity].
    apply PCUICNestedPositivitySyntax.PCUICPositivityPreservation.no_ind_occ_subst_rev in e'. congruence.
Qed.

Section Let.
Context (kn : kername) (b : term) (d : context_decl) (eb : d.(decl_body) = Some b).

Lemma rec_vars_absent_let_tail K a : forall Γ0 j,
  rec_vars_absent kn (S (K + j)) Γ0 a -> rec_vars_absent kn j Γ0 d ->
  rec_vars_absent kn (K + j) Γ0 (map_decl (subst [b] K) a).
Proof.
  induction Γ0 as [|e Γ0 IH]; intros j; cbn; [reflexivity|].
  move/andP => [h1 h2] /andP [g1 g2]. apply/andP; split.
  - destruct (decl_is_rec_arg kn e); [|reflexivity].
    apply decl_noccur_var_subst_high; [exact h1|].
    move: g1. rw /decl_noccur_var eb /=. now move/andP => [_ g].
  - specialize (IH (S j)). rw -!plus_n_Sm in IH. exact (IH h2 g2).
Qed.

Lemma rec_vars_absent_let K Γ0 : forall acc i a, i + #|acc| = K ->
  rec_vars_absent kn i (acc ++ d :: Γ0) a -> rec_vars_absent kn 0 Γ0 d -> no_ind_occ kn b ->
  rec_vars_absent kn i (subst_context [b] 0 acc ++ Γ0) (map_decl (subst [b] K) a).
Proof.
  induction acc as [|a' acc IH]; intros i a hK.
  - cbn. cbn in hK. rw Nat.add_0_r in hK. subst i.
    move/andP => [_ h2] hd hb.
    pose proof (rec_vars_absent_let_tail K a Γ0 0) as t. rw Nat.add_0_r in t.
    exact (t h2 hd).
  - rw subst_context_snoc /=. move/andP => [h1 h2] hd hb. apply/andP; split.
    + rw (decl_is_rec_arg_subst kn b _ a' hb).
      destruct (decl_is_rec_arg kn a'); [|reflexivity].
      apply decl_noccur_var_subst_low; [cbn in hK; lia|exact h1].
    + apply IH; [cbn in hK; lia|exact h2|exact hd|exact hb].
Qed.

Lemma ctx_rec_args_independent_let Γ0 : forall acc,
  ctx_rec_args_independent kn (acc ++ d :: Γ0) ->
  ctx_rec_args_independent kn (subst_context [b] 0 acc ++ Γ0).
Proof.
  induction acc as [|a' acc IH].
  - cbn. move/andP => [_ h]. exact h.
  - intros h. pose proof (ctx_rec_args_independent_app_tail kn (a' :: acc) _ h) as hd.
    cbn in hd. move/andP: hd => [/andP [hb hd] _]. rw eb /= in hb.
    move: h. rw subst_context_snoc /=. move/andP => [/andP [h1 h2] h3].
    apply/andP; split; [apply/andP; split|exact (IH h3)].
    + destruct a' as [na [bd|] ty s]; cbn in *; [|reflexivity].
      apply PCUICNestedPositivitySyntax.PCUICPositivityPreservation.no_ind_occ_subst; [cbn; now rw hb|exact h1].
    + rw Nat.add_0_r. exact (rec_vars_absent_let #|acc| Γ0 acc 0 a' eq_refl h2 hd hb).
Qed.

End Let.

(** Expanding the let-in fields preserves the kernel rule. *)
Lemma ctx_rec_args_independent_smash_acc kn : forall Γ acc,
  ctx_rec_args_independent kn (acc ++ Γ) ->
  ctx_rec_args_independent kn (smash_context acc Γ).
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; intros acc; cbn.
  - now rw app_nil_r.
  - intros h. apply IH. exact (ctx_rec_args_independent_let kn b
      {| decl_name := na; decl_body := Some b; decl_type := ty; decl_sort := s |} eq_refl Γ acc h).
  - intros h. apply IH. rw -app_assoc. exact h.
Qed.

Lemma ctx_rec_args_independent_smash kn Γ :
  ctx_rec_args_independent kn Γ -> ctx_rec_args_independent kn (smash_context [] Γ).
Proof. exact (ctx_rec_args_independent_smash_acc kn Γ []). Qed.
