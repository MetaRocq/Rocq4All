(* Distributed under the terms of the MIT license. *)
(** * The kernel rule on recursive arguments, for the block passes

    [on_inductive] demands [ind_rec_args_independent kn mdecl]
    ([onRecArgsIndependent]): no let-in field of a constructor mentions the
    block, and no field mentions the variable of an earlier recursive field.
    The tests are [no_ind_occ] and [noccur_plain_idx]: the computational
    skeleton, the indices of a match and the expansion of a string literal.

    This file proves the facts the block passes need:
    - [ctx_rec_args_independent_map]: a map of fields that preserves the
      three elementary tests preserves the rule;
    - [rec_args_ok_independent]: the model condition [rec_args_ok], which
      reads annotations too ([noccur_between]), together with block-free
      let-in fields, implies the rule.  The converse does not hold, since
      [noccur_plain_idx] does not inspect the other annotations;
    - [ctx_rec_args_independent_smash]: expanding the let-in fields
      ([smash_context]) preserves the rule. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICOnFreeVars.
From MetaRocq.PCUIC Require Import PCUICAnnotationSkeleton.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityPlainOccurrence.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SupportedSpec.
From MetaRocq.SetModel Require SupportedTyped.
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

Lemma noccur_plain_idx_zero t : forall k, noccur_plain_idx k 0 t.
Proof.
  induction t using term_forall_list_ind; intros k; cbn; try reflexivity.
  1: { apply/orP. destruct (Nat.ltb_spec n k) as [h|h]; [now left|right; apply Nat.leb_le; lia]. }
  all: try solve [solve_all].
  all: generalize (#|m| + k) as k'; intros k'.
  all: induction X as [|d m' [h1 h2] _ IH]; cbn; [reflexivity|].
  all: unfold test_def at 1; now rw h1 h2 IH.
Qed.

(** [plain_view], keeping the two annotations [noccur_plain_idx] inspects:
    the indices of a match and the expansion of a string literal. *)
Fixpoint idx_view (t : term) : term :=
  match t with
  | tRel n => tRel n
  | tVar n => tVar n
  | tEvar n args => tEvar n (map idx_view args)
  | tSort s => tSort s
  | tProd na _ _ A B => tProd na Sort.type0 Sort.type0 (idx_view A) (idx_view B)
  | tLambda na _ _ A _ b => tLambda na Sort.type0 Sort.type0 (idx_view A) (tSort Sort.type0) (idx_view b)
  | tLetIn na _ b A t _ => tLetIn na Sort.type0 (idx_view b) (idx_view A) (idx_view t) (tSort Sort.type0)
  | tApp _ _ _ _ _ f a => tApp {| binder_name := nAnon; binder_relevance := Relevant |} Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (idx_view f) (idx_view a)
  | tConst c u => tConst c u
  | tInd ind u args => tInd ind u (map idx_view args)
  | tConstruct ind k u args => tConstruct ind k u (map idx_view args)
  | tCase ci p c brs => tCase ci
      {| puinst := p.(puinst); psort := Sort.type0;
         pparams := map idx_view p.(pparams); pindices := map idx_view p.(pindices);
         pcontext := erased_context p.(pcontext); preturn := idx_view p.(preturn) |}
      (idx_view c)
      (map (fun b => {| bcontext := erased_context b.(bcontext); bbody := idx_view b.(bbody) |}) brs)
  | tProj p _ _ _ c => tProj p Instance.empty [] Sort.type0 (idx_view c)
  | tUp _ _ A => idx_view A
  | tUpA _ _ f => idx_view f
  | tFix ds i => tFix (map (map_def_su (fun _ => Sort.type0) idx_view idx_view) ds) i
  | tCoFix ds i => tCoFix (map (map_def_su (fun _ => Sort.type0) idx_view idx_view) ds) i
  | tPrim p => tPrim (map_prim idx_view p)
  | tNat ind value => tNat ind value
  | tStr n p e => tStr n p (idx_view e)
  end.

Lemma idx_view_noccur t : forall P k n, P ≐1 noccP k n ->
  noccur_plain_idx k n t = on_free_vars P (idx_view t).
Proof.
  induction t using term_forall_list_ind; intros P k nn e; cbn.
  all: try reflexivity.
  1: now rw (e n) /noccP.
  all: try solve [rw forallb_map; eapply All_forallb_eq_forallb; [exact X|]; intros x ih; now apply ih].
  - rw (IHt1 P k nn e) (IHt2 (shiftnP 1 P) (S k) nn (noccP_shift 1 P k nn e)). reflexivity.
  - rw (IHt1 P k nn e) (IHt3 (shiftnP 1 P) (S k) nn (noccP_shift 1 P k nn e)). reflexivity.
  - rw (IHt1 P k nn e) (IHt2 P k nn e) (IHt3 (shiftnP 1 P) (S k) nn (noccP_shift 1 P k nn e)). cbn.
    destruct (on_free_vars P (idx_view t1)), (on_free_vars P (idx_view t2)),
      (on_free_vars (shiftnP 1 P) (idx_view t3)); reflexivity.
  - rw (IHt3 P k nn e) (IHt4 P k nn e). reflexivity.
  - destruct X as (hpars & hinds & _ & hret).
    rw erased_context_length erased_context_test (IHt P k nn e)
      (hret (shiftnP (List.length (pcontext p)) P) (List.length (pcontext p) + k)%nat nn (noccP_shift _ P k nn e)).
    assert (pe : forallb (noccur_plain_idx k nn) (pparams p) = forallb (on_free_vars P) (map idx_view (pparams p)))
      by (rw forallb_map; eapply All_forallb_eq_forallb; [exact hpars|]; intros x ih; now apply ih).
    assert (ie : forallb (noccur_plain_idx k nn) (pindices p) = forallb (on_free_vars P) (map idx_view (pindices p)))
      by (rw forallb_map; eapply All_forallb_eq_forallb; [exact hinds|]; intros x ih; now apply ih).
    assert (be : forallb (fun b : branch term => noccur_plain_idx (#|bcontext b| + k) nn (bbody b)) l =
      forallb (fun br : branch term => test_context_k (fun k0 : nat => on_free_vars (closedP k0 xpredT))
        #|map idx_view (pparams p)| (bcontext br) && on_free_vars (shiftnP #|bcontext br| P) (bbody br))
        (map (fun b : branch term => {| bcontext := erased_context (bcontext b); bbody := idx_view (bbody b) |}) l)).
    { rw forallb_map. eapply All_forallb_eq_forallb; [exact X0|]. intros x [_ ih]. cbn.
      rw erased_context_test erased_context_length. now apply ih, noccP_shift. }
    rw pe ie be. destruct (forallb _ (map idx_view (pparams p))), (forallb _ (map idx_view (pindices p))),
      (on_free_vars (shiftnP _ P) _), (on_free_vars P (idx_view t)), (forallb _ (map _ l)); reflexivity.
  - now apply IHt.
  - rw forallb_map length_map. eapply All_forallb_eq_forallb; [exact X|].
    intros [? ? ? ? ?] [ih1 ih2]; cbn in *. unfold test_def; cbn.
    rw (ih1 P k nn e) (ih2 _ _ nn (noccP_shift _ P k nn e)). reflexivity.
  - rw forallb_map length_map. eapply All_forallb_eq_forallb; [exact X|].
    intros [? ? ? ? ?] [ih1 ih2]; cbn in *. unfold test_def; cbn.
    rw (ih1 P k nn e) (ih2 _ _ nn (noccP_shift _ P k nn e)). reflexivity.
  - destruct p as [? []]; cbn in *; try reflexivity; intuition auto.
    rw (a0 P k nn e) (a1 P k nn e) forallb_map. f_equal. f_equal.
    eapply All_forallb_eq_forallb; [exact b0|]. intros y ih. now apply ih.
  - cbn. now apply IHt.
  - now apply IHt2.
  - now apply IHt.
Qed.

Lemma idx_view_lift t n k :
  idx_view (lift n k t) = lift n k (idx_view t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Lemma idx_view_subst t σ k :
  idx_view (subst σ k t) = subst (map idx_view σ) k (idx_view t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; try (repeat progress (f_equal; solve_all)).
  destruct (Nat.leb k n); cbn; [|reflexivity].
  rw nth_error_map. destruct (nth_error σ (n - k)); cbn; [now rw idx_view_lift|reflexivity].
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
    apply/andP; split; [exact (SupportedTyped.noccur_between_plain_idx _ _ _ x)|].
    destruct (decl_body d); cbn in *; [exact (SupportedTyped.noccur_between_plain_idx _ _ _ y)|reflexivity].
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

Lemma noccur_plain_idx_subst_low b K i t :
  i < K -> noccur_plain_idx i 1 t -> noccur_plain_idx i 1 (subst [b] K t).
Proof.
  intros lt h.
  rw (idx_view_noccur _ (noccP i 1) i 1 (fun _ => eq_refl)) idx_view_subst.
  rw (idx_view_noccur _ (noccP i 1) i 1 (fun _ => eq_refl)) in h.
  assert (hb : on_free_vars_terms (noccP 0 0) (map idx_view [b])).
  { cbn. rw -(idx_view_noccur b (noccP 0 0) 0 0 (fun _ => eq_refl)) (noccur_plain_idx_zero b 0).
    reflexivity. }
  eapply on_free_vars_impl; [|exact (on_free_vars_subst_gen _ _ _ K _ hb h)].
  noccP_cases.
Qed.

Lemma noccur_plain_idx_subst_high b K j t :
  noccur_plain_idx (S (K + j)) 1 t -> noccur_plain_idx j 1 b ->
  noccur_plain_idx (K + j) 1 (subst [b] K t).
Proof.
  intros h hb.
  rw (idx_view_noccur _ (noccP (K + j) 1) (K + j) 1 (fun _ => eq_refl)) idx_view_subst.
  rw (idx_view_noccur _ (noccP (S (K + j)) 1) (S (K + j)) 1 (fun _ => eq_refl)) in h.
  assert (hb' : on_free_vars_terms (noccP j 1) (map idx_view [b])).
  { cbn. rw -(idx_view_noccur b (noccP j 1) j 1 (fun _ => eq_refl)) hb. reflexivity. }
  eapply on_free_vars_impl; [|exact (on_free_vars_subst_gen _ _ _ K _ hb' h)].
  noccP_cases.
Qed.

Lemma decl_noccur_var_subst_low b K i a :
  i < K -> decl_noccur_var i a -> decl_noccur_var i (map_decl (subst [b] K) a).
Proof.
  intros lt. destruct a as [na [bd|] ty s]; rw /decl_noccur_var /=.
  - move/andP => [h1 h2]. apply/andP; split; now apply noccur_plain_idx_subst_low.
  - rw !andb_true_r. now apply noccur_plain_idx_subst_low.
Qed.

Lemma decl_noccur_var_subst_high b K j a :
  decl_noccur_var (S (K + j)) a -> noccur_plain_idx j 1 b ->
  decl_noccur_var (K + j) (map_decl (subst [b] K) a).
Proof.
  destruct a as [na [bd|] ty s]; rw /decl_noccur_var /=.
  - move/andP => [h1 h2] hb. apply/andP; split; now apply noccur_plain_idx_subst_high.
  - rw !andb_true_r. intros h hb. now apply noccur_plain_idx_subst_high.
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
