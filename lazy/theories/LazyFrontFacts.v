(* Distributed under the terms of the MIT license. *)
(** * LazyFrontFacts.v — the front end's facts (WP-D2)

    il2's [TransFront.front_ok] (C44 F1, [TransFront.v:24-52]) for the
    restated front end [LazyFront.lazy_front], here [front_facts]: the
    facts about a program [P] the front end built that follow from the
    builder alone, proved once ([lazy_front_facts]).  The interface the
    engine's proofs consume ([front_ok], the WP-D1 review's packaging) is
    [LazyFrontOk.v], built from these fields.

    The leaves the tables cover are the MEMBERS of the table lists
    ([tbl_mem (lp_lists P)]: an atom of [l_atoms], a constructor of
    [l_ctors], ...; never [Lbad]).  The front end makes every leaf of the
    goal a member, and every leaf of the δ body of a member atom
    ([fo_mem_goal], [fo_mem_body]); on members the tables invert
    ([fo_inv], D3's [leaf_inv]) and the readings are the declared ones
    ([fo_ctor], [fo_proj]).  This is the predicate [L] of D1's
    [front_hyps] and the [LIs] of D3's [il_to_tterm_trans].

    Then: [LazyFrontTotal.v] (the front end answers on good input),
    [LazyFrontEnv.v] (good input from syntactic conditions on the goal and
    the environment), [LazyFrontOk.v] (the packaged interface). *)

From Stdlib Require Import List Arith Lia PArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Lazy Require Import EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront LazyReadbackTrans LazyAstLemmas.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. The equality tests reflect equality *)

Lemma eqb_iff {A} {R : ReflectEq A} (x y : A) : eqb x y = true <-> x = y.
Proof. destruct (eqb_spec x y) as [e|ne]; split; intro h; first [reflexivity|assumption|discriminate|contradiction]. Qed.

Lemma eqb_relevance_iff r r' : eqb_relevance r r' = true <-> r = r'.
Proof. destruct r, r'; cbn; split; intro; congruence. Qed.

Lemma eqb_name_iff n n' : eqb_name n n' = true <-> n = n'.
Proof.
  destruct n as [|i], n' as [|i']; cbn; try (split; intro; congruence).
  rewrite eqb_iff. split; congruence.
Qed.

Lemma eqb_aname_iff a a' : eqb_aname a a' = true <-> a = a'.
Proof.
  destruct a as [n r], a' as [n' r']. unfold eqb_aname; cbn.
  rewrite andb_true_iff, eqb_name_iff, eqb_relevance_iff. split; [intros [-> ->]; reflexivity|intro e; injection e; auto].
Qed.

Lemma eqb_meta_iff m m' : eqb_meta m m' = true <-> m = m'.
Proof.
  induction m as [|[na r] m IH] in m' |- *; destruct m' as [|[na' r'] m']; cbn; try (split; intro; congruence).
  rewrite !andb_true_iff, eqb_aname_iff, Nat.eqb_eq, IH. split; [intros [[-> ->] ->]; reflexivity|].
  intro e; injection e; auto.
Qed.

Lemma string_eqb_iff (x y : ident) : String.eqb x y = true <-> x = y.
Proof.
  rewrite String.eqb_compare. pose proof (StringOT.compare_eq x y) as H.
  change (StringOT.compare x y) with (String.compare x y) in H.
  destruct (String.compare x y); split; intros E; try discriminate; try reflexivity; try (apply H; reflexivity).
  all: apply H in E; discriminate.
Qed.

Lemma eqb_dirpath_iff d d' : eqb_dirpath d d' = true <-> d = d'.
Proof.
  induction d as [|x d IH] in d' |- *; destruct d' as [|y d']; cbn; try (split; intro; congruence).
  rewrite andb_true_iff, string_eqb_iff, IH. split; [intros [-> ->]; reflexivity|intro e; injection e; auto].
Qed.

Lemma eqb_modpath_iff mp mp' : eqb_modpath mp mp' = true <-> mp = mp'.
Proof.
  induction mp as [dp|dp id k|mp IH id] in mp' |- *; destruct mp' as [dp'|dp' id' k'|mp' id']; cbn;
    try (split; intro; congruence).
  - rewrite eqb_dirpath_iff. split; congruence.
  - rewrite !andb_true_iff, string_eqb_iff, Nat.eqb_eq, eqb_dirpath_iff.
    split; [intros [[-> ->] ->]; reflexivity|intro e; injection e; auto].
  - rewrite andb_true_iff, string_eqb_iff, IH. split; [intros [-> ->]; reflexivity|intro e; injection e; auto].
Qed.

Lemma eqb_kn_iff kn kn' : eqb_kn kn kn' = true <-> kn = kn'.
Proof.
  destruct kn as [mp id], kn' as [mp' id']. unfold eqb_kn; cbn.
  rewrite andb_true_iff, string_eqb_iff, eqb_modpath_iff. split; [intros [-> ->]; reflexivity|intro e; injection e; auto].
Qed.

Lemma eqb_ind_iff i i' : eqb_ind i i' = true <-> i = i'.
Proof.
  destruct i as [m k], i' as [m' k']. unfold eqb_ind; cbn.
  rewrite andb_true_iff, Nat.eqb_eq, eqb_kn_iff. split; [intros [-> ->]; reflexivity|intro e; injection e; auto].
Qed.

Lemma eqb_latom_iff a b : eqb_latom a b = true <-> a = b.
Proof.
  destruct a, b; cbn; try (split; intro; congruence).
  - rewrite Nat.eqb_eq. split; congruence.
  - rewrite eqb_iff. split; congruence.
  - rewrite andb_true_iff, eqb_kn_iff, eqb_iff. split; [intros [-> ->]; reflexivity|intro e; injection e; auto].
  - rewrite andb_true_iff, eqb_ind_iff, eqb_iff. split; [intros [-> ->]; reflexivity|intro e; injection e; auto].
  - rewrite andb_true_iff, Nat.eqb_eq, eqb_meta_iff. split; [intros [-> ->]; reflexivity|intro e; injection e; auto].
Qed.

Lemma eq_ctor_iff x y : eq_ctor x y = true <-> x = y.
Proof.
  destruct x as [[i k] u], y as [[i' k'] u']. cbn. rewrite !andb_true_iff, eqb_ind_iff, eqb_iff, Nat.eqb_eq.
  split; [intros [[-> ->] ->]; reflexivity|intro e; injection e; auto].
Qed.

Lemma eq_ind_iff x y : eq_ind x y = true <-> x = y.
Proof.
  destruct x as [i b], y as [i' b']. unfold eq_ind; cbn. rewrite andb_true_iff, eqb_ind_iff, Bool.eqb_true_iff.
  split; [intros [-> ->]; reflexivity|intro e; injection e; auto].
Qed.

Lemma eq_onat_iff o o' : eq_onat o o' = true <-> o = o'.
Proof. destruct o, o'; cbn; try (split; intro; congruence). rewrite Nat.eqb_eq. split; congruence. Qed.

Lemma eq_inst_iff x y : eq_inst x y = true <-> x = y.
Proof.
  destruct x as [u o], y as [u' o']. unfold eq_inst; cbn. rewrite andb_true_iff, eqb_iff, eq_onat_iff.
  split; [intros [-> ->]; reflexivity|intro e; injection e; auto].
Qed.

Lemma eq_proj_iff p q : eq_proj p q = true <-> p = q.
Proof.
  destruct p as [i n a], q as [i' n' a']. unfold eq_proj; cbn.
  rewrite !andb_true_iff, !Nat.eqb_eq, eqb_ind_iff.
  split; [intros [[-> ->] ->]; reflexivity|intro e; injection e; auto].
Qed.

(** ** 2. Arrays and indices *)

Lemma get_or_of {A} (l : list A) n d : get_or (arr_of l) n d = match nth_error l (gidx_to_nat n) with Some x => x | None => d end.
Proof. unfold get_or. rewrite arr_get_of. reflexivity. Qed.

Section IndexOf.
Context {A : Type} (eqa : A -> A -> bool) (Heq : forall a b, eqa a b = true <-> a = b).

Lemma existsb_eqa_In x l : existsb (eqa x) l = true <-> In x l.
Proof.
  rewrite existsb_exists. split.
  - intros (y & Hy & E). apply Heq in E. subst. exact Hy.
  - intros H. exists x. split; [exact H|]. apply Heq. reflexivity.
Qed.

Lemma index_of_nth x l : In x l -> nth_error l (index_of eqa x l) = Some x.
Proof.
  induction l as [|y l IH]; cbn; [intros []|]. intros H. destruct (eqa x y) eqn:E.
  - apply Heq in E. subst. reflexivity.
  - destruct H as [->|H]; [rewrite (proj2 (Heq x x) eq_refl) in E; discriminate|]. apply IH, H.
Qed.

Lemma index_of_lt x l : In x l -> index_of eqa x l < length l.
Proof. intros H. apply nth_error_Some. rewrite index_of_nth by exact H. discriminate. Qed.

Lemma index_of_ge x l : ~ In x l -> index_of eqa x l = length l.
Proof.
  induction l as [|y l IH]; cbn; [reflexivity|]. intros H. destruct (eqa x y) eqn:E.
  - apply Heq in E. subst. exfalso. apply H. left. reflexivity.
  - f_equal. apply IH. intros H'. apply H. right. exact H'.
Qed.

Lemma nth_index_of l g x : nth_error l g = Some x -> index_of eqa x l <= g.
Proof.
  induction l as [|y l IH] in g |- *; destruct g as [|g]; cbn; try discriminate.
  - intros [= ->]. rewrite (proj2 (Heq x x) eq_refl). lia.
  - intros E. destruct (eqa x y); [lia|]. specialize (IH _ E). lia.
Qed.

(** On a duplicate-free list the index is the position. *)
Lemma index_of_nodup l g x : NoDup l -> nth_error l g = Some x -> index_of eqa x l = g.
Proof.
  induction l as [|y l IH] in g |- *; destruct g as [|g]; cbn; try discriminate.
  - intros _ [= ->]. rewrite (proj2 (Heq x x) eq_refl). reflexivity.
  - intros Hn E. inversion Hn as [|? ? Hy Hn']; subst. destruct (eqa x y) eqn:Ex.
    + apply Heq in Ex. subst. exfalso. apply Hy. eapply nth_error_In. exact E.
    + f_equal. apply IH; assumption.
Qed.

Context (key : A -> kername).

Lemma find_or_in l x d : In x l -> find_or key eqa (idx_of key l) x d = gidx_of_nat (index_of eqa x l).
Proof.
  intros H. unfold find_or. rewrite (idx_find_of key eqa Heq). rewrite (proj2 (existsb_eqa_In x l) H). reflexivity.
Qed.

Lemma find_or_nth l x d d' : In x l -> get_or (arr_of l) (find_or key eqa (idx_of key l) x d) d' = x.
Proof. intros H. rewrite find_or_in, get_or_of, gidx_to_of, index_of_nth by exact H. reflexivity. Qed.

Lemma find_or_notin l x d : ~ In x l -> find_or key eqa (idx_of key l) x d = d.
Proof.
  intros H. unfold find_or. rewrite (idx_find_of key eqa Heq).
  destruct (existsb (eqa x) l) eqn:E; [apply existsb_eqa_In in E; contradiction|reflexivity].
Qed.

Lemma ix_has_of l x : ix_has key eqa (idx_of key l) x = existsb (eqa x) l.
Proof. unfold ix_has. rewrite (idx_find_of key eqa Heq). destruct (existsb (eqa x) l); reflexivity. Qed.

End IndexOf.

(** ** 3. Table membership and the tables' inversion *)

(** The leaves the tables were built for. *)
Definition tbl_mem (Ls : lists) (l : leaf) : Prop :=
  match l with
  | Latom a => In a (l_atoms Ls)
  | Lctor i k u => In (i, k, u) (l_ctors Ls)
  | Lind i b => In (i, b) (l_inds Ls)
  | Linst u o => In (u, o) (l_insts Ls)
  | Lproj p => In p (l_projs Ls)
  | Lbad => False
  end.

Section Tables.
Variable Ls : lists.
Local Abbreviation tb := (lazy_tables Ls).

Lemma tb_atom_mem a : In a (l_atoms Ls) -> tb_atom tb a = gidx_of_nat (index_of eqb_latom a (l_atoms Ls)).
Proof. intros H. cbn. apply (find_or_in eqb_latom eqb_latom_iff akey). exact H. Qed.

Lemma tb_atom_lt a : In a (l_atoms Ls) -> gidx_to_nat (tb_atom tb a) < length (l_atoms Ls).
Proof. intros H. rewrite tb_atom_mem, gidx_to_of by exact H. apply (index_of_lt _ eqb_latom_iff), H. Qed.

Lemma tb_atom_notmem a : ~ In a (l_atoms Ls) -> tb_atom tb a = gidx_of_nat (length (l_atoms Ls)).
Proof. intros H. cbn. apply (find_or_notin eqb_latom eqb_latom_iff akey). exact H. Qed.

Lemma tb_atom_of_nth g : tb_atom_of tb g = match nth_error (l_atoms Ls) (gidx_to_nat g) with Some a => a | None => AHole end.
Proof. cbn. apply get_or_of. Qed.

Lemma tb_ctor_of_nth r : tb_ctor_of tb r = match nth_error (l_ctors Ls) (gidx_to_nat r) with Some x => x | None => (dummy_ind, 0, []) end.
Proof. cbn. apply get_or_of. Qed.

Lemma tb_ind_of_nth k : tb_ind_of tb k = match nth_error (l_inds Ls) (gidx_to_nat k) with Some x => x | None => (dummy_ind, false) end.
Proof. cbn. apply get_or_of. Qed.

Lemma tbl_mem_inv l : tbl_mem Ls l -> leaf_inv tb l.
Proof.
  destruct l; cbn [tbl_mem leaf_inv lazy_tables tb_atom tb_atom_of tb_ctor tb_ctor_of tb_ind tb_ind_of
                     tb_inst tb_inst_of tb_proj tb_proj_of]; intros H.
  - apply (find_or_nth eqb_latom eqb_latom_iff akey). exact H.
  - apply (find_or_nth eq_ctor eq_ctor_iff ckey). exact H.
  - apply (find_or_nth eq_ind eq_ind_iff ikey). exact H.
  - apply (find_or_nth eq_inst eq_inst_iff ukey). exact H.
  - apply (find_or_nth eq_proj eq_proj_iff pkey). exact H.
  - exact H.
Qed.

End Tables.

(** ** 4. The leaf state: what [st_leaf] accumulated *)

(** [S] holds exactly the non-atom leaves satisfying [P], and its bad bit
    says whether [Lbad] does. *)
Record S_ok (S : lstate) (P : leaf -> Prop) : Prop := {
  so_ctors_inv : linv ckey eq_ctor (st_ctors S);
  so_inds_inv : linv ikey eq_ind (st_inds S);
  so_insts_inv : linv ukey eq_inst (st_insts S);
  so_projs_inv : linv pkey eq_proj (st_projs S);
  so_ctors : forall i k u, In (i, k, u) (fst (st_ctors S)) <-> P (Lctor i k u);
  so_inds : forall i b, In (i, b) (fst (st_inds S)) <-> P (Lind i b);
  so_insts : forall u o, In (u, o) (fst (st_insts S)) <-> P (Linst u o);
  so_projs : forall p, In p (fst (st_projs S)) <-> P (Lproj p);
  so_bad : st_bad S = true <-> P Lbad
}.

Lemma S_ok_ext S P Q : (forall l, P l <-> Q l) -> S_ok S P -> S_ok S Q.
Proof.
  intros E [H1 H2 H3 H4 H5 H6 H7 H8 H9]. split; auto.
  - intros. rewrite H5. apply E.
  - intros. rewrite H6. apply E.
  - intros. rewrite H7. apply E.
  - intros. rewrite H8. apply E.
  - rewrite H9. apply E.
Qed.

Lemma S_ok_empty : S_ok st_empty (fun _ => False).
Proof.
  split; try apply linv_empty; cbn; intros; split; intros H; first [discriminate | destruct H].
Qed.

Lemma ladd_fst_in {A} (key : A -> kername) eqa (Heq : forall a b, eqa a b = true <-> a = b) x y p :
  linv key eqa p -> In y (fst (ladd key eqa x p)) <-> y = x \/ In y (fst p).
Proof.
  intros H. split.
  - intros Hy. unfold ladd in Hy. destruct (aset_mem key eqa x (snd p)); [right; exact Hy|].
    destruct Hy as [->|Hy]; [left; reflexivity|right; exact Hy].
  - intros [->|Hy]; [apply (ladd_in key eqa), H|apply ladd_mono, Hy].
Qed.

Lemma S_ok_leaf S P l : S_ok S P -> S_ok (st_leaf S l) (fun x => P x \/ x = l).
Proof.
  intros [H1 H2 H3 H4 H5 H6 H7 H8 H9].
  destruct l as [a|i k u|i b|u o|p|]; split; cbn [st_leaf st_ctors st_inds st_insts st_projs st_bad];
    try solve [assumption | apply (ladd_inv _ _ eq_ctor_iff); assumption | apply (ladd_inv _ _ eq_ind_iff); assumption
              | apply (ladd_inv _ _ eq_inst_iff); assumption | apply (ladd_inv _ _ eq_proj_iff); assumption].
  all: intros; rewrite ?(ladd_fst_in _ _ eq_ctor_iff), ?(ladd_fst_in _ _ eq_ind_iff),
    ?(ladd_fst_in _ _ eq_inst_iff), ?(ladd_fst_in _ _ eq_proj_iff) by assumption.
  all: rewrite ?H5, ?H6, ?H7, ?H8, ?H9.
  all: try (split; [intros [E|E]; [right; congruence|left; exact E]|intros [E|E]; [right; exact E|left; congruence]]).
  all: try (split; [intros E; left; exact E|intros [E|E]; [exact E|discriminate]]).
  all: try (split; [intros _; right; reflexivity|intros _; apply orb_true_r]).
  all: split; [intros _; right; reflexivity|intros _; reflexivity].
Qed.

(** [st_fold] (the memoised fold, WP-KP item 1b) is [fold_left st_leaf]. *)
Lemma st_leaf_ctors_mono S l c :
  aset_mem ckey eq_ctor c (snd (st_ctors S)) = true -> aset_mem ckey eq_ctor c (snd (st_ctors (st_leaf S l))) = true.
Proof.
  intros H. destruct l as [|i k u| | | |]; cbn [st_leaf st_ctors]; try exact H.
  unfold ladd. destruct (aset_mem ckey eq_ctor (i, k, u) (snd (st_ctors S))); [exact H|]. cbn [snd].
  rewrite (aset_mem_add _ _ eq_ctor_iff), H. apply orb_true_r.
Qed.

Lemma st_leaf_inds_mono S l c :
  aset_mem ikey eq_ind c (snd (st_inds S)) = true -> aset_mem ikey eq_ind c (snd (st_inds (st_leaf S l))) = true.
Proof.
  intros H. destruct l as [| |i b| | |]; cbn [st_leaf st_inds]; try exact H.
  unfold ladd. destruct (aset_mem ikey eq_ind (i, b) (snd (st_inds S))); [exact H|]. cbn [snd].
  rewrite (aset_mem_add _ _ eq_ind_iff), H. apply orb_true_r.
Qed.

Lemma ladd_mem_in {A} (key : A -> kername) eqa (Heq : forall a b, eqa a b = true <-> a = b) x p :
  aset_mem key eqa x (snd (ladd key eqa x p)) = true.
Proof.
  unfold ladd. destruct (aset_mem key eqa x (snd p)) eqn:E; [exact E|]. cbn [snd].
  rewrite (aset_mem_add key eqa Heq), (proj2 (Heq x x) eq_refl). reflexivity.
Qed.

Lemma ladd_mem_id {A} (key : A -> kername) eqa x p : aset_mem key eqa x (snd p) = true -> ladd key eqa x p = p.
Proof. intros H. unfold ladd. rewrite H. reflexivity. Qed.

Definition memo_ok (mc : option (inductive * nat * Instance.t)) (mi : option (inductive * bool)) (S : lstate) : Prop :=
  (forall c, mc = Some c -> aset_mem ckey eq_ctor c (snd (st_ctors S)) = true)
  /\ (forall c, mi = Some c -> aset_mem ikey eq_ind c (snd (st_inds S)) = true).

Lemma memo_ok_leaf mc mi S l : memo_ok mc mi S -> memo_ok mc mi (st_leaf S l).
Proof.
  intros [H1 H2]. split; intros c Ec; [apply st_leaf_ctors_mono, H1, Ec|apply st_leaf_inds_mono, H2, Ec].
Qed.

Lemma st_leaves_eq ls : forall mc mi S, memo_ok mc mi S -> st_leaves mc mi ls S = fold_left st_leaf ls S.
Proof.
  induction ls as [|l ls IH]; intros mc mi S HM; [reflexivity|].
  destruct l as [a|i k u|i b|u o|p|]; cbn [st_leaves fold_left];
    try (apply IH, memo_ok_leaf, HM).
  - destruct (memo_hit eq_ctor mc (i, k, u)) eqn:E.
    + destruct mc as [c|]; [|discriminate]. cbn in E. apply eq_ctor_iff in E. subst c.
      replace (st_leaf S (Lctor i k u)) with S.
      * apply IH, HM.
      * destruct S as [sc si su sp sb]. cbn [st_leaf st_ctors st_inds st_insts st_projs st_bad].
        rewrite ladd_mem_id; [reflexivity|]. apply (proj1 HM). reflexivity.
    + apply IH. split; [|intros c Ec; apply st_leaf_inds_mono, (proj2 HM), Ec].
      intros c [= <-]. cbn [st_leaf st_ctors]. apply (ladd_mem_in _ _ eq_ctor_iff).
  - destruct (memo_hit eq_ind mi (i, b)) eqn:E.
    + destruct mi as [c|]; [|discriminate]. cbn in E. apply eq_ind_iff in E. subst c.
      replace (st_leaf S (Lind i b)) with S.
      * apply IH, HM.
      * destruct S as [sc si su sp sb]. cbn [st_leaf st_ctors st_inds st_insts st_projs st_bad].
        rewrite ladd_mem_id; [reflexivity|]. apply (proj2 HM). reflexivity.
    + apply IH. split; [intros c Ec; apply st_leaf_ctors_mono, (proj1 HM), Ec|].
      intros c [= <-]. cbn [st_leaf st_inds]. apply (ladd_mem_in _ _ eq_ind_iff).
Qed.

Lemma st_fold_eq ls S : st_fold ls S = fold_left st_leaf ls S.
Proof. apply st_leaves_eq. split; intros c E; discriminate. Qed.

Lemma S_ok_fold ls : forall S P, S_ok S P -> S_ok (fold_left st_leaf ls S) (fun x => P x \/ In x ls).
Proof.
  induction ls as [|l ls IH]; intros S P H; cbn.
  - eapply S_ok_ext; [|exact H]. intros x. cbn. tauto.
  - eapply S_ok_ext; [|exact (IH _ _ (S_ok_leaf _ _ l H))]. intros x. cbn. split; intros H0; repeat destruct H0 as [H0|H0]; subst; auto.
Qed.

(** ** 5. The δ closure *)

Lemma iter_until_iter {A} (done : A -> bool) (f : A -> A) p : forall s, exists n, iter_until done f p s = Nat.iter n f s.
Proof.
  induction p as [q IH|q IH|]; intros s; cbn.
  - destruct (done (f s)); [exists 1; reflexivity|].
    destruct (IH (f s)) as [n1 E1]. rewrite E1.
    destruct (done (Nat.iter n1 f (f s))); [exists (n1 + 1); rewrite Nat.iter_add; reflexivity|].
    destruct (IH (Nat.iter n1 f (f s))) as [n2 E2]. rewrite E2. exists (n2 + (n1 + 1)). rewrite !Nat.iter_add. reflexivity.
  - destruct (IH s) as [n1 E1]. rewrite E1.
    destruct (done (Nat.iter n1 f s)); [exists n1; reflexivity|].
    destruct (IH (Nat.iter n1 f s)) as [n2 E2]. rewrite E2. exists (n2 + n1). rewrite Nat.iter_add. reflexivity.
  - exists 1. reflexivity.
Qed.

(** The fuel-driven search ([closure_iter], WP-V7) is an iteration too. *)
Lemma closure_iter_iter {A} (done : A -> bool) (f : A -> A) n : forall s,
  exists k, closure_iter done f n s = Nat.iter k f s.
Proof.
  induction n as [|n IH]; intros s; cbn [closure_iter];
    destruct (iter_until_iter done f closure_bound s) as [k1 E1]; rewrite E1;
    destruct (done (Nat.iter k1 f s)); try (exists k1; reflexivity).
  destruct (IH (Nat.iter k1 f s)) as [k2 E2]. rewrite E2. exists (k2 + k1). rewrite Nat.iter_add. reflexivity.
Qed.

Lemma NoDup_mid {A} (l1 l2 : list A) c : ~ In c (l1 ++ l2) -> NoDup (l1 ++ l2) -> NoDup (l1 ++ c :: l2).
Proof.
  intros H1 H2. apply (NoDup_Add (a := c) (l := l1 ++ l2)); [apply Add_app|]. split; assumption.
Qed.

(** ** [leaves_acc] is [leaves_at] with an accumulator (WP-V7 fix 1) *)

Lemma fold_right_leaves {A} (F : A -> list leaf -> list leaf) (G : A -> list leaf) acc l :
  Forall (fun a => forall acc, F a acc = G a ++ acc) l -> fold_right F acc l = concat (map G l) ++ acc.
Proof.
  induction 1 as [|a l Ha _ IH]; [reflexivity|]. cbn. rewrite IH, Ha, app_assoc. reflexivity.
Qed.

Lemma ctx_leaves_acc_app F G np ctx acc : (forall d t acc, F d t acc = G d t ++ acc) ->
  ctx_leaves_acc F np ctx acc = ctx_leaves G np ctx ++ acc.
Proof.
  intros H. unfold ctx_leaves_acc, ctx_leaves.
  induction ctx as [|[na [b|]] ctx IH]; cbn; [reflexivity| |exact IH].
  rewrite IH, H, app_assoc. reflexivity.
Qed.

Section LeavesAcc.
Variables (lvl : nat) (Σ : E.global_declarations).
Local Notation la := (leaves_acc lvl Σ).

Lemma la_app d f args acc : la d (T.tApp f args) acc = la d f (fold_right (la d) acc args).
Proof. destruct lvl; reflexivity. Qed.
Lemma la_fix d mfix i acc : la d (T.tFix mfix i) acc =
  fold_right (fun df r => la d df.(B.dtype) (la (#|mfix| + d) df.(B.dbody) r)) acc mfix.
Proof. destruct lvl; reflexivity. Qed.
Lemma la_cofix d mfix i acc : la d (T.tCoFix mfix i) acc =
  Latom (ACofix (cofix_meta mfix) i) :: Latom AHole ::
  map (fun j => Latom (ACofix (cofix_meta mfix) j)) (seq 0 #|mfix|) ++
  fold_right (fun df r => la d df.(B.dtype) (la (#|mfix| + d) df.(B.dbody) r)) acc mfix.
Proof. destruct lvl; reflexivity. Qed.
Lemma la_case d ci p c brs acc : la d (T.tCase ci p c brs) acc =
  let cv := case_view Σ ci p brs in
  let tail := match cv with
              | Some ctxs => match lvl with
                             | 0 => Lbad :: acc
                             | S l => fold_right (fun ctx acc => ctx_leaves_acc (leaves_acc l Σ)
                                        (#|p.(T.pparams)| + #|case_indices p|) ctx acc) acc ctxs
                             end
              | None => acc
              end in
  let tail := fold_right (fun br r => la (#|br.(T.bcontext)| + d) br.(T.bbody) r) tail brs in
  let tail := la (#|p.(T.pcontext)| + d) p.(T.preturn) (la d c tail) in
  let tail := match p.(T.pinvert) with Some l => fold_right (la d) tail l | None => tail end in
  Lind ci.(ci_ind) (is_frozen cv) :: Linst p.(T.puinst) (ninv p) :: fold_right (la d) tail p.(T.pparams).
Proof. destruct lvl; reflexivity. Qed.

Lemma lv_case_eq d ci p c brs : leaves_at lvl Σ d (T.tCase ci p c brs) =
  Lind ci.(ci_ind) (is_frozen (case_view Σ ci p brs)) :: Linst p.(T.puinst) (ninv p) ::
  concat (map (leaves_at lvl Σ d) p.(T.pparams)) ++
  match p.(T.pinvert) with Some l => concat (map (leaves_at lvl Σ d) l) | None => [] end ++
  leaves_at lvl Σ (#|p.(T.pcontext)| + d) p.(T.preturn) ++ leaves_at lvl Σ d c ++
  concat (map (fun br => leaves_at lvl Σ (#|br.(T.bcontext)| + d) br.(T.bbody)) brs) ++
  match case_view Σ ci p brs with
  | Some ctxs =>
      match lvl with
      | 0 => [Lbad]
      | S l => concat (map (ctx_leaves (leaves_at l Σ) (#|p.(T.pparams)| + #|case_indices p|)) ctxs)
      end
  | None => []
  end.
Proof. destruct lvl; reflexivity. Qed.

End LeavesAcc.

Lemma leaves_acc_app lvl : forall Σ t d acc, leaves_acc lvl Σ d t acc = leaves_at lvl Σ d t ++ acc.
Proof.
  induction lvl as [|l IHl]; intros Σ t; induction t using ast_ind; intros d acc.
  all: lazymatch goal with |- leaves_acc ?L _ _ _ _ = _ =>
       lazymatch goal with
       | |- context [T.tApp _ _] =>
           rewrite la_app, (fold_right_leaves _ (leaves_at L Σ d))
             by (eapply List.Forall_impl; [|eassumption]; intros a Ha acc'; apply Ha);
           rewrite IHt, lv_app, app_assoc; reflexivity
       | |- context [T.tFix _ _] =>
           rewrite la_fix, lv_fix;
           apply (fold_right_leaves _ (fun df => leaves_at L Σ d df.(B.dtype) ++ leaves_at L Σ (#|mfix| + d) df.(B.dbody)));
           eapply List.Forall_impl; [|eassumption]; intros df [H1 H2] acc'; rewrite H2, H1, app_assoc; reflexivity
       | |- context [T.tCoFix _ _] =>
           rewrite la_cofix, lv_cofix; cbn [app]; rewrite <- app_assoc; do 3 f_equal;
           apply (fold_right_leaves _ (fun df => leaves_at L Σ d df.(B.dtype) ++ leaves_at L Σ (#|mfix| + d) df.(B.dbody)));
           eapply List.Forall_impl; [|eassumption]; intros df [H1 H2] acc'; rewrite H2, H1, app_assoc; reflexivity
       | |- context [T.tCase _ _ _ _] => idtac
       | |- context [T.tRel ?n] => cbn -[Nat.ltb]; destruct (Nat.ltb n d); reflexivity
       | _ => cbn; rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt, ?app_assoc; reflexivity
       end end.
  all: lazymatch goal with |- leaves_acc ?L _ _ _ _ = _ => set (LL := L) end.
  all: rewrite la_case, lv_case_eq; cbn zeta; cbn [app]; do 2 f_equal.
  all: rewrite (fold_right_leaves _ (leaves_at LL Σ d)) by (eapply List.Forall_impl; [|eassumption]; intros a Ha acc'; apply Ha).
  all: rewrite <- app_assoc; f_equal.
  all: destruct (T.pinvert p) as [li|] eqn:Ei;
    [rewrite (fold_right_leaves _ (leaves_at LL Σ d)) by (eapply List.Forall_impl; [|exact (H0 li eq_refl)]; intros a Ha acc'; apply Ha);
     rewrite <- app_assoc; f_equal|cbn [app]].
  all: rewrite IHt, IHt0.
  all: rewrite (fold_right_leaves _ (fun br => leaves_at LL Σ (#|br.(T.bcontext)| + d) br.(T.bbody)))
         by (eapply List.Forall_impl; [|eassumption]; intros a Ha acc'; apply Ha).
  all: destruct (case_view Σ ci p brs) as [ctxs|]; subst LL; cbn [app].
  all: try rewrite (fold_right_leaves _ (ctx_leaves (leaves_at l Σ) _))
         by (apply Forall_forall; intros ctx _ acc'; apply ctx_leaves_acc_app; intros; apply IHl).
  all: rewrite <- ?app_assoc; reflexivity.
Qed.

Lemma leaves_acc_nil lvl Σ d t : leaves_acc lvl Σ d t [] = leaves_at lvl Σ d t.
Proof. rewrite leaves_acc_app. apply app_nil_r. Qed.

Lemma body_leaves_eq Σ lvl b : body_leaves Σ lvl b = match b with Some v => leaves_at lvl Σ 0 v | None => [] end.
Proof. destruct b; [apply leaves_acc_nil|reflexivity]. Qed.

Lemma atom_type_leaves_ext (f g : nat -> T.term -> list leaf) Σ a : (forall d t, f d t = g d t) ->
  atom_type_leaves f Σ a = atom_type_leaves g Σ a.
Proof. intros H. unfold atom_type_leaves. f_equal. f_equal. f_equal. apply map_ext. intros x. apply H. Qed.

(** The declared types give no declined leaf and no hypothesis. *)
Lemma type_leaves_nobad f Σ a : In Lbad (atom_type_leaves f Σ a) -> False.
Proof. unfold atom_type_leaves. intros H. apply filter_In in H as [_ H]. discriminate. Qed.

Lemma type_leaves_nohyp f Σ a j : In (Latom (AHyp j)) (atom_type_leaves f Σ a) -> False.
Proof. unfold atom_type_leaves. intros H. apply filter_In in H as [_ H]. discriminate. Qed.

(** An atom's leaves read with [leaves_at]: its δ body's, then its
    declared types'. *)
Definition aleaves (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (a : latom) : list leaf :=
  match atom_body Σ Γ a with Some v => leaves_at lvl Σ 0 v | None => [] end ++ atom_type_leaves (leaves_at lvl Σ) Σ a.

Lemma atom_leaves_eq Σ Γ lvl c : atom_leaves Σ lvl c (atom_body Σ Γ c) = aleaves Σ Γ lvl c.
Proof.
  unfold atom_leaves, aleaves. rewrite (atom_type_leaves_ext _ (leaves_at lvl Σ)) by (intros; apply leaves_acc_nil).
  destruct (atom_body Σ Γ c); [apply leaves_acc_app|reflexivity].
Qed.

(** [closure_step] read with [leaves_at] (the form the proofs below use). *)
Definition closure_step0 (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (s : cstate) : cstate :=
  match cs_stack s with
  | [] => s
  | (fr, []) :: rest =>
      mkcstate (cs_seen s) (match fr with Some ab => ab :: cs_out s | None => cs_out s end) rest (cs_st s)
  | (fr, c :: cs) :: rest =>
      if aset_mem akey eqb_latom c (cs_seen s) then mkcstate (cs_seen s) (cs_out s) ((fr, cs) :: rest) (cs_st s)
      else
        let b := atom_body Σ Γ c in
        let ls := aleaves Σ Γ lvl c in
        mkcstate (aset_add akey c (cs_seen s)) (cs_out s)
                 ((Some (c, b), atom_kids Σ c ls) :: (fr, cs) :: rest)
                 (fold_left st_leaf ls (cs_st s))
  end.

Lemma closure_step_eq Σ Γ lvl s : closure_step Σ Γ lvl s = closure_step0 Σ Γ lvl s.
Proof.
  unfold closure_step, closure_step0.
  destruct (cs_stack s) as [|[fr [|c cs]] rest]; try reflexivity.
  destruct (aset_mem akey eqb_latom c (cs_seen s)); [reflexivity|]. cbv zeta. rewrite atom_leaves_eq, st_fold_eq. reflexivity.
Qed.

Section Closure.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (t : T.term).

Local Abbreviation lv := (leaves_at lvl Σ 0).

(** An atom's children: the atoms and inductives of its leaves. *)
Definition akids (a : latom) : list latom := atom_kids Σ a (aleaves Σ Γ lvl a).
Definition rootkids : list latom := leaf_kids (lv t).
Definition fkids (fr : option (latom * option T.term)) : list latom :=
  match fr with None => rootkids | Some (a, _) => akids a end.

Definition frame_pair (fr : option (latom * option T.term) * list latom) : list (latom * option T.term) :=
  match fst fr with Some ab => [ab] | None => [] end.

(** Every atom expanded so far, with its body: emitted or on the stack. *)
Definition pushed (s : cstate) : list (latom * option T.term) := cs_out s ++ concat (map frame_pair (cs_stack s)).

Definition seen (s : cstate) (a : latom) : Prop := aset_mem akey eqb_latom a (cs_seen s) = true.

(** The leaves the state has accumulated: the goal's and the expanded atoms'. *)
Definition Pall (ps : list (latom * option T.term)) (l : leaf) : Prop :=
  In l (lv t) \/ exists a b, In (a, b) ps /\ In l (aleaves Σ Γ lvl a).

Record Inv (s : cstate) : Prop := {
  iv_body : forall a b, In (a, b) (pushed s) -> b = atom_body Σ Γ a;
  iv_seen : forall a, seen s a <-> In a (map fst (pushed s));
  iv_nodup : NoDup (map fst (pushed s));
  iv_frames : forall fr cs, In (fr, cs) (cs_stack s) -> exists pre, fkids fr = pre ++ cs /\ forall c, In c pre -> seen s c;
  iv_out : forall a b, In (a, b) (cs_out s) -> forall c, In c (akids a) -> seen s c;
  iv_root : (exists cs, In (None, cs) (cs_stack s)) \/ (forall c, In c rootkids -> seen s c);
  iv_st : S_ok (cs_st s) (Pall (pushed s))
}.

Definition cs0 : cstate :=
  let ls := lv t in mkcstate aset_empty [] [(None, leaf_kids ls)] (fold_left st_leaf ls st_empty).

Lemma Inv_cs0 : Inv cs0.
Proof.
  split; cbn.
  - intros a b [].
  - intros a. unfold seen. cbn. split; [discriminate|intros []].
  - constructor.
  - intros fr cs [[= <- <-]|[]]. exists []. split; [reflexivity|intros c []].
  - intros a b [].
  - left. exists rootkids. left. reflexivity.
  - eapply S_ok_ext; [|exact (S_ok_fold (lv t) _ _ S_ok_empty)]. intros l. unfold Pall. cbn.
    split; [intros [[]|H]; left; exact H|intros [H|(a & v & [] & _)]; right; exact H].
Qed.

Lemma seen_add s c a : seen (mkcstate (aset_add akey c (cs_seen s)) (cs_out s) (cs_stack s) (cs_st s)) a <-> a = c \/ seen s a.
Proof. unfold seen. cbn. rewrite (aset_mem_add akey eqb_latom eqb_latom_iff), orb_true_iff, eqb_latom_iff. reflexivity. Qed.

Lemma Inv_step_pop s fr rest : Inv s -> cs_stack s = (fr, []) :: rest -> Inv (closure_step Σ Γ lvl s).
Proof.
  intros [Hb Hs Hn Hf Ho Hr Hst] Estk. rewrite closure_step_eq; unfold closure_step0. rewrite Estk.
  assert (Hp : forall x, In x (pushed (mkcstate (cs_seen s) (match fr with Some ab => ab :: cs_out s | None => cs_out s end) rest (cs_st s)))
                     <-> In x (pushed s)).
  { intros x. unfold pushed. rewrite ?Estk. cbn. destruct fr as [ab|]; cbn; rewrite !in_app_iff; cbn; tauto. }
  assert (Hpm : forall a, In a (map fst (pushed (mkcstate (cs_seen s) (match fr with Some ab => ab :: cs_out s | None => cs_out s end) rest (cs_st s))))
                     <-> In a (map fst (pushed s))).
  { intros a. rewrite !in_map_iff. split; intros (x & E & Hx); exists x; split; auto; apply Hp; auto. }
  destruct (Hf fr [] ltac:(rewrite ?Estk; left; reflexivity)) as (pre & Epre & Hpre). rewrite app_nil_r in Epre.
  assert (Hall : forall c, In c (fkids fr) -> seen s c) by (intros c Hc; apply Hpre; rewrite <- Epre; exact Hc).
  clear Epre Hpre.
  split.
  + intros a b H. apply Hb, Hp, H.
  + intros a. unfold seen in *. cbn. rewrite Hpm. apply Hs.
  + unfold pushed in *. rewrite ?Estk in Hn. cbn [map concat frame_pair fst app] in Hn |- *. destruct fr as [ab|]; cbn [map concat frame_pair fst app] in Hn |- *; [|exact Hn].
    rewrite map_app in Hn. cbn in Hn. apply NoDup_remove in Hn as [Hn1 Hn2].
    cbn. rewrite map_app. constructor; [exact Hn2|exact Hn1].
  + intros fr' cs' H. apply Hf. rewrite ?Estk. right. exact H.
  + intros a b H. cbn in H. destruct fr as [[a0 b0]|]; [destruct H as [[= <- <-]|H]|]; try (apply (Ho a b H)).
    intros c Hc. apply (Hall c Hc).
  + destruct Hr as [(cs' & Hcs)|Hr]; [|right; exact Hr]. rewrite ?Estk in Hcs. destruct Hcs as [E|Hcs].
    * injection E as E1 E2. subst fr. right. exact Hall.
    * left. exists cs'. exact Hcs.
  + eapply S_ok_ext; [|exact Hst]. intros l. unfold Pall. cbn [cs_st].
    split; intros [H|(a & v & H1 & H2)]; auto; right; exists a, v; split; auto; apply Hp; auto.
Qed.

Lemma Inv_step_skip s fr c cs rest : Inv s -> cs_stack s = (fr, c :: cs) :: rest ->
  aset_mem akey eqb_latom c (cs_seen s) = true -> Inv (closure_step Σ Γ lvl s).
Proof.
  intros [Hb Hs Hn Hf Ho Hr Hst] Estk. rewrite closure_step_eq; unfold closure_step0. rewrite Estk.
  intros Ec. rewrite Ec.
  assert (Hp : pushed (mkcstate (cs_seen s) (cs_out s) ((fr, cs) :: rest) (cs_st s)) = pushed s).
  { unfold pushed. rewrite ?Estk. reflexivity. }
  split; rewrite ?Hp; try assumption.
  * intros fr' cs' [E|H]; [|apply Hf; rewrite ?Estk; right; exact H].
    injection E as E1 E2; subst fr' cs'. destruct (Hf fr (c :: cs) ltac:(rewrite ?Estk; left; reflexivity)) as (pre & Epre & Hpre).
    exists (pre ++ [c]). split; [rewrite <- app_assoc; exact Epre|].
    intros c' Hc'. apply in_app_iff in Hc' as [Hc'|[<-|[]]]; [apply Hpre, Hc'|exact Ec].
  * cbn. rewrite ?Estk in Hr. destruct Hr as [(cs' & [E|Hcs])|Hr]; [|left; exists cs'; right; exact Hcs|right; exact Hr].
    injection E as E1 E2; subst fr. left. exists cs. left. reflexivity.
Qed.

Lemma Inv_step_push s fr c cs rest : Inv s -> cs_stack s = (fr, c :: cs) :: rest ->
  aset_mem akey eqb_latom c (cs_seen s) = false -> Inv (closure_step Σ Γ lvl s).
Proof.
  intros [Hb Hs Hn Hf Ho Hr Hst] Estk. rewrite closure_step_eq; unfold closure_step0. rewrite Estk.
  intros Ec. rewrite Ec.
  remember (atom_body Σ Γ c) as b eqn:Eb.
  remember (aleaves Σ Γ lvl c) as ls eqn:Els.
  set (s' := mkcstate (aset_add akey c (cs_seen s)) (cs_out s) ((Some (c, b), atom_kids Σ c ls) :: (fr, cs) :: rest)
              (fold_left st_leaf ls (cs_st s))).
  assert (Hp : forall x, In x (pushed s') <-> x = (c, b) \/ In x (pushed s)).
  { intros x. unfold pushed, s'. rewrite ?Estk. cbn. rewrite !in_app_iff. cbn. unfold frame_pair. cbn [fst]. rewrite !in_app_iff.
    split; intros H; destruct H as [H|[H|[H|H]]].
    all: first [ right; left; exact H | left; symmetry; exact H | right; right; left; exact H
               | right; right; right; exact H | right; left; symmetry; exact H | left; exact H ]. }
  assert (Hpm : map fst (pushed s') = map fst (cs_out s) ++ c :: map fst (concat (map frame_pair ((fr, c :: cs) :: rest)))).
  { unfold pushed, s'. cbn. rewrite map_app. reflexivity. }
  assert (Hseen' : forall a, seen s' a <-> a = c \/ seen s a) by (intros a; apply (seen_add s c a)).
  assert (Hnot : ~ In c (map fst (pushed s))) by (intros H; apply Hs in H; unfold seen in H; congruence).
  assert (Hkids : atom_kids Σ c ls = akids c) by (subst ls; reflexivity).
  split.
  * intros a b' H. apply Hp in H as [[= -> ->]|H]; [exact Eb|apply Hb, H].
  * intros a. rewrite Hseen', Hs. rewrite !in_map_iff.
    split; [intros [->|(x & E & Hx)]; [exists (c, b); split; [reflexivity|apply Hp; left; reflexivity]|exists x; split; [exact E|apply Hp; right; exact Hx]]|].
    intros (x & E & Hx). apply Hp in Hx as [->|Hx]; [left; exact (eq_sym E)|right; exists x; auto].
  * rewrite Hpm. apply NoDup_mid; [|unfold pushed in Hn; rewrite ?Estk, map_app in Hn; exact Hn].
    intros H. apply Hnot. unfold pushed. rewrite ?Estk, map_app. exact H.
  * intros fr' cs' [E|[E|H]].
    -- injection E as E1 E2; subst fr' cs'. exists []. split; [cbn; symmetry; exact Hkids|intros ? []].
    -- injection E as E1 E2; subst fr' cs'. destruct (Hf fr (c :: cs) ltac:(rewrite ?Estk; left; reflexivity)) as (pre & Epre & Hpre).
       exists (pre ++ [c]). split; [rewrite <- app_assoc; exact Epre|].
       intros c' Hc'. apply Hseen'. apply in_app_iff in Hc' as [Hc'|[<-|[]]]; [right; apply Hpre, Hc'|left; reflexivity].
    -- destruct (Hf fr' cs' ltac:(rewrite ?Estk; right; exact H)) as (pre & Epre & Hpre). exists pre. split; [exact Epre|].
       intros c' Hc'. apply Hseen'. right. apply Hpre, Hc'.
  * intros a b' H c' Hc'. apply Hseen'. right. exact (Ho a b' H c' Hc').
  * rewrite ?Estk in Hr. destruct Hr as [(cs' & [E|Hcs])|Hr].
    -- injection E as E1 E2; subst fr. left. exists cs. right. left. reflexivity.
    -- left. exists cs'. right. right. exact Hcs.
    -- right. intros c' Hc'. apply Hseen'. right. apply Hr, Hc'.
  * eapply S_ok_ext; [|exact (S_ok_fold ls _ _ Hst)]. intros l. unfold Pall.
    split.
    -- intros [[H|(a & v & H1 & H2)]|H]; [left; exact H|right; exists a, v; split; [apply Hp; right; exact H1|exact H2]|].
       subst ls. right. exists c, b. split; [apply Hp; left; reflexivity|exact H].
    -- intros [H|(a & v & H1 & H2)]; [left; left; exact H|]. apply Hp in H1 as [E|H1].
       ++ injection E as -> Ev. right. subst ls. exact H2.
       ++ left. right. exists a, v. auto.
Qed.

Lemma Inv_step s : Inv s -> Inv (closure_step Σ Γ lvl s).
Proof.
  intros H. destruct (cs_stack s) as [|[fr [|c cs]] rest] eqn:Estk.
  - rewrite closure_step_eq; unfold closure_step0. rewrite Estk. exact H.
  - exact (Inv_step_pop s fr rest H Estk).
  - destruct (aset_mem akey eqb_latom c (cs_seen s)) eqn:Ec; [exact (Inv_step_skip s fr c cs rest H Estk Ec)|exact (Inv_step_push s fr c cs rest H Estk Ec)].
Qed.

Lemma Inv_iter n : Inv (Nat.iter n (closure_step Σ Γ lvl) cs0).
Proof. induction n as [|n IH]; [apply Inv_cs0|cbn; apply Inv_step, IH]. Qed.

Lemma Inv_closure p : Inv (closure p Σ Γ lvl t).
Proof.
  unfold closure. rewrite leaves_acc_nil, st_fold_eq. fold cs0. destruct (cs_done cs0); [apply Inv_cs0|].
  destruct (closure_iter_iter cs_done (closure_step Σ Γ lvl) p cs0) as [n ->]. apply Inv_iter.
Qed.

(** *** The closure, when complete *)

(** Stated for any complete state with the invariant (the kernel must not
    see [closure] itself: it would run the search). *)
Section Done.
Variable C : cstate.
Hypothesis HI : Inv C.
Hypothesis Hdone : cs_done C = true.

Definition clo_out : list (latom * option T.term) := List.rev (cs_out C).

Lemma pushed_done : pushed C = cs_out C.
Proof.
  unfold pushed, cs_done in *. destruct (cs_stack C); [apply app_nil_r|discriminate].
Qed.

Lemma clo_seen a : seen C a <-> In a (map fst clo_out).
Proof. rewrite (iv_seen _ HI), pushed_done. unfold clo_out. rewrite map_rev, <- in_rev. reflexivity. Qed.

Lemma clo_body a b : In (a, b) clo_out -> b = atom_body Σ Γ a.
Proof. intros H. apply (iv_body _ HI). rewrite pushed_done. apply in_rev, H. Qed.

Lemma clo_nodup : NoDup (map fst clo_out).
Proof.
  pose proof (iv_nodup _ HI) as H. rewrite pushed_done in H. unfold clo_out. rewrite map_rev.
  apply NoDup_rev, H.
Qed.

Lemma clo_root c : In c rootkids -> In c (map fst clo_out).
Proof.
  intros H. apply clo_seen. destruct (iv_root _ HI) as [(cs & Hcs)|Hr]; [|apply Hr, H].
  unfold cs_done in Hdone. destruct (cs_stack C); [destruct Hcs|discriminate].
Qed.

Lemma clo_kids a b c : In (a, b) clo_out -> In c (akids a) -> In c (map fst clo_out).
Proof. intros H Hc. apply clo_seen. apply (iv_out _ HI a b); [apply in_rev, H|exact Hc]. Qed.

Lemma clo_st : S_ok (cs_st C) (Pall clo_out).
Proof.
  eapply S_ok_ext; [|exact (iv_st _ HI)]. intros l. rewrite pushed_done. unfold Pall, clo_out.
  setoid_rewrite <- in_rev. reflexivity.
Qed.

End Done.
End Closure.

(** ** 6. The program *)

(** [mk_lazy_prog] over an arbitrary closure state [C] (so that the
    kernel never has to run the search). *)
Definition prog_of (Σ : E.global_declarations) (Γ : E.context) (π : policy) (t : T.term) (C : cstate) : lazy_prog :=
  let lvl := front_level Σ in
  let ab := List.rev (cs_out C) in
  let S := cs_st C in
  let Ls := mklists (map fst ab) (fst (st_ctors S)) (fst (st_inds S)) (fst (st_insts S)) (fst (st_projs S)) in
  let tb := lazy_tables Ls in
  let rd := lazy_readings Ls tb in
  let ng := length ab in
  let bodies := arr_of (map snd ab) in
  let body g := get_or bodies g None in
  let gcl := map (fun x => option_map (trans_at Σ tb lvl π 0) (snd x)) ab in
  let gcodes := arr_of (map (fun o => match o with Some c => c | None => Irel 0 end) gcl) in
  let gcode g := get_or gcodes g (Irel 0) in
  let code := trans_at Σ tb lvl π 0 t in
  let ngi := gidx_of_nat ng in
  mklazyprog t Ls tb rd (lazy_mreadings Σ Ls rd) ng (lazy_flags body) body gcode
    (fun g => strip (gcode g)) code
    (lazy_checks (st_bad S) (cs_done C) ngi code gcl) (lindex_of Ls) eq_refl ngi eq_refl.

Lemma mk_lazy_prog_eq p Σ Γ π t : mk_lazy_prog p Σ Γ π t = prog_of Σ Γ π t (closure p Σ Γ (front_level Σ) t).
Proof. reflexivity. Qed.

Fixpoint checks_go (ng : gidx) (g : gidx) (l : list (option il)) : bool :=
  match l with
  | [] => true
  | None :: l' => checks_go ng (gidx_succ g) l'
  | Some c :: l' => iscoped ng 0 c && forallb (fun g' => gidx_ltb g' g) (atoms_of c) && checks_go ng (gidx_succ g) l'
  end.

Lemma lazy_checks_eq bad done ng code gcodes :
  lazy_checks bad done ng code gcodes = negb bad && done && iscoped ng 0 code && checks_go ng gidx_first gcodes.
Proof.
  unfold lazy_checks. f_equal. generalize gidx_first. induction gcodes as [|[c|] l IH]; intros g; cbn; rewrite ?IH; reflexivity.
Qed.

Lemma checks_go_nth ng l : forall g0, checks_go ng g0 l = true -> forall g c, nth_error l g = Some (Some c) ->
  iscoped ng 0 c = true /\ forall g', In g' (atoms_of c) -> gidx_to_nat g' < gidx_to_nat g0 + g.
Proof.
  induction l as [|[c0|] l IH]; intros g0 H g c E; cbn in H; [destruct g; discriminate|..].
  - apply andb_true_iff in H as [[H1 H2]%andb_true_iff H3]. destruct g as [|g]; cbn in E.
    + injection E as <-. split; [exact H1|]. intros g' Hg'. rewrite forallb_forall in H2.
      specialize (H2 g' Hg'). rewrite gidx_ltb_spec in H2. apply Nat.ltb_lt in H2. lia.
    + destruct (IH _ H3 g c E) as [A B]. split; [exact A|]. intros g' Hg'. specialize (B g' Hg').
      rewrite gidx_to_nat_succ in B. lia.
  - destruct g as [|g]; cbn in E; [discriminate|]. destruct (IH _ H g c E) as [A B]. split; [exact A|].
    intros g' Hg'. specialize (B g' Hg'). rewrite gidx_to_nat_succ in B. lia.
Qed.

Definition is_somet {A} (o : option A) : bool := match o with Some _ => true | None => false end.

(** The interface. *)
Record front_facts (Σ : E.global_declarations) (Γ : E.context) (t : T.term) (P : lazy_prog) : Prop := {
  fo_goal : lp_goal P = t;
  fo_tb : lp_tb P = lazy_tables (lp_lists P);
  fo_ng : lp_ng P = length (l_atoms (lp_lists P));
  fo_rd : lp_rd P = lazy_readings (lp_lists P) (lp_tb P);
  fo_mr : mr_rd (lp_mr P) = lp_rd P;
  fo_mr_shape : forall i k u, tbl_mem (lp_lists P) (Lctor i k u) ->
    mr_npars (lp_mr P) (tb_ctor (lp_tb P) i k u) = fst (ctor_shape Σ (i, k, u)) /\
    mr_arity (lp_mr P) (tb_ctor (lp_tb P) i k u) = snd (ctor_shape Σ (i, k, u));
  fo_F : lp_F P = lazy_flags (lp_body P);
  fo_code : lp_code P = trans_at Σ (lp_tb P) (front_level Σ) lazy_policy 0 t;
  fo_body : forall g, lp_body P g = if Nat.ltb (gidx_to_nat g) (lp_ng P) then atom_body Σ Γ (tb_atom_of (lp_tb P) g) else None;
  fo_gcode : forall g, lp_gcode P g =
    match lp_body P g with Some v => trans_at Σ (lp_tb P) (front_level Σ) lazy_policy 0 v | None => Irel 0 end;
  fo_glob : forall g, lp_glob P g =
    match lp_body P g with Some v => trans_at Σ (lp_tb P) (front_level Σ) strict_policy 0 v | None => Irel 0 end;
  fo_scoped : iscoped (gidx_of_nat (lp_ng P)) 0 (lp_code P) = true;
  fo_gcode_ok : forall g, f_delta (lp_F P) g = true ->
    strip (lp_gcode P g) = lp_glob P g /\ iscoped (gidx_of_nat (lp_ng P)) 0 (lp_gcode P g) = true;
  fo_glob_below : glob_below (lp_F P) (lp_glob P);
  fo_nodup : NoDup (l_atoms (lp_lists P));
  (** membership: the goal's leaves and the δ bodies' leaves *)
  fo_mem_goal : forall l, In l (leaves_at (front_level Σ) Σ 0 t) -> tbl_mem (lp_lists P) l;
  fo_mem_body : forall a v l, tbl_mem (lp_lists P) (Latom a) -> atom_body Σ Γ a = Some v ->
    In l (leaves_at (front_level Σ) Σ 0 v) -> tbl_mem (lp_lists P) l;
  (** the tables on members *)
  fo_inv : forall l, tbl_mem (lp_lists P) l -> leaf_inv (lp_tb P) l;
  fo_atom_lt : forall a, tbl_mem (lp_lists P) (Latom a) -> gidx_to_nat (tb_atom (lp_tb P) a) < lp_ng P;
  fo_atom_of : forall g, gidx_to_nat g < lp_ng P ->
    tbl_mem (lp_lists P) (Latom (tb_atom_of (lp_tb P) g)) /\ tb_atom (lp_tb P) (tb_atom_of (lp_tb P) g) = g;
  fo_delta : forall a, tbl_mem (lp_lists P) (Latom a) ->
    f_delta (lp_F P) (tb_atom (lp_tb P) a) = is_somet (atom_body Σ Γ a);
  fo_delta_out : forall g, lp_ng P <= gidx_to_nat g -> f_delta (lp_F P) g = false;
  fo_glob_atom : forall a v, tbl_mem (lp_lists P) (Latom a) -> atom_body Σ Γ a = Some v ->
    lp_glob P (tb_atom (lp_tb P) a) = trans_at Σ (lp_tb P) (front_level Σ) strict_policy 0 v;
  fo_ind_inj : forall i b j c, tbl_mem (lp_lists P) (Lind i b) -> tbl_mem (lp_lists P) (Lind j c) ->
    tb_ind (lp_tb P) i b = tb_ind (lp_tb P) j c -> i = j /\ b = c;
  fo_ctor : forall i k u, tbl_mem (lp_lists P) (Lctor i k u) ->
    cr_ind (lp_rd P) (tb_ctor (lp_tb P) i k u) = tb_ind (lp_tb P) i false /\ cr_c (lp_rd P) (tb_ctor (lp_tb P) i k u) = k;
  fo_proj : forall p, tbl_mem (lp_lists P) (Lproj p) ->
    pr_ind (lp_rd P) (tb_proj (lp_tb P) p) = tb_ind (lp_tb P) (proj_ind p) false /\
    pr_npars (lp_rd P) (tb_proj (lp_tb P) p) = proj_npars p /\ pr_arg (lp_rd P) (tb_proj (lp_tb P) p) = proj_arg p
}.

Lemma leaf_atoms_in a ls : In (Latom a) ls -> In a (leaf_atoms ls).
Proof. intros H. unfold leaf_atoms. apply in_flat_map. exists (Latom a). split; [exact H|left; reflexivity]. Qed.

Lemma leaf_kids_in a ls : In (Latom a) ls -> In a (leaf_kids ls).
Proof. intros H. unfold leaf_kids. apply in_app_iff. left. apply leaf_atoms_in, H. Qed.

(** An atom with a δ body is not an inductive: its children are its
    leaves' atoms and inductives. *)
Lemma body_kids_in Σ Γ lvl a v c : atom_body Σ Γ a = Some v -> In (Latom c) (leaves_at lvl Σ 0 v) -> In c (akids Σ Γ lvl a).
Proof.
  intros Hv Hc. assert (H : In c (leaf_kids (aleaves Σ Γ lvl a))).
  { apply leaf_kids_in. unfold aleaves. rewrite Hv. apply in_app_iff. left. exact Hc. }
  destruct a; cbn in Hv; try discriminate; exact H.
Qed.

Lemma nth_error_map_some {A B} (f : A -> B) l n y : nth_error (map f l) n = Some y -> exists x, nth_error l n = Some x /\ y = f x.
Proof. rewrite nth_error_map. destruct (nth_error l n); cbn; [intros [= <-]; eauto|discriminate]. Qed.

Section ProgOk.
Variables (Σ : E.global_declarations) (Γ : E.context) (t : T.term) (C : cstate).
Local Abbreviation lvl := (front_level Σ).
Hypothesis HI : Inv Σ Γ lvl t C.
Local Abbreviation P := (prog_of Σ Γ lazy_policy t C).
Hypothesis Hok : lp_ok P = true.

Local Abbreviation ab := (clo_out C).
Local Abbreviation Ls := (lp_lists P).
Local Abbreviation tb := (lp_tb P).

Lemma po_checks : st_bad (cs_st C) = false /\ cs_done C = true /\ iscoped (gidx_of_nat (lp_ng P)) 0 (lp_code P) = true /\
  checks_go (gidx_of_nat (lp_ng P)) gidx_first (map (fun x => option_map (trans_at Σ tb lvl lazy_policy 0) (snd x)) ab) = true.
Proof.
  pose proof Hok as H. cbn [prog_of lp_ok] in H. rewrite lazy_checks_eq in H.
  apply andb_true_iff in H as [[[H1 H2]%andb_true_iff H3]%andb_true_iff H4].
  apply negb_true_iff in H1. auto.
Qed.

Lemma po_done : cs_done C = true. Proof. apply po_checks. Qed.

Lemma po_atoms : l_atoms Ls = map fst ab. Proof. reflexivity. Qed.
Lemma po_ng : lp_ng P = length ab. Proof. reflexivity. Qed.

Lemma po_body g : lp_body P g = match nth_error ab (gidx_to_nat g) with Some x => snd x | None => None end.
Proof.
  cbn [prog_of lp_body]. rewrite get_or_of, nth_error_map. unfold clo_out.
  destruct (nth_error _ (gidx_to_nat g)); reflexivity.
Qed.

Lemma po_atom_of g : tb_atom_of tb g = match nth_error ab (gidx_to_nat g) with Some x => fst x | None => AHole end.
Proof.
  change tb with (lazy_tables Ls). rewrite tb_atom_of_nth, po_atoms, nth_error_map.
  destruct (nth_error ab (gidx_to_nat g)); reflexivity.
Qed.

Lemma po_gcode g : lp_gcode P g = match lp_body P g with Some v => trans_at Σ tb lvl lazy_policy 0 v | None => Irel 0 end.
Proof.
  rewrite po_body. cbn [prog_of lp_gcode]. rewrite get_or_of, !nth_error_map. unfold clo_out.
  destruct (nth_error _ (gidx_to_nat g)) as [[a [v|]]|]; reflexivity.
Qed.

Lemma po_nth_body (g : nat) a b : nth_error ab g = Some (a, b) -> b = atom_body Σ Γ a.
Proof. intros E. apply (clo_body Σ Γ lvl t C HI po_done). eapply nth_error_In, E. Qed.

Lemma po_mem_atom a : In a (map fst ab) -> tbl_mem Ls (Latom a).
Proof. intros H. exact H. Qed.

(** The leaves the state has accumulated that are not atoms are members
    (the atoms: [clo_root], [clo_kids]). *)
Lemma po_pall l : Pall Σ Γ lvl t ab l -> l <> Lbad -> (forall a, l <> Latom a) -> tbl_mem Ls l.
Proof.
  intros H Hb Ha. pose proof (clo_st Σ Γ lvl t C HI po_done) as Hs.
  destruct l as [a|i k u|i b|u o|p|]; cbn [tbl_mem lp_lists prog_of l_ctors l_inds l_insts l_projs].
  - exfalso. exact (Ha a eq_refl).
  - apply (so_ctors _ _ Hs), H.
  - apply (so_inds _ _ Hs), H.
  - apply (so_insts _ _ Hs), H.
  - apply (so_projs _ _ Hs), H.
  - contradiction.
Qed.

Lemma po_nobad : ~ Pall Σ Γ lvl t ab Lbad.
Proof.
  intros H. pose proof (clo_st Σ Γ lvl t C HI po_done) as Hs. apply (so_bad _ _ Hs) in H.
  destruct po_checks as [Hb _]. congruence.
Qed.

Lemma po_mem_goal l : In l (leaves_at lvl Σ 0 t) -> tbl_mem Ls l.
Proof.
  intros H. destruct l as [a| | | | |]; [apply (clo_root Σ Γ lvl t C HI po_done), leaf_kids_in, H|..].
  all: apply po_pall; [left; exact H|intros E; apply po_nobad; try rewrite <- E; left; exact H|intros ? [=]].
Qed.

Lemma po_mem_out a : tbl_mem Ls (Latom a) -> exists b, In (a, b) ab.
Proof. unfold tbl_mem. rewrite po_atoms. intros (x & E & Hx)%in_map_iff. destruct x as [a0 b]. cbn in E. subst. eauto. Qed.

Lemma po_mem_body a v l : tbl_mem Ls (Latom a) -> atom_body Σ Γ a = Some v -> In l (leaves_at lvl Σ 0 v) -> tbl_mem Ls l.
Proof.
  intros Ha Hv Hl. destruct (po_mem_out a Ha) as (b & Hab).
  pose proof (clo_body Σ Γ lvl t C HI po_done a b Hab) as Eb. rewrite Hv in Eb. subst b.
  assert (Hl' : In l (aleaves Σ Γ lvl a)) by (unfold aleaves; rewrite Hv; apply in_app_iff; left; exact Hl).
  destruct l as [c| | | | |]; [apply (clo_kids Σ Γ lvl t C HI po_done a (Some v)); [exact Hab|apply (body_kids_in Σ Γ lvl a v c Hv Hl)]|..].
  all: apply po_pall; [right; exists a, (Some v); auto|intros E; apply po_nobad; right; exists a, (Some v); try rewrite <- E; auto|intros ? [=]].
Qed.

Lemma po_nodup : NoDup (l_atoms Ls).
Proof. rewrite po_atoms. apply (clo_nodup Σ Γ lvl t C HI po_done). Qed.

Lemma po_atom_lt a : tbl_mem Ls (Latom a) -> gidx_to_nat (tb_atom tb a) < lp_ng P.
Proof. intros H. change tb with (lazy_tables Ls). rewrite po_ng. rewrite <- (length_map fst ab). apply tb_atom_lt, H. Qed.

Lemma po_atom_idx (g : nat) a b : nth_error ab g = Some (a, b) -> tb_atom tb a = gidx_of_nat g.
Proof.
  intros E. change tb with (lazy_tables Ls). rewrite tb_atom_mem.
  - rewrite po_atoms. f_equal. apply (index_of_nodup _ eqb_latom_iff); [rewrite <- po_atoms; apply po_nodup|].
    rewrite nth_error_map, E. reflexivity.
  - rewrite po_atoms. apply in_map_iff. exists (a, b). split; [reflexivity|eapply nth_error_In, E].
Qed.

Lemma po_body_atom a : tbl_mem Ls (Latom a) -> lp_body P (tb_atom tb a) = atom_body Σ Γ a.
Proof.
  intros Ha. destruct (po_mem_out a Ha) as (b & Hab). apply In_nth_error in Hab as (g & Eg).
  rewrite (po_atom_idx g a b Eg), po_body, gidx_to_of, Eg. apply (po_nth_body g a b Eg).
Qed.

Lemma po_body_eq g : lp_body P g = if Nat.ltb (gidx_to_nat g) (lp_ng P) then atom_body Σ Γ (tb_atom_of tb g) else None.
Proof.
  rewrite po_body, po_atom_of, po_ng. destruct (Nat.ltb_spec (gidx_to_nat g) (length ab)).
  - destruct (nth_error ab (gidx_to_nat g)) as [[a b]|] eqn:E; [|apply nth_error_None in E; lia].
    apply (po_nth_body _ a b E).
  - rewrite (proj2 (nth_error_None ab (gidx_to_nat g))) by lia. reflexivity.
Qed.

Lemma po_glob g : lp_glob P g = match lp_body P g with Some v => trans_at Σ tb lvl strict_policy 0 v | None => Irel 0 end.
Proof.
  change (lp_glob P g) with (strip (lp_gcode P g)). rewrite po_gcode.
  destruct (lp_body P g); [apply strip_trans|reflexivity].
Qed.

Lemma po_delta g : f_delta (lp_F P) g = is_somet (lp_body P g).
Proof. reflexivity. Qed.

Lemma po_gcode_ok g v : lp_body P g = Some v ->
  iscoped (gidx_of_nat (lp_ng P)) 0 (lp_gcode P g) = true /\
  forall g', In g' (atoms_of (lp_gcode P g)) -> gidx_to_nat g' < gidx_to_nat g.
Proof.
  intros Hv. rewrite po_gcode, Hv. pose proof Hv as Hv'. rewrite po_body in Hv'.
  destruct (nth_error ab (gidx_to_nat g)) as [[a b]|] eqn:E; cbn in Hv'; [subst b|discriminate].
  destruct po_checks as (_ & _ & _ & Hc).
  apply (checks_go_nth _ _ gidx_first Hc (gidx_to_nat g)). rewrite nth_error_map, E. reflexivity.
Qed.

Lemma po_ctor i k u : tbl_mem Ls (Lctor i k u) ->
  cr_ind (lp_rd P) (tb_ctor tb i k u) = tb_ind tb i false /\ cr_c (lp_rd P) (tb_ctor tb i k u) = k /\
  mr_npars (lp_mr P) (tb_ctor tb i k u) = fst (ctor_shape Σ (i, k, u)) /\
  mr_arity (lp_mr P) (tb_ctor tb i k u) = snd (ctor_shape Σ (i, k, u)).
Proof.
  intros H. cbn [tbl_mem] in H.
  assert (E : nth_error (l_ctors Ls) (gidx_to_nat (tb_ctor tb i k u)) = Some (i, k, u)).
  { change tb with (lazy_tables Ls). cbn [lazy_tables tb_ctor]. rewrite (find_or_in eq_ctor eq_ctor_iff ckey), gidx_to_of by exact H.
    apply (index_of_nth _ eq_ctor_iff), H. }
  change (lp_rd P) with (lazy_readings Ls tb). change (lp_mr P) with (lazy_mreadings Σ Ls (lazy_readings Ls tb)).
  cbn [lazy_readings lazy_mreadings cr_ind cr_c mr_shape]. rewrite !get_or_of, !nth_error_map, E. cbn. auto.
Qed.

Lemma po_proj p : tbl_mem Ls (Lproj p) ->
  pr_ind (lp_rd P) (tb_proj tb p) = tb_ind tb (proj_ind p) false /\
  pr_npars (lp_rd P) (tb_proj tb p) = proj_npars p /\ pr_arg (lp_rd P) (tb_proj tb p) = proj_arg p.
Proof.
  intros H. cbn [tbl_mem] in H.
  assert (E : nth_error (l_projs Ls) (gidx_to_nat (tb_proj tb p)) = Some p).
  { change tb with (lazy_tables Ls). cbn [lazy_tables tb_proj]. rewrite (find_or_in eq_proj eq_proj_iff pkey), gidx_to_of by exact H.
    apply (index_of_nth _ eq_proj_iff), H. }
  change (lp_rd P) with (lazy_readings Ls tb).
  cbn [lazy_readings pr_ind pr_npars pr_arg]. rewrite !get_or_of, !nth_error_map, E. cbn. auto.
Qed.

Theorem prog_of_facts : front_facts Σ Γ t P.
Proof.
  split.
  - reflexivity.
  - reflexivity.
  - rewrite po_ng, po_atoms, length_map. reflexivity.
  - reflexivity.
  - reflexivity.
  - intros i k u H. destruct (po_ctor i k u H) as (_ & _ & A & B). auto.
  - reflexivity.
  - reflexivity.
  - apply po_body_eq.
  - apply po_gcode.
  - apply po_glob.
  - apply po_checks.
  - intros g Hg. rewrite po_delta in Hg. destruct (lp_body P g) as [v|] eqn:Hv; [|discriminate].
    split; [reflexivity|]. apply (po_gcode_ok g v Hv).
  - intros g Hg. rewrite po_delta in Hg. destruct (lp_body P g) as [v|] eqn:Hv; [|discriminate].
    apply Forall_forall. intros g' Hg'. change (lp_glob P g) with (strip (lp_gcode P g)) in Hg'.
    rewrite atoms_of_strip in Hg'. apply (po_gcode_ok g v Hv), Hg'.
  - apply po_nodup.
  - apply po_mem_goal.
  - apply po_mem_body.
  - intros l H. change tb with (lazy_tables Ls). apply tbl_mem_inv, H.
  - apply po_atom_lt.
  - intros g Hg. rewrite po_atom_of. rewrite po_ng in Hg.
    destruct (nth_error ab (gidx_to_nat g)) as [[a b]|] eqn:E; [|apply nth_error_None in E; lia]. cbn [fst].
    split; [apply po_mem_atom, in_map_iff; exists (a, b); split; [reflexivity|eapply nth_error_In, E]|].
    rewrite (po_atom_idx _ a b E). apply gidx_of_to.
  - intros a H. rewrite po_delta, po_body_atom by exact H. reflexivity.
  - intros g Hg. rewrite po_delta, po_body_eq. destruct (Nat.ltb_spec (gidx_to_nat g) (lp_ng P)); [lia|reflexivity].
  - intros a v Ha Hv. rewrite po_glob, po_body_atom, Hv by exact Ha. reflexivity.
  - intros i b j c Hi Hj E. change tb with (lazy_tables Ls) in E.
    pose proof (tbl_mem_inv Ls _ Hi) as Ii. pose proof (tbl_mem_inv Ls _ Hj) as Ij. cbn [leaf_inv] in Ii, Ij.
    rewrite E in Ii. rewrite Ii in Ij. injection Ij. auto.
  - intros i k u H. destruct (po_ctor i k u H) as (A & B & _). auto.
  - apply po_proj.
Qed.

End ProgOk.

Lemma prog_of_facts' Σ Γ t C P : Inv Σ Γ (front_level Σ) t C ->
  (if lp_ok (prog_of Σ Γ lazy_policy t C) then Some (prog_of Σ Γ lazy_policy t C) else None) = Some P -> front_facts Σ Γ t P.
Proof.
  intros HI H. destruct (lp_ok (prog_of Σ Γ lazy_policy t C)) eqn:Hok; [|discriminate]. injection H as <-.
  apply prog_of_facts; [exact HI|exact Hok].
Qed.

Lemma lazy_front_eq p Σ Γ t : lazy_front p Σ Γ t =
  if lp_ok (prog_of Σ Γ lazy_policy t (closure p Σ Γ (front_level Σ) t))
  then Some (prog_of Σ Γ lazy_policy t (closure p Σ Γ (front_level Σ) t)) else None.
Proof. reflexivity. Qed.

(** The front end satisfies its interface. *)
Theorem lazy_front_facts : forall p Σ Γ t P, lazy_front p Σ Γ t = Some P -> front_facts Σ Γ t P.
Proof.
  intros p Σ Γ t P H. rewrite lazy_front_eq in H. exact (prog_of_facts' Σ Γ t _ P (Inv_closure Σ Γ (front_level Σ) t p) H).
Qed.
