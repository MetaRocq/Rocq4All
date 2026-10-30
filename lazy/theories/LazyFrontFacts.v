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

    E1: the facts come from the sweep's invariant ([SC], section 7): the
    atoms are numbered from the oldest declaration on and a δ body's
    atoms are below it by construction ([po_below]: no order check); the
    constructors are their inductive atoms' entries ([lists_wf],
    [tb_ctor_nth]).  Nothing is assumed of the environment here: a
    reference the sweep passed is declined ([kid_add], [inert]).

    Then: [LazyFrontTotal.v] (the codes are scoped), [LazyFrontEnv.v] (the
    front end answers on good input: syntactic conditions on the goal and
    the environment), [LazyFrontOk.v] (the packaged interface). *)

From Stdlib Require Import List Arith Lia PArith Bool Permutation.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Lazy Require Import EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk.
From MetaRocq.Lazy Require Import LazyIndex LazyFront LazyReadbackTrans LazyAstLemmas LazyFrontTotal.
From MetaRocq.Lazy Require Export LazyFrontIx.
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

(** E1: the structural constructors, each inductive atom's in atom order. *)
Definition sstruct (A : list latom) (ns : list nat) : list (inductive * nat * Instance.t) :=
  concat (map (fun x => sctors (fst x) (snd x)) (combine A ns)).

(** The shape the front end gives its lists: the atoms distinct, a count
    per atom (an inductive's, [0] otherwise), the constructors the
    structural ones then the foreign ones. *)
Record lists_wf (Ls : lists) : Prop := {
  lw_nodup : NoDup (l_atoms Ls);
  lw_len : length (l_nctors Ls) = length (l_atoms Ls);
  lw_cnt : Forall (fun x => length (sctors (fst x) (snd x)) = snd x) (combine (l_atoms Ls) (l_nctors Ls));
  lw_ctors : l_ctors Ls = sstruct (l_atoms Ls) (l_nctors Ls) ++ skipn (nstruct Ls) (l_ctors Ls)
}.

Definition nsum (ns : list nat) : nat := fold_right plus 0 ns.

Lemma length_sctors_AInd i u n : length (sctors (AInd i u) n) = n.
Proof. cbn. rewrite length_map, length_seq. reflexivity. Qed.

Lemma length_sstruct : forall A ns, length A = length ns ->
  Forall (fun x => length (sctors (fst x) (snd x)) = snd x) (combine A ns) -> length (sstruct A ns) = nsum ns.
Proof.
  unfold sstruct. induction A as [|a A IH]; intros [|n ns] El H; cbn in El |- *; try discriminate; [reflexivity|].
  inversion H as [|? ? H1 H2]; subst. cbn [fst snd] in H1. rewrite length_app, H1, (IH ns); [reflexivity|lia|exact H2].
Qed.

Lemma gidx_add_nat_add g n m : gidx_add_nat (gidx_add_nat g n) m = gidx_add_nat g (n + m).
Proof. apply gidx_to_nat_inj. rewrite !gidx_to_nat_add. lia. Qed.

Lemma nth_error_app_some {X} (l l' : list X) n x : nth_error l n = Some x -> nth_error (l ++ l') n = Some x.
Proof. intros E. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact E. Qed.

Lemma cbases_nth : forall ns b j, j < length ns -> nth_error (cbases b ns) j = Some (gidx_add_nat b (nsum (firstn j ns))).
Proof.
  induction ns as [|n ns IH]; intros b [|j] Hj; cbn in Hj |- *; try lia; [reflexivity|].
  rewrite IH by lia. rewrite gidx_add_nat_add. reflexivity.
Qed.

Lemma cend_eq : forall ns b, cend b ns = gidx_add_nat b (nsum ns).
Proof. induction ns as [|n ns IH]; intros b; cbn; [reflexivity|]. rewrite IH, gidx_add_nat_add. reflexivity. Qed.

Lemma nstruct_eq Ls : nstruct Ls = nsum (l_nctors Ls).
Proof. reflexivity. Qed.

(** The [k]-th constructor of the [j]-th atom, an inductive with count [m > k]. *)
Lemma sstruct_nth : forall A ns j i u m k, length A = length ns ->
  Forall (fun x => length (sctors (fst x) (snd x)) = snd x) (combine A ns) ->
  nth_error A j = Some (AInd i u) -> nth_error ns j = Some m -> k < m ->
  nth_error (sstruct A ns) (nsum (firstn j ns) + k) = Some (i, k, u).
Proof.
  unfold sstruct. induction A as [|a A IH]; intros [|n ns] j i u m k El H Ea En Hk; cbn in El; try discriminate.
  - destruct j; discriminate.
  - inversion H as [|? ? H1 H2]; subst. destruct j as [|j]; cbn in Ea, En |- *.
    + injection Ea as ->. injection En as ->. rewrite nth_error_app1 by (cbn [fst snd] in H1; lia).
      cbn. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec k m); [|lia]. reflexivity.
    + cbn [fst snd] in H1. rewrite nth_error_app2 by (unfold nsum; cbn; lia). rewrite H1.
      match goal with |- nth_error _ ?x = _ => replace x with (nsum (firstn j ns) + k) by (unfold nsum; cbn; lia) end.
      apply (IH ns j i u m k); auto; lia.
Qed.

Lemma sstruct_in : forall A ns i k u, In (i, k, u) (sstruct A ns) ->
  exists j m, nth_error A j = Some (AInd i u) /\ nth_error ns j = Some m /\ k < m.
Proof.
  unfold sstruct. induction A as [|a A IH]; intros [|n ns] i k u H; cbn in H; try contradiction.
  apply in_app_iff in H as [H|H].
  - destruct a as [| | |i' u']; cbn in H; try contradiction.
    apply in_map_iff in H as (k' & [= <- <- <-] & Hk). apply in_seq in Hk.
    exists 0, n. cbn. split; [reflexivity|split; [reflexivity|lia]].
  - destruct (IH ns i k u H) as (j & m & E1 & E2 & E3). exists (S j), m. cbn. auto.
Qed.

Section Tables.
Variable Ls : lists.
Hypothesis HW : lists_wf Ls.
Local Abbreviation tb := (lazy_tables Ls).

Lemma tb_atom_mem a : In a (l_atoms Ls) -> tb_atom tb a = gidx_of_nat (index_of eqb_latom a (l_atoms Ls)).
Proof. intros H. cbn. apply (find_or_in eqb_latom eqb_latom_iff akey). exact H. Qed.

Lemma tb_atom_lt a : In a (l_atoms Ls) -> gidx_to_nat (tb_atom tb a) < length (l_atoms Ls).
Proof. intros H. rewrite tb_atom_mem, gidx_to_of by exact H. apply (index_of_lt _ eqb_latom_iff), H. Qed.

Lemma tb_atom_notmem a : ~ In a (l_atoms Ls) -> tb_atom tb a = gidx_of_nat (length (l_atoms Ls)).
Proof. intros H. cbn. apply (find_or_notin eqb_latom eqb_latom_iff akey). exact H. Qed.

Lemma tb_atom_of_nth g : tb_atom_of tb g = match nth_error (l_atoms Ls) (gidx_to_nat g) with Some a => a | None => AHyp 0 end.
Proof. cbn. apply get_or_of. Qed.

Lemma tb_ctor_of_nth r : tb_ctor_of tb r = match nth_error (l_ctors Ls) (gidx_to_nat r) with Some x => x | None => (dummy_ind, 0, []) end.
Proof. cbn. apply get_or_of. Qed.

Lemma tb_ind_of_nth k : tb_ind_of tb k = match nth_error (l_inds Ls) (gidx_to_nat k) with Some x => x | None => (dummy_ind, false) end.
Proof. cbn. apply get_or_of. Qed.

(** A constructor entry is found: through its inductive atom's base, or
    among the foreign entries (E1). *)
Lemma tb_ctor_nth i k u : In (i, k, u) (l_ctors Ls) ->
  nth_error (l_ctors Ls) (gidx_to_nat (tb_ctor tb i k u)) = Some (i, k, u).
Proof.
  intros H. destruct HW as [Hnd Hlen Hcnt Hct].
  set (A := l_atoms Ls) in *. set (ns := l_nctors Ls) in *.
  assert (Hls : length (sstruct A ns) = nstruct Ls) by (change (nstruct Ls) with (nsum ns); apply length_sstruct; [lia|exact Hcnt]).
  set (F := skipn (nstruct Ls) (l_ctors Ls)) in *.
  (* the foreign branch *)
  assert (Hfor : In (i, k, u) F -> nth_error (l_ctors Ls)
      (gidx_to_nat (find_or ckey eq_ctor (idx_fill ckey idx_empty (cend gidx_first ns) F) (i, k, u) gidx_first)) = Some (i, k, u)).
  { intros HF. unfold find_or. rewrite (idx_find_fill ckey eq_ctor eq_ctor_iff), (proj2 (existsb_eqa_In _ eq_ctor_iff _ _) HF).
    rewrite gidx_to_of, cend_eq, gidx_to_nat_add, gidx_to_nat_first. cbn [plus].
    change (nsum ns) with (nstruct Ls). rewrite Hct. rewrite nth_error_app2 by lia. rewrite Hls.
    replace (nstruct Ls + index_of eq_ctor (i, k, u) F - nstruct Ls) with (index_of eq_ctor (i, k, u) F) by lia.
    apply (index_of_nth _ eq_ctor_iff), HF. }
  assert (Hnot : forall j m, nth_error A j = Some (AInd i u) -> nth_error ns j = Some m -> ~ k < m -> In (i, k, u) F).
  { intros j m Ej Em Hk. rewrite Hct in H. apply in_app_iff in H as [H|H]; [|exact H]. exfalso.
    destruct (sstruct_in A ns i k u H) as (j' & m' & Ej' & Em' & Hk').
    assert (j' = j) as -> by (apply (NoDup_nth_error A); [exact Hnd|apply nth_error_Some; congruence|congruence]).
    congruence. }
  cbn [lazy_tables tb_ctor]. fold A ns. fold F.
  destruct (existsb (eqb_latom (AInd i u)) A) eqn:Ea.
  - apply (existsb_eqa_In _ eqb_latom_iff) in Ea.
    rewrite (find_or_in eqb_latom eqb_latom_iff akey) by exact Ea.
    set (j := index_of eqb_latom (AInd i u) A).
    assert (Ej : nth_error A j = Some (AInd i u)) by apply (index_of_nth _ eqb_latom_iff), Ea.
    assert (Hj : j < length ns) by (rewrite Hlen; apply nth_error_Some; congruence).
    destruct (nth_error ns j) as [m|] eqn:Em; [|apply nth_error_None in Em; lia].
    rewrite arr_get_of, gidx_to_of, Em. destruct (Nat.ltb_spec k m) as [Hk|Hk].
    + rewrite get_or_of, gidx_to_of, cbases_nth by exact Hj. rewrite !gidx_to_nat_add, gidx_to_nat_first. cbn [plus].
      rewrite Hct. apply nth_error_app_some. apply (sstruct_nth A ns j i u m k); auto; lia.
    + apply Hfor, (Hnot j m Ej Em). lia.
  - assert (Ha : ~ In (AInd i u) A) by (intros Ha; apply (existsb_eqa_In _ eqb_latom_iff) in Ha; congruence).
    rewrite (find_or_notin eqb_latom eqb_latom_iff akey) by exact Ha.
    rewrite arr_get_of, gidx_to_of, (proj2 (nth_error_None ns (length A))) by lia.
    apply Hfor. rewrite Hct in H. apply in_app_iff in H as [H|H]; [|exact H]. exfalso.
    destruct (sstruct_in A ns i k u H) as (j' & m' & Ej' & _). apply Ha. eapply nth_error_In, Ej'.
Qed.

Lemma tbl_mem_inv l : tbl_mem Ls l -> leaf_inv tb l.
Proof.
  destruct l; cbn [tbl_mem leaf_inv]; intros H.
  - cbn [lazy_tables tb_atom tb_atom_of]. apply (find_or_nth eqb_latom eqb_latom_iff akey). exact H.
  - rewrite tb_ctor_of_nth, tb_ctor_nth by exact H. reflexivity.
  - cbn [lazy_tables tb_ind tb_ind_of]. apply (find_or_nth eq_ind eq_ind_iff ikey). exact H.
  - cbn [lazy_tables tb_inst tb_inst_of]. apply (find_or_nth eq_inst eq_inst_iff ukey). exact H.
  - cbn [lazy_tables tb_proj tb_proj_of]. apply (find_or_nth eq_proj eq_proj_iff pkey). exact H.
  - exact H.
Qed.

End Tables.

(** The machine's shapes per structural constructor are [ctor_shape]'s. *)
Lemma sshapes_eq Σ a n : sshapes Σ a n = map (ctor_shape Σ) (sctors a n).
Proof.
  destruct a as [| | |i u]; cbn; try reflexivity. rewrite map_map.
  unfold ctor_shape, lz_constructor. destruct (lz_inductive Σ i) as [[md id]|]; cbn.
  - apply map_ext. intros k. destruct (nth_error (E.ind_ctors id) k); reflexivity.
  - rewrite <- (length_seq n 0) at 1. generalize (seq 0 n). intros l. induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma mreadings_list Σ Ls : lists_wf Ls ->
  concat (map (fun x => sshapes Σ (fst x) (snd x)) (combine (l_atoms Ls) (l_nctors Ls))) ++
  map (ctor_shape Σ) (skipn (nstruct Ls) (l_ctors Ls)) = map (ctor_shape Σ) (l_ctors Ls).
Proof.
  intros [_ _ _ Hct]. rewrite Hct at 2. rewrite map_app. f_equal. unfold sstruct.
  rewrite concat_map, map_map. f_equal. apply map_ext. intros x. apply sshapes_eq.
Qed.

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

Lemma ladd_mem_in {A} (key : A -> kername) eqa (Heq : forall a b, eqa a b = true <-> a = b) x p :
  aset_mem key eqa x (snd (ladd key eqa x p)) = true.
Proof.
  unfold ladd. destruct (aset_mem key eqa x (snd p)) eqn:E; [exact E|]. cbn [snd].
  rewrite (aset_mem_add key eqa Heq), (proj2 (Heq x x) eq_refl). reflexivity.
Qed.

Lemma ladd_mem_id {A} (key : A -> kername) eqa x p : aset_mem key eqa x (snd p) = true -> ladd key eqa x p = p.
Proof. intros H. unfold ladd. rewrite H. reflexivity. Qed.


Lemma S_ok_fold ls : forall S P, S_ok S P -> S_ok (fold_left st_leaf ls S) (fun x => P x \/ In x ls).
Proof.
  induction ls as [|l ls IH]; intros S P H; cbn.
  - eapply S_ok_ext; [|exact H]. intros x. cbn. tauto.
  - eapply S_ok_ext; [|exact (IH _ _ (S_ok_leaf _ _ l H))]. intros x. cbn. split; intros H0; repeat destruct H0 as [H0|H0]; subst; auto.
Qed.


(** ** 5. Leaves *)

Lemma NoDup_mid {A} (l1 l2 : list A) c : ~ In c (l1 ++ l2) -> NoDup (l1 ++ l2) -> NoDup (l1 ++ c :: l2).
Proof.
  intros H1 H2. apply (NoDup_Add (a := c) (l := l1 ++ l2)); [apply Add_app|]. split; assumption.
Qed.

(** ** [leaves_acc] is [leaves_at] with an accumulator (WP-V7 fix 1) *)

(** [leaves_acc_app], [leaves_acc_nil]: in [LazyFrontIx]. *)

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

(** ** 6. A translation's atoms are its leaves' atoms (E1: the δ order by construction) *)

(* [atoms_of_delay], [atoms_of_mkIApps], [Forall_concat_map]:
   moved to [LazyFrontTotal] (E2: the scoping lemma [code_ok] is used here). *)

Section CodeAtoms.
Variables (Σ : E.global_declarations) (tb : tables) (A : gidx -> Prop).

(** A leaf whose atom (if any) satisfies [A], and never [Lbad]. *)
Definition LA (l : leaf) : Prop := match l with Lbad => False | Latom a => A (tb_atom tb a) | _ => True end.

Definition AQ (lvl : nat) (π : policy) (t : T.term) : Prop :=
  forall d, Forall LA (leaves_at lvl Σ d t) -> forall g, In g (atoms_of (trans_at Σ tb lvl π d t)) -> A g.

Lemma ctx_atoms l np (IHl : forall π t, AQ l π t) ctx :
  Forall LA (ctx_leaves (leaves_at l Σ) np ctx) ->
  forall g, In g (flat_map (fun d => match snd d with Some b => atoms_of b | None => [] end)
                   (ctx_trans (trans_at Σ tb l strict_policy) np ctx)) -> A g.
Proof.
  induction ctx as [|[na [b|]] ctx IH]; intros HL g Hg; [destruct Hg|..].
  - cbn [ctx_trans flat_map snd option_map] in Hg. cbn [ctx_leaves] in HL. apply List.Forall_app in HL as [HL1 HL2].
    apply in_app_iff in Hg as [Hg|Hg]; [exact (IHl strict_policy b _ HL1 g Hg)|exact (IH HL2 g Hg)].
  - cbn [ctx_trans flat_map snd option_map app] in Hg. exact (IH HL g Hg).
Qed.

Lemma names_atoms (names : list aname) g :
  ~ In g (flat_map (fun d => match snd d with Some b => atoms_of b | None => [] end) (map (fun na => (na, @None il)) names)).
Proof. induction names as [|na names IH]; cbn; [tauto|exact IH]. Qed.

Theorem code_atoms : forall lvl π t, AQ lvl π t.
Proof.
  intros lvl. induction lvl as [lvl IHl] using lt_wf_ind. intros π t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d HL g Hg.
  (* declined constructors *)
  all: try solve [exfalso; destruct lvl; cbn in HL; inversion HL as [|? ? Hb _]; exact Hb].
  - rewrite tr_rel in Hg. rewrite lv_rel in HL. destruct (Nat.ltb_spec n d); [destruct Hg|].
    destruct Hg as [<-|[]]. inversion HL as [|? ? Ha _]. exact Ha.
  - rewrite tr_sort in Hg. rewrite lv_sort in HL. destruct Hg as [<-|[]]. inversion HL as [|? ? Ha _]. exact Ha.
  - assert (E : trans_at Σ tb lvl π d (T.tCast t1 c t2) = trans_at Σ tb lvl π d t1) by (destruct lvl; reflexivity).
    assert (E' : leaves_at lvl Σ d (T.tCast t1 c t2) = leaves_at lvl Σ d t1) by (destruct lvl; reflexivity).
    rewrite E in Hg. rewrite E' in HL. exact (IHt1 d HL g Hg).
  - rewrite tr_prod in Hg. rewrite lv_prod in HL. apply List.Forall_app in HL as [H1 H2].
    cbn in Hg. apply in_app_iff in Hg as [Hg|Hg]; [exact (IHt1 d H1 g Hg)|exact (IHt2 (S d) H2 g Hg)].
  - rewrite tr_lambda in Hg. rewrite lv_lambda in HL. apply List.Forall_app in HL as [H1 H2].
    cbn in Hg. apply in_app_iff in Hg as [Hg|Hg]; [exact (IHt1 d H1 g Hg)|exact (IHt2 (S d) H2 g Hg)].
  - rewrite tr_letin in Hg. rewrite lv_letin in HL. rewrite !List.Forall_app in HL. destruct HL as (H1 & H2 & H3).
    cbn in Hg. rewrite atoms_of_delay, !in_app_iff in Hg.
    destruct Hg as [Hg|[Hg|Hg]]; [exact (IHt1 d H1 g Hg)|exact (IHt2 d H2 g Hg)|exact (IHt3 (S d) H3 g Hg)].
  - rewrite tr_app in Hg. rewrite lv_app in HL. apply List.Forall_app in HL as [H1 H2].
    apply atoms_of_mkIApps in Hg as [Hg|(c & Hc & Hg)]; [exact (IHt d H1 g Hg)|].
    apply in_map_iff in Hc as (a & <- & Ha). rewrite atoms_of_delay in Hg.
    destruct (All_In _ _ _ Ha X) as [Ha']. exact (Ha' d (proj1 (Forall_concat_map _ _ _) H2 a Ha) g Hg).
  - rewrite tr_const in Hg. rewrite lv_const in HL. destruct Hg as [<-|[]]. inversion HL as [|? ? Ha _]. exact Ha.
  - rewrite tr_ind in Hg. rewrite lv_ind in HL. destruct Hg as [<-|[]]. inversion HL as [|? ? Ha _]. exact Ha.
  - rewrite tr_construct in Hg. destruct Hg.
  - (* case *)
    rewrite lv_case_eq in HL. inversion HL as [|? ? _ HL1]; subst. inversion HL1 as [|? ? _ HL2]; subst.
    rewrite !List.Forall_app in HL2. destruct HL2 as (Hp & Hi & Hr & Hc & Hb & Hx).
    destruct X as (Xp & Xr & Xi).
    rewrite tr_case in Hg. cbn [atoms_of] in Hg. rewrite !in_app_iff in Hg.
    destruct Hg as [Hg|[Hg|[Hg|Hg]]].
    + apply in_flat_map in Hg as (c' & Hc' & Hg). apply in_app_iff in Hc' as [Hc'|Hc'].
      * apply in_map_iff in Hc' as (x & <- & Hx'). destruct (All_In _ _ _ Hx' Xp) as [Hx''].
        exact (Hx'' d (proj1 (Forall_concat_map _ _ _) Hp x Hx') g Hg).
      * destruct (T.pinvert p0) as [inds|] eqn:Einv; [|destruct Hc'].
        apply in_map_iff in Hc' as (x & <- & Hx'). cbn in Xi. destruct (All_In _ _ _ Hx' Xi) as [Hx''].
        exact (Hx'' d (proj1 (Forall_concat_map _ _ _) Hi x Hx') g Hg).
    + exact (Xr (#|T.pcontext p0| + d) Hr g Hg).
    + exact (IHt d Hc g Hg).
    + apply in_flat_map in Hg as ([ctx body] & Hcb & Hg). cbn [fst snd] in Hg.
      pose proof (in_combine_l _ _ _ _ Hcb) as Hctx. apply in_combine_r in Hcb.
      apply in_app_iff in Hg as [Hg|Hg].
      * unfold case_ctxs in Hctx. destruct (case_view Σ ci p0 l) as [ctxs|] eqn:Ecv.
        -- destruct lvl as [|l']; [unfold names_ctxs in Hctx; apply in_map_iff in Hctx as (br & <- & _); exfalso; exact (names_atoms _ g Hg)|].
           apply in_map_iff in Hctx as (ctx0 & <- & Hctx0).
           refine (ctx_atoms l' _ (fun π t => IHl l' ltac:(lia) π t) ctx0 _ g Hg).
           apply (proj1 (Forall_concat_map _ _ _) Hx), Hctx0.
        -- unfold names_ctxs in Hctx; apply in_map_iff in Hctx as (br & <- & _). exfalso. exact (names_atoms _ g Hg).
      * apply in_map_iff in Hcb as (br & <- & Hbr). destruct (All_In _ _ _ Hbr X0) as [Hbr'].
        exact (Hbr' _ (proj1 (Forall_concat_map _ (fun br => leaves_at lvl Σ (#|br.(T.bcontext)| + d) br.(T.bbody)) _) Hb br Hbr) g Hg).
  - rewrite tr_proj in Hg. rewrite lv_proj in HL. inversion HL as [|? ? _ HL1]. inversion HL1 as [|? ? _ HL2].
    exact (IHt d HL2 g Hg).
  - (* fix *)
    rewrite tr_fix in Hg. rewrite lv_fix in HL. cbn [atoms_of] in Hg.
    apply in_flat_map in Hg as (x & Hx & Hg). apply in_map_iff in Hx as (df & <- & Hdf).
    destruct (All_In _ _ _ Hdf X) as [[Xt Xb]].
    apply (proj1 (Forall_concat_map _ _ _) HL) in Hdf as Hl. apply List.Forall_app in Hl as [Hl1 Hl2].
    cbn in Hg. apply in_app_iff in Hg as [Hg|Hg]; [exact (Xt d Hl1 g Hg)|exact (Xb _ Hl2 g Hg)].
Qed.

End CodeAtoms.

(** ** 7. The sweep (E1): its invariant *)

(** An atom's children: the atoms and inductives of its leaves. *)
Definition akids (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (a : latom) : list latom :=
  atom_kids Σ a (aleaves Σ Γ lvl a).
Definition rootkids (Σ : E.global_declarations) (lvl : nat) (t : T.term) : list latom := leaf_kids (leaves_at lvl Σ 0 t).

Definition sfind (s : sstate) (a : latom) : option (bool * nat) := sm_find (ss_map s) a.
Definition pendb (s : sstate) (a : latom) : bool := match sfind s a with Some (true, _) => true | _ => false end.
Definition known (s : sstate) (a : latom) : Prop := sfind s a <> None.

(** A non-atom leaf is recorded: a constructor below its inductive's
    count or foreign, an inductive, an instance shape, a projection in
    their sets, [Lbad] in the bad bit. *)
Definition recd (s : sstate) (l : leaf) : Prop :=
  match l with
  | Latom _ => True
  | Lctor i k u => k < ccount (ss_map s) i u \/ In (i, k, u) (fst (st_ctors (ss_st s)))
  | Lind i b => In (i, b) (fst (st_inds (ss_st s)))
  | Linst u o => In (u, o) (fst (st_insts (ss_st s)))
  | Lproj p => In p (fst (st_projs (ss_st s)))
  | Lbad => st_bad (ss_st s) = true
  end.

(** The map's buckets: distinct atoms, each under its own key. *)
Definition mwf (M : smap) : Prop :=
  forall k, NoDup (map fst (am_bucket M k)) /\ forall a v, In (a, v) (am_bucket M k) -> snd (akey a) = k.

(** What only grows: the map's entries (their counts kept), the sets,
    the bad bit. *)
Definition rmono (s s' : sstate) : Prop :=
  (forall a p n, sfind s a = Some (p, n) -> exists p', sfind s' a = Some (p', n)) /\
  incl (fst (st_ctors (ss_st s))) (fst (st_ctors (ss_st s'))) /\
  incl (fst (st_inds (ss_st s))) (fst (st_inds (ss_st s'))) /\
  incl (fst (st_insts (ss_st s))) (fst (st_insts (ss_st s'))) /\
  incl (fst (st_projs (ss_st s))) (fst (st_projs (ss_st s'))) /\
  (st_bad (ss_st s) = true -> st_bad (ss_st s') = true).

Lemma rmono_refl s : rmono s s.
Proof. split; [intros a p n E; eauto|repeat split; auto; intros x H; exact H]. Qed.

Lemma rmono_trans s1 s2 s3 : rmono s1 s2 -> rmono s2 s3 -> rmono s1 s3.
Proof.
  intros (A1 & B1 & C1 & D1 & E1 & F1) (A2 & B2 & C2 & D2 & E2 & F2). split; [|repeat split].
  - intros a p n E. destruct (A1 a p n E) as (p' & E'). exact (A2 a p' n E').
  - intros x H. apply B2, B1, H.
  - intros x H. apply C2, C1, H.
  - intros x H. apply D2, D1, H.
  - intros x H. apply E2, E1, H.
  - intros H. apply F2, F1, H.
Qed.

Lemma known_mono s s' a : rmono s s' -> known s a -> known s' a.
Proof.
  intros [H _] K. unfold known in *. destruct (sfind s a) as [[p n]|] eqn:E; [|congruence].
  destruct (H a p n E) as (p' & ->). discriminate.
Qed.

Lemma ccount_mono s s' i u k : rmono s s' -> k < ccount (ss_map s) i u -> k < ccount (ss_map s') i u.
Proof.
  intros [H _]. unfold ccount. fold (sfind s (AInd i u)). fold (sfind s' (AInd i u)).
  destruct (sfind s (AInd i u)) as [[p n]|] eqn:E; [|lia]. destruct (H _ p n E) as (p' & ->). exact (fun h => h).
Qed.

Lemma recd_mono s s' l : rmono s s' -> recd s l -> recd s' l.
Proof.
  intros HM H. pose proof HM as (_ & B & C & D & E & F). destruct l; cbn in *; auto.
  destruct H as [H|H]; [left; exact (ccount_mono s s' _ _ _ HM H)|right; apply B, H].
Qed.

(** *** The map *)

Section Map.

Lemma afind_nodup_iff (b : list (latom * (bool * nat))) a v : NoDup (map fst b) ->
  afind eqb_latom a b = Some v <-> In (a, v) b.
Proof.
  induction b as [|[y w] b IH]; cbn; intros Hn; [split; [discriminate|intros []]|].
  inversion Hn as [|? ? Hy Hn']; subst. destruct (eqb_latom a y) eqn:E.
  - apply eqb_latom_iff in E. subst y. split; [intros [= <-]; left; reflexivity|].
    intros [[= <-]|H]; [reflexivity|exfalso; apply Hy, in_map_iff; exists (a, v); auto].
  - rewrite IH by exact Hn'. split; [intros H; right; exact H|].
    intros [[= -> ->]|H]; [rewrite (proj2 (eqb_latom_iff a a) eq_refl) in E; discriminate|exact H].
Qed.

Lemma sm_find_iff M a v : mwf M -> sm_find M a = Some v <-> In (a, v) (am_bucket M (snd (akey a))).
Proof. intros H. unfold sm_find, am_find. apply afind_nodup_iff, H. Qed.

Lemma mwf_empty : mwf am_empty.
Proof. intros k. rewrite am_bucket_empty. split; [constructor|intros ? ? []]. Qed.

Lemma mwf_add M a v : mwf M -> sm_find M a = None -> mwf (am_add akey M a v).
Proof.
  intros H Hn k. unfold am_add. fold (am_put M (snd (akey a)) ((a, v) :: am_bucket M (snd (akey a)))).
  rewrite am_bucket_put. destruct (eqb_spec k (snd (akey a))) as [->|NE]; [|apply H].
  destruct (H (snd (akey a))) as [H1 H2]. split.
  - cbn. constructor; [|exact H1]. intros Hin. apply in_map_iff in Hin as ([a' w] & E & Hin). cbn in E. subst a'.
    unfold sm_find, am_find in Hn. exact (afind_none eqb_latom eqb_latom_iff a _ Hn w Hin).
  - intros a' w [[= <- <-]|Hin]; [reflexivity|exact (H2 a' w Hin)].
Qed.

Lemma sm_find_add M a v y : sm_find (am_add akey M a v) y = if eqb_latom y a then Some v else sm_find M y.
Proof. unfold sm_find. apply (am_find_add akey eqb_latom eqb_latom_iff). Qed.

(** [bres]: the selected pending entries become done, nothing else moves. *)
Lemma bres_fst P b : map fst (snd (bres P b)) = map fst b.
Proof.
  induction b as [|[a [p n]] b IH]; cbn; [reflexivity|]. destruct (bres P b) as [g nb]. cbn in IH.
  destruct (p && P a); cbn; rewrite IH; reflexivity.
Qed.

Lemma bres_in P b a v : In (a, v) (snd (bres P b)) <-> exists p n, In (a, (p, n)) b /\ v = (p && negb (P a), n).
Proof.
  induction b as [|[a' [p n]] b IH]; cbn; [split; [intros []|intros (? & ? & [] & _)]|].
  destruct (bres P b) as [g nb]. cbn in IH. destruct (p && P a') eqn:E; cbn; rewrite IH; split.
  - intros [[= <- <-]|(p' & n' & H1 & H2)]; [exists p, n; split; [left; reflexivity|]; apply andb_true_iff in E as [-> ->]; reflexivity|].
    exists p', n'. auto.
  - intros (p' & n' & [[= <- <- <-]|H1] & H2); [left; subst; apply andb_true_iff in E as [-> ->]; reflexivity|right; eauto].
  - intros [[= <- <-]|(p' & n' & H1 & H2)]; [exists p, n; split; [left; reflexivity|]|eauto].
    destruct p; cbn in E |- *; [rewrite E; reflexivity|reflexivity].
  - intros (p' & n' & [[= <- <- <-]|H1] & H2); [left; subst; destruct p; cbn in E |- *; [rewrite E|]; reflexivity|right; eauto].
Qed.

Lemma bres_group P b a : In a (fst (bres P b)) <-> (exists n, In (a, (true, n)) b) /\ P a = true.
Proof.
  induction b as [|[a' [p n]] b IH]; cbn; [split; [intros []|intros ((? & []) & _)]|].
  destruct (bres P b) as [g nb]. cbn in IH. destruct (p && P a') eqn:E; cbn; rewrite IH; split.
  - intros [<-|((n' & H1) & H2)]; [apply andb_true_iff in E as [-> H]; split; [exists n; left; reflexivity|exact H]|].
    split; [exists n'; right; exact H1|exact H2].
  - intros ((n' & [E1|H1]) & H2); [injection E1 as Ea Ep En; subst; left; reflexivity|right; split; [exists n'; exact H1|exact H2]].
  - intros ((n' & H1) & H2). split; [exists n'; right; exact H1|exact H2].
  - intros ((n' & [E1|H1]) & H2); [injection E1 as Ea Ep En; subst; rewrite H2 in E; discriminate|split; [exists n'; exact H1|exact H2]].
Qed.

Lemma bres_nodup P b : NoDup (map fst b) -> NoDup (fst (bres P b)).
Proof.
  induction b as [|[a [p n]] b IH]; cbn; intros H; [constructor|]. inversion H as [|? ? Ha Hb]; subst.
  destruct (bres P b) as [g nb] eqn:Eb. cbn in IH. destruct (p && P a); cbn; [|apply IH, Hb].
  constructor; [|apply IH, Hb]. intros Hg. apply Ha. pose proof (bres_group P b a) as G. rewrite Eb in G. cbn in G.
  apply G in Hg as ((n' & Hn') & _). apply in_map_iff. exists (a, (true, n')). auto.
Qed.

Lemma mwf_put_bres M P k : mwf M -> mwf (am_put M k (snd (bres P (am_bucket M k)))).
Proof.
  intros H k'. rewrite am_bucket_put. destruct (eqb_spec k' k) as [->|NE]; [|apply H].
  destruct (H k) as [H1 H2]. split; [rewrite bres_fst; exact H1|].
  intros a v Hin. apply bres_in in Hin as (p & n & Hin & _). exact (H2 a _ Hin).
Qed.

Lemma sm_find_bres M P k y : mwf M ->
  sm_find (am_put M k (snd (bres P (am_bucket M k)))) y =
  match sm_find M y with Some (p, n) => Some (if eqb (snd (akey y)) k then p && negb (P y) else p, n) | None => None end.
Proof.
  intros HW. unfold sm_find at 1. rewrite (am_find_put akey eqb_latom). destruct (eqb_spec (snd (akey y)) k) as [E|NE].
  - destruct (sm_find M y) as [[p n]|] eqn:Ey.
    + apply sm_find_iff in Ey; [|exact HW]. rewrite E in Ey.
      apply (afind_nodup_iff _ y); [rewrite bres_fst; apply HW|]. apply bres_in. exists p, n. auto.
    + destruct (afind eqb_latom y (snd (bres P (am_bucket M k)))) as [[p' n']|] eqn:Ef; [|reflexivity]. exfalso.
      apply (afind_nodup_iff _ y) in Ef; [|rewrite bres_fst; apply HW]. apply bres_in in Ef as (p & n & Hin & _).
      rewrite <- E in Hin. apply (sm_find_iff M y (p, n) HW) in Hin. congruence.
  - unfold sm_find. destruct (am_find akey eqb_latom M y) as [[p n]|]; reflexivity.
Qed.

End Map.

(** *** Counting *)

Lemma length_filter_split {X} (f h : X -> bool) l :
  length (filter f l) = length (filter (fun x => f x && negb (h x)) l) + length (filter (fun x => f x && h x) l).
Proof. induction l as [|x l IH]; cbn; [reflexivity|]. destruct (f x), (h x); cbn; lia. Qed.

Lemma length_same {X} (g l : list X) : NoDup g -> NoDup l -> (forall x, In x g <-> In x l) -> length g = length l.
Proof. intros H1 H2 H3. apply Permutation_length, NoDup_Permutation; assumption. Qed.

(** *** The invariant *)

Section Inv.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat).

(** [todo]: the atoms emitted but not yet processed (a round's group). *)
Record SC (todo : list (latom * option T.term)) (s : sstate) : Prop := {
  sc_mwf : mwf (ss_map s);
  sc_cnt : forall a p n, sfind s a = Some (p, n) -> n = anctors Σ a;
  sc_pend : forall a, pendb s a = true <-> In a (ss_pend s) /\ ~ In a (map fst (ss_out s));
  sc_done : forall a, (exists n, sfind s a = Some (false, n)) <-> In a (ss_low s) \/ In a (map fst (ss_out s));
  sc_nodup : NoDup (ss_low s ++ map fst (ss_out s));
  sc_pnodup : NoDup (ss_pend s);
  sc_lowk : forall a, In a (ss_low s) -> low_kind a = true;
  sc_pendk : forall a, In a (ss_pend s) -> low_kind a = false;
  sc_outk : forall a, In a (map fst (ss_out s)) -> low_kind a = false;
  sc_npend : ss_npend s = length (filter (pendb s) (ss_pend s));
  sc_body : forall a b, In (a, b) (ss_out s) -> b = atom_body Σ Γ a;
  sc_todo : forall x, In x todo -> In x (ss_out s);
  sc_tnodup : NoDup todo;
  sc_kids : forall a b, In (a, b) (ss_out s) -> ~ In (a, b) todo -> forall c, In c (akids Σ Γ lvl a) -> known s c;
  sc_leaves : forall a b, In (a, b) (ss_out s) -> ~ In (a, b) todo -> forall l, In l (aleaves Σ Γ lvl a) -> recd s l;
  sc_order : st_bad (ss_st s) = false -> forall pre a v post, ss_out s = pre ++ (a, Some v) :: post ->
    ~ In (a, Some v) todo -> forall c, In c (akids Σ Γ lvl a) -> In c (ss_low s) \/ pendb s c = true \/ In c (map fst pre);
  sc_sets : linv ckey eq_ctor (st_ctors (ss_st s)) /\ linv ikey eq_ind (st_inds (ss_st s)) /\
            linv ukey eq_inst (st_insts (ss_st s)) /\ linv pkey eq_proj (st_projs (ss_st s))
}.

Lemma latom_eq_dec (x y : latom) : {x = y} + {x <> y}.
Proof. destruct (eqb_latom x y) eqn:E; [left; apply eqb_latom_iff, E|right; intros H; apply eqb_latom_iff in H; congruence]. Defined.

Lemma pendb_true s a : pendb s a = true <-> exists n, sfind s a = Some (true, n).
Proof.
  unfold pendb. destruct (sfind s a) as [[[|] n]|]; split; try discriminate; try (intros (? & ?); discriminate); eauto.
Qed.

Lemma known_iff todo s a : SC todo s -> known s a <-> In a (ss_pend s) \/ In a (ss_low s) \/ In a (map fst (ss_out s)).
Proof.
  intros H. unfold known. split.
  - destruct (sfind s a) as [[[|] n]|] eqn:E; intros Hk; [|right; apply (sc_done _ _ H); eauto|congruence].
    left. apply (sc_pend _ _ H). apply pendb_true. eauto.
  - intros [Hp|Hd].
    + destruct (in_dec latom_eq_dec a (map fst (ss_out s))) as [Ho|Ho].
      * destruct (proj2 (sc_done _ _ H a) (or_intror Ho)) as (n & ->). discriminate.
      * destruct (proj1 (pendb_true s a) (proj2 (sc_pend _ _ H a) (conj Hp Ho))) as (n & ->). discriminate.
    + destruct (proj2 (sc_done _ _ H a) Hd) as (n & ->). discriminate.
Qed.

Lemma low_not_pend todo s a : SC todo s -> In a (ss_low s) -> ~ In a (ss_pend s).
Proof. intros H Hl Hp. pose proof (sc_lowk _ _ H a Hl). pose proof (sc_pendk _ _ H a Hp). congruence. Qed.

Lemma unknown_not todo s a : SC todo s -> sfind s a = None ->
  ~ In a (ss_pend s) /\ ~ In a (ss_low s) /\ ~ In a (map fst (ss_out s)).
Proof.
  intros H E. assert (Hk : ~ known s a) by (unfold known; rewrite E; tauto).
  rewrite (known_iff _ _ a H) in Hk. tauto.
Qed.

(** *** One child *)

(** A new bodyless atom of no declaration. *)
Lemma SC_add_low todo s c : SC todo s -> sfind s c = None -> low_kind c = true ->
  let s1 := mksstate (am_add akey (ss_map s) c (false, 0)) (ss_pend s) (ss_npend s) (c :: ss_low s) (ss_out s) (ss_st s) in
  SC todo s1 /\ rmono s s1.
Proof.
  intros H E Hl s1. destruct (unknown_not _ _ _ H E) as (Np & Nl & No).
  assert (F : forall y, sfind s1 y = if eqb_latom y c then Some (false, 0) else sfind s y)
    by (intros y; unfold sfind; cbn; apply sm_find_add).
  assert (Pb : forall y, pendb s1 y = if eqb_latom y c then false else pendb s y)
    by (intros y; unfold pendb; rewrite F; destruct (eqb_latom y c); reflexivity).
  assert (Mo : rmono s s1).
  { split; [|repeat split; cbn; auto; intros x h; exact h]. intros a p n Ea. exists p. rewrite F.
    destruct (eqb_latom a c) eqn:Eac; [apply eqb_latom_iff in Eac; subst; congruence|exact Ea]. }
  split; [|exact Mo]. destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 H8' H9 H10 H11 H11' H12 H13 H14 H15].
  subst s1. constructor; cbn [ss_map ss_pend ss_npend ss_low ss_out ss_st].
  - apply mwf_add; [exact H1|exact E].
  - intros a p n. rewrite F. destruct (eqb_latom a c) eqn:Eac; [|apply H2].
    apply eqb_latom_iff in Eac; subst. intros [= <- <-]. destruct c; cbn in Hl |- *; congruence.
  - intros a. rewrite Pb. destruct (eqb_latom a c) eqn:Eac; [|apply H3].
    apply eqb_latom_iff in Eac; subst. split; [discriminate|intros [Hp _]; contradiction].
  - intros a. rewrite F. destruct (eqb_latom a c) eqn:Eac.
    + apply eqb_latom_iff in Eac; subst. split; [intros _; left; left; reflexivity|intros _; eauto].
    + rewrite H4. cbn. split; [intros [h|h]; auto|intros [[h|h]|h]; auto]. subst. rewrite (proj2 (eqb_latom_iff _ _) eq_refl) in Eac. discriminate.
  - cbn. constructor; [|exact H5]. intros h. apply in_app_iff in h as [h|h]; contradiction.
  - exact H6.
  - intros a [<-|h]; [exact Hl|apply H7, h].
  - exact H8.
  - exact H8'.
  - rewrite H9. apply f_equal, filter_ext_in. intros a Ha. unfold pendb, sfind. cbn [ss_map]. rewrite sm_find_add.
    destruct (eqb_latom a c) eqn:Eac; [|reflexivity]. apply eqb_latom_iff in Eac; subst. contradiction.
  - exact H10.
  - exact H11.
  - exact H11'.
  - intros a b Hab Ht x Hx. apply (known_mono s _ x Mo), (H12 a b Hab Ht x Hx).
  - intros a b Hab Ht l Hl'. apply (recd_mono s _ l Mo), (H13 a b Hab Ht l Hl').
  - intros Hb pre a v post Eo Ht x Hx. destruct (H14 Hb pre a v post Eo Ht x Hx) as [h|[h|h]]; [left; right; exact h| |right; right; exact h].
    right; left. rewrite Pb. destruct (eqb_latom x c) eqn:Exc; [|exact h]. apply eqb_latom_iff in Exc; subst.
    unfold pendb in h. rewrite E in h. discriminate.
  - exact H15.
Qed.

(** A new atom waiting for its declaration. *)
Lemma SC_add_pend todo s c : SC todo s -> sfind s c = None -> low_kind c = false ->
  let s1 := mksstate (am_add akey (ss_map s) c (true, anctors Σ c)) (c :: ss_pend s) (S (ss_npend s)) (ss_low s) (ss_out s) (ss_st s) in
  SC todo s1 /\ rmono s s1 /\ pendb s1 c = true.
Proof.
  intros H E Hl s1. destruct (unknown_not _ _ _ H E) as (Np & Nl & No).
  assert (F : forall y, sfind s1 y = if eqb_latom y c then Some (true, anctors Σ c) else sfind s y)
    by (intros y; unfold sfind; cbn; apply sm_find_add).
  assert (Pb : forall y, pendb s1 y = if eqb_latom y c then true else pendb s y)
    by (intros y; unfold pendb; rewrite F; destruct (eqb_latom y c); reflexivity).
  assert (Mo : rmono s s1).
  { split; [|repeat split; cbn; auto; intros x h; exact h]. intros a p n Ea. exists p. rewrite F.
    destruct (eqb_latom a c) eqn:Eac; [apply eqb_latom_iff in Eac; subst; congruence|exact Ea]. }
  split; [|split; [exact Mo|rewrite Pb, (proj2 (eqb_latom_iff c c) eq_refl); reflexivity]].
  destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 H8' H9 H10 H11 H11' H12 H13 H14 H15].
  subst s1. constructor; cbn [ss_map ss_pend ss_npend ss_low ss_out ss_st].
  - apply mwf_add; [exact H1|exact E].
  - intros a p n. rewrite F. destruct (eqb_latom a c) eqn:Eac; [|apply H2].
    apply eqb_latom_iff in Eac; subst. intros [= <- <-]. reflexivity.
  - intros a. rewrite Pb. destruct (eqb_latom a c) eqn:Eac.
    + apply eqb_latom_iff in Eac; subst. split; [intros _; split; [left; reflexivity|exact No]|reflexivity].
    + rewrite H3. cbn. split; [intros [h1 h2]; split; [right; exact h1|exact h2]|].
      intros [[h|h1] h2]; [subst; rewrite (proj2 (eqb_latom_iff a a) eq_refl) in Eac; discriminate|auto].
  - intros a. rewrite F. destruct (eqb_latom a c) eqn:Eac; [|apply H4].
    apply eqb_latom_iff in Eac; subst. split; [intros (n & [= Hf _])|intros [h|h]; contradiction].
  - exact H5.
  - constructor; [exact Np|exact H6].
  - exact H7.
  - intros a [<-|h]; [exact Hl|apply H8, h].
  - exact H8'.
  - cbn [filter]. unfold pendb at 1, sfind at 1. cbn [ss_map]. rewrite sm_find_add, (proj2 (eqb_latom_iff c c) eq_refl).
    cbn [length]. rewrite H9. apply f_equal, f_equal, filter_ext_in. intros a Ha. unfold pendb, sfind. cbn [ss_map]. rewrite sm_find_add.
    destruct (eqb_latom a c) eqn:Eac; [|reflexivity]. apply eqb_latom_iff in Eac; subst. contradiction.
  - exact H10.
  - exact H11.
  - exact H11'.
  - intros a b Hab Ht x Hx. apply (known_mono s _ x Mo), (H12 a b Hab Ht x Hx).
  - intros a b Hab Ht l Hl'. apply (recd_mono s _ l Mo), (H13 a b Hab Ht l Hl').
  - intros Hb pre a v post Eo Ht x Hx. destruct (H14 Hb pre a v post Eo Ht x Hx) as [h|[h|h]]; [left; exact h| |right; right; exact h].
    right; left. rewrite Pb. destruct (eqb_latom x c); [reflexivity|exact h].
  - exact H15.
Qed.

Lemma SC_bad todo s : SC todo s -> SC todo (ss_bad s) /\ rmono s (ss_bad s).
Proof.
  intros H. assert (Mo : rmono s (ss_bad s)) by (split; [intros a p n E; exists p; exact E|repeat split; cbn; auto; intros x h; exact h]).
  split; [|exact Mo]. destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 H8' H9 H10 H11 H11' H12 H13 H14 H15].
  constructor; cbn [ss_bad ss_map ss_pend ss_npend ss_low ss_out ss_st]; auto.
  - intros a b Hab Ht l Hl'. apply (recd_mono s (ss_bad s) l Mo), (H13 a b Hab Ht l Hl').
  - intros Hb. cbn in Hb. discriminate.
Qed.

Section Kid.
Variables (todo : list (latom * option T.term)) (hb : bool).

Lemma kid_add_spec s c : SC todo s ->
  let s' := kid_add Σ hb s c in
  SC todo s' /\ rmono s s' /\ known s' c /\ ss_out s' = ss_out s /\ incl (ss_low s) (ss_low s') /\
  (forall a, pendb s a = true -> pendb s' a = true) /\
  (st_bad (ss_st s') = false -> hb = true -> In c (ss_low s') \/ pendb s' c = true).
Proof.
  intros H s'. unfold s', kid_add. fold (sfind s c). destruct (sfind s c) as [[[|] n]|] eqn:Ec.
  - split; [exact H|split; [apply rmono_refl|split; [unfold known; rewrite Ec; discriminate|]]].
    split; [reflexivity|split; [intros x h; exact h|split; [auto|]]]. intros _ _. right. unfold pendb. rewrite Ec. reflexivity.
  - destruct (low_kind c || negb hb) eqn:Eh.
    + split; [exact H|split; [apply rmono_refl|split; [unfold known; rewrite Ec; discriminate|]]].
      split; [reflexivity|split; [intros x h; exact h|split; [auto|]]]. intros _ Ehb. subst hb. rewrite orb_false_r in Eh. left.
      destruct (proj1 (sc_done _ _ H c) (ex_intro _ n Ec)) as [Hl|Ho]; [exact Hl|].
      pose proof (sc_outk _ _ H c Ho). congruence.
    + destruct (SC_bad todo s H) as [S1 M1].
      split; [exact S1|split; [exact M1|split; [unfold known, sfind; cbn; fold (sfind s c); rewrite Ec; discriminate|]]].
      split; [reflexivity|split; [intros x h; exact h|split; [unfold pendb, sfind; cbn; auto|]]].
      intros Hb. cbn in Hb. discriminate.
  - destruct (low_kind c) eqn:Elk.
    + destruct (SC_add_low todo s c H Ec Elk) as [S1 M1].
      split; [exact S1|split; [exact M1|split]].
      * unfold known, sfind. cbn. rewrite sm_find_add, (proj2 (eqb_latom_iff c c) eq_refl). discriminate.
      * split; [reflexivity|split; [intros x h; right; exact h|split]].
        -- intros a Ha. unfold pendb, sfind in *. cbn. rewrite sm_find_add. destruct (eqb_latom a c) eqn:Eac; [|exact Ha].
           apply eqb_latom_iff in Eac. subst. rewrite Ec in Ha. discriminate.
        -- intros _ _. left. left. reflexivity.
    + destruct (SC_add_pend todo s c H Ec Elk) as (S1 & M1 & P1).
      split; [exact S1|split; [exact M1|split]].
      * unfold known, sfind. cbn. rewrite sm_find_add, (proj2 (eqb_latom_iff c c) eq_refl). discriminate.
      * split; [reflexivity|split; [intros x h; exact h|split]].
        -- intros a Ha. unfold pendb, sfind in *. cbn. rewrite sm_find_add. destruct (eqb_latom a c) eqn:Eac; [reflexivity|exact Ha].
        -- intros _ _. right. exact P1.
Qed.

Lemma kids_fold cs : forall s, SC todo s ->
  let s' := fold_left (kid_add Σ hb) cs s in
  SC todo s' /\ rmono s s' /\ (forall c, In c cs -> known s' c) /\ ss_out s' = ss_out s /\ incl (ss_low s) (ss_low s') /\
  (forall a, pendb s a = true -> pendb s' a = true) /\
  (st_bad (ss_st s') = false -> hb = true -> forall c, In c cs -> In c (ss_low s') \/ pendb s' c = true).
Proof.
  induction cs as [|c cs IH]; intros s H s'; subst s'; cbn [fold_left].
  - split; [exact H|split; [apply rmono_refl|split; [intros ? []|split; [reflexivity|split; [intros x h; exact h|split; [auto|intros _ _ ? []]]]]]].
  - destruct (kid_add_spec s c H) as (S1 & M1 & K1 & O1 & L1 & P1 & B1).
    destruct (IH _ S1) as (S2 & M2 & K2 & O2 & L2 & P2 & B2).
    split; [exact S2|split; [exact (rmono_trans _ _ _ M1 M2)|split]].
    + intros x [<-|h]; [exact (known_mono _ _ _ M2 K1)|exact (K2 x h)].
    + split; [rewrite O2; exact O1|split; [intros x h; apply L2, L1, h|split; [intros a h; apply P2, P1, h|]]].
      intros Hb Ehb x [<-|h]; [|exact (B2 Hb Ehb x h)].
      assert (Hb1 : st_bad (ss_st (kid_add Σ hb s c)) = false).
      { destruct (st_bad (ss_st (kid_add Σ hb s c))) eqn:E; [|reflexivity].
        destruct M2 as (_ & _ & _ & _ & _ & Mb). rewrite (Mb E) in Hb. discriminate. }
      destruct (B1 Hb1 Ehb) as [h|h]; [left; apply L2, h|right; apply P2, h].
Qed.

End Kid.

(** *** The other leaves *)

Definition recdMS (M : smap) (S : lstate) (l : leaf) : Prop :=
  match l with
  | Latom _ => True
  | Lctor i k u => k < ccount M i u \/ In (i, k, u) (fst (st_ctors S))
  | Lind i b => In (i, b) (fst (st_inds S))
  | Linst u o => In (u, o) (fst (st_insts S))
  | Lproj p => In p (fst (st_projs S))
  | Lbad => st_bad S = true
  end.

Lemma recd_eq s l : recd s l = recdMS (ss_map s) (ss_st s) l.
Proof. destruct l; reflexivity. Qed.

Definition linvs (S : lstate) : Prop :=
  linv ckey eq_ctor (st_ctors S) /\ linv ikey eq_ind (st_inds S) /\ linv ukey eq_inst (st_insts S) /\ linv pkey eq_proj (st_projs S).

Definition smono (S S' : lstate) : Prop :=
  incl (fst (st_ctors S)) (fst (st_ctors S')) /\ incl (fst (st_inds S)) (fst (st_inds S')) /\
  incl (fst (st_insts S)) (fst (st_insts S')) /\ incl (fst (st_projs S)) (fst (st_projs S')) /\
  (st_bad S = true -> st_bad S' = true).

Lemma smono_refl S : smono S S.
Proof. repeat split; auto; intros x h; exact h. Qed.

Lemma smono_trans S1 S2 S3 : smono S1 S2 -> smono S2 S3 -> smono S1 S3.
Proof.
  intros (A1 & B1 & C1 & D1 & E1) (A2 & B2 & C2 & D2 & E2). repeat split; auto; intros x h; auto.
Qed.

Lemma recdMS_mono M S S' l : smono S S' -> recdMS M S l -> recdMS M S' l.
Proof. intros (A & B & C & D & E) H. destruct l; cbn in *; auto. destruct H as [H|H]; [left; exact H|right; apply A, H]. Qed.

Lemma st_leaf_spec M S l : linvs S -> linvs (st_leaf S l) /\ smono S (st_leaf S l) /\ recdMS M (st_leaf S l) l.
Proof.
  intros HS. pose proof HS as (H1 & H2 & H3 & H4).
  assert (Hsm : forall S', st_ctors S' = st_ctors S \/ fst (st_ctors S') = fst (ladd ckey eq_ctor (dummy_ind, 0, []) (st_ctors S)) -> True) by auto.
  clear Hsm.
  destruct l as [a|i k u|i b|u o|p|]; cbn [st_leaf].
  - split; [exact HS|split; [apply smono_refl|exact I]].
  - split; [exact (conj (ladd_inv _ _ eq_ctor_iff _ _ H1) (conj H2 (conj H3 H4)))|].
    split; [refine (conj _ (conj _ (conj _ (conj _ _)))); cbn [st_ctors st_inds st_insts st_projs st_bad]|].
    1: intros x h; apply ladd_mono, h.
    1-3: intros x h; exact h.
    1: exact (fun h => h).
    right. apply (ladd_in _ _), H1.
  - split; [exact (conj H1 (conj (ladd_inv _ _ eq_ind_iff _ _ H2) (conj H3 H4)))|].
    split; [refine (conj _ (conj _ (conj _ (conj _ _)))); cbn [st_ctors st_inds st_insts st_projs st_bad]|].
    2: intros x h; apply ladd_mono, h.
    1,2,3: intros x h; exact h.
    1: exact (fun h => h).
    apply (ladd_in _ _), H2.
  - split; [exact (conj H1 (conj H2 (conj (ladd_inv _ _ eq_inst_iff _ _ H3) H4)))|].
    split; [refine (conj _ (conj _ (conj _ (conj _ _)))); cbn [st_ctors st_inds st_insts st_projs st_bad]|].
    3: intros x h; apply ladd_mono, h.
    1-3: intros x h; exact h.
    1: exact (fun h => h).
    apply (ladd_in _ _), H3.
  - split; [exact (conj H1 (conj H2 (conj H3 (ladd_inv _ _ eq_proj_iff _ _ H4))))|].
    split; [refine (conj _ (conj _ (conj _ (conj _ _)))); cbn [st_ctors st_inds st_insts st_projs st_bad]|].
    4: intros x h; apply ladd_mono, h.
    1-3: intros x h; exact h.
    1: exact (fun h => h).
    apply (ladd_in _ _), H4.
  - split; [exact HS|split; [refine (conj _ (conj _ (conj _ (conj _ _)))); cbn [st_ctors st_inds st_insts st_projs st_bad]|reflexivity]].
    1-4: intros x h; exact h.
    intros _; reflexivity.
Qed.

Lemma lstep_spec M S l : linvs S -> linvs (lstep M S l) /\ smono S (lstep M S l) /\ recdMS M (lstep M S l) l.
Proof.
  intros H. destruct l as [a|i k u|i b|u o|p|]; cbn [lstep]; try apply st_leaf_spec, H.
  - split; [exact H|split; [apply smono_refl|exact I]].
  - destruct (Nat.ltb_spec k (ccount M i u)); [|apply st_leaf_spec, H].
    split; [exact H|split; [apply smono_refl|left; assumption]].
Qed.

Lemma lstep_fold M ls : forall S, linvs S ->
  linvs (fold_left (lstep M) ls S) /\ smono S (fold_left (lstep M) ls S) /\
  forall l, In l ls -> recdMS M (fold_left (lstep M) ls S) l.
Proof.
  induction ls as [|l ls IH]; intros S H; cbn [fold_left].
  - split; [exact H|split; [apply smono_refl|intros ? []]].
  - destruct (lstep_spec M S l H) as (A1 & B1 & C1). destruct (IH _ A1) as (A2 & B2 & C2).
    split; [exact A2|split; [exact (smono_trans _ _ _ B1 B2)|]].
    intros x [<-|h]; [exact (recdMS_mono _ _ _ _ B2 C1)|exact (C2 x h)].
Qed.

Lemma st_leaf_inds_mem S l x :
  aset_mem ikey eq_ind x (snd (st_inds S)) = true -> aset_mem ikey eq_ind x (snd (st_inds (st_leaf S l))) = true.
Proof.
  intros H. destruct l as [| |i b| | |]; cbn [st_leaf st_inds]; try exact H.
  unfold ladd. destruct (aset_mem ikey eq_ind (i, b) (snd (st_inds S))); [exact H|]. cbn [snd].
  rewrite (aset_mem_add _ _ eq_ind_iff), H. apply orb_true_r.
Qed.

(** The memoised pass is the fold. *)
Lemma lpass_eq M ls : forall mc mi S,
  (forall i u n, mc = Some (i, u, n) -> n = ccount M i u) ->
  (forall x, mi = Some x -> aset_mem ikey eq_ind x (snd (st_inds S)) = true) ->
  lpass M mc mi ls S = fold_left (lstep M) ls S.
Proof.
  induction ls as [|l ls IH]; intros mc mi S Hc Hi; [reflexivity|].
  destruct l as [a|i k u|i b|u o|p|]; cbn [lpass fold_left lstep].
  - apply IH; assumption.
  - set (n := match mc with Some (i', u', n) => if eqb_ind i i' && eqb u u' then n else ccount M i u | None => ccount M i u end).
    assert (En : n = ccount M i u).
    { subst n. destruct mc as [[[i' u'] n0]|]; [|reflexivity].
      destruct (eqb_ind i i') eqn:E1; cbn [andb]; [|reflexivity]. destruct (eqb_spec u u') as [Eu|Eu]; [|reflexivity].
      apply eqb_ind_iff in E1. subst. apply (Hc _ _ _ eq_refl). }
    rewrite En. apply IH; [intros i' u' n' [= <- <- <-]; reflexivity|].
    intros x Ex. destruct (Nat.ltb k (ccount M i u)); [apply Hi, Ex|apply st_leaf_inds_mem, Hi, Ex].
  - destruct (memo_hit eq_ind mi (i, b)) eqn:E.
    + destruct mi as [x|]; [|discriminate]. cbn in E. apply eq_ind_iff in E. subst x.
      replace (st_leaf S (Lind i b)) with S; [apply IH; assumption|].
      destruct S as [sc si su sp sb]. cbn [st_leaf st_ctors st_inds st_insts st_projs st_bad].
      rewrite ladd_mem_id; [reflexivity|]. apply (Hi _ eq_refl).
    + apply IH; [assumption|]. intros x [= <-]. cbn [st_leaf st_inds]. apply (ladd_mem_in _ _ eq_ind_iff).
  - apply IH; [assumption|]. intros x Ex. apply st_leaf_inds_mem, Hi, Ex.
  - apply IH; [assumption|]. intros x Ex. apply st_leaf_inds_mem, Hi, Ex.
  - apply IH; [assumption|]. intros x Ex. apply st_leaf_inds_mem, Hi, Ex.
Qed.

Lemma lpass_spec M ls S : linvs S ->
  linvs (lpass M None None ls S) /\ smono S (lpass M None None ls S) /\ forall l, In l ls -> recdMS M (lpass M None None ls S) l.
Proof. intros H. rewrite lpass_eq by discriminate. apply lstep_fold, H. Qed.

End Inv.

(** *** One atom, one round, the walks *)

Section Steps.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat).

Lemma sc_linvs todo s : SC Σ Γ lvl todo s -> linvs (ss_st s).
Proof. intros H. exact (sc_sets _ _ _ _ _ H). Qed.

(** Finishing an atom [(a, b)] of [todo]: its children known (and, below
    a δ body, still to come or bodyless), its other leaves recorded. *)
Lemma SC_finish todo s a b S : SC Σ Γ lvl ((a, b) :: todo) s ->
  (forall c, In c (akids Σ Γ lvl a) -> known s c) ->
  (st_bad (ss_st s) = false -> forall v, b = Some v -> forall c, In c (akids Σ Γ lvl a) -> In c (ss_low s) \/ pendb s c = true) ->
  linvs S -> smono (ss_st s) S -> (forall l, In l (aleaves Σ Γ lvl a) -> recdMS (ss_map s) S l) ->
  (st_bad S = false -> st_bad (ss_st s) = false) ->
  SC Σ Γ lvl todo (ss_setst s S) /\ rmono s (ss_setst s S).
Proof.
  intros H HK HO HL HM HR HB.
  assert (Hab : In (a, b) (ss_out s)) by (apply (sc_todo _ _ _ _ _ H); left; reflexivity).
  assert (Eb : b = atom_body Σ Γ a) by exact (sc_body _ _ _ _ _ H a b Hab).
  assert (Mo : rmono s (ss_setst s S)).
  { split; [intros a' p n E; exists p; exact E|]. destruct HM as (A & B & C & D & E). repeat split; assumption. }
  split; [|exact Mo]. destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 H8' H9 H10 H11 H11' H12 H13 H14 H15].
  constructor; cbn [ss_setst ss_map ss_pend ss_npend ss_low ss_out ss_st].
  1-11: assumption.
  - intros x Hx. apply H11. right. exact Hx.
  - inversion H11'; assumption.
  - intros a' b' Hab' Ht c Hc. destruct (latom_eq_dec a' a) as [->|NE].
    + apply HK, Hc.
    + apply (H12 a' b' Hab'); [intros [E|E]; [apply NE; injection E; auto|contradiction]|exact Hc].
  - intros a' b' Hab' Ht l Hl. rewrite recd_eq. cbn [ss_setst ss_map ss_st]. destruct (latom_eq_dec a' a) as [->|NE].
    + apply HR, Hl.
    + apply (recdMS_mono _ _ _ _ HM). rewrite <- recd_eq. apply (H13 a' b' Hab'); [intros [E|E]; [apply NE; injection E; auto|contradiction]|exact Hl].
  - intros Hb pre a' v post Eo Ht c Hc. destruct (latom_eq_dec a' a) as [->|NE].
    + assert (Hv : b = Some v) by (rewrite Eb; symmetry; apply (H10 a (Some v)); rewrite Eo; apply in_app_iff; right; left; reflexivity).
      destruct (HO (HB Hb) v Hv c Hc) as [h|h]; [left; exact h|right; left; exact h].
    + apply (H14 (HB Hb) pre a' v post Eo); [intros [E|E]; [apply NE; injection E; auto|contradiction]|exact Hc].
  - exact HL.
Qed.

Lemma sproc_spec todo s a b : SC Σ Γ lvl ((a, b) :: todo) s ->
  let s' := sproc Σ lvl s (a, b) in
  SC Σ Γ lvl todo s' /\ rmono s s' /\ ss_out s' = ss_out s /\ incl (ss_low s) (ss_low s') /\
  (forall c, pendb s c = true -> pendb s' c = true).
Proof.
  intros H s'. assert (Hab : In (a, b) (ss_out s)) by (apply (sc_todo _ _ _ _ _ H); left; reflexivity).
  assert (Eb : b = atom_body Σ Γ a) by exact (sc_body _ _ _ _ _ H a b Hab).
  subst b s'. unfold sproc. cbn [fst snd]. rewrite atom_leaves_eq. fold (akids Σ Γ lvl a).
  destruct (kids_fold Σ Γ lvl ((a, atom_body Σ Γ a) :: todo) (is_somet (atom_body Σ Γ a)) (akids Σ Γ lvl a) s H)
    as (S1 & M1 & K1 & O1 & L1 & P1 & B1).
  set (s1 := fold_left (kid_add Σ (is_somet (atom_body Σ Γ a))) (akids Σ Γ lvl a) s) in *.
  destruct (lpass_spec (ss_map s1) (aleaves Σ Γ lvl a) (ss_st s1) (sc_linvs _ _ S1)) as (LS & LM & LR).
  destruct (SC_finish todo s1 a (atom_body Σ Γ a) (lpass (ss_map s1) None None (aleaves Σ Γ lvl a) (ss_st s1)) S1 K1) as [S2 M2].
  - intros Hb v Ev c Hc. apply (B1 Hb); [rewrite Ev; reflexivity|exact Hc].
  - exact LS.
  - exact LM.
  - exact LR.
  - intros Hb. destruct (st_bad (ss_st s1)) eqn:E; [|reflexivity]. destruct LM as (_ & _ & _ & _ & LB). rewrite (LB E) in Hb. discriminate.
  - split; [exact S2|split; [exact (rmono_trans _ _ _ M1 M2)|split; [cbn; exact O1|split; [exact L1|]]]].
    intros c Hc. unfold pendb, sfind. cbn. fold (sfind s1 c). fold (pendb s1 c). apply P1, Hc.
Qed.

Lemma sproc_fold todo : forall s, SC Σ Γ lvl todo s ->
  let s' := fold_left (sproc Σ lvl) todo s in
  SC Σ Γ lvl [] s' /\ rmono s s'.
Proof.
  induction todo as [|[a b] todo IH]; intros s H s'; subst s'; cbn [fold_left]; [split; [exact H|apply rmono_refl]|].
  destruct (sproc_spec todo s a b H) as (S1 & M1 & _). destruct (IH _ S1) as (S2 & M2).
  split; [exact S2|exact (rmono_trans _ _ _ M1 M2)].
Qed.

Lemma app_decomp {X} (l1 l2 pre post : list X) x : l1 ++ l2 = pre ++ x :: post -> ~ In x l1 ->
  exists pre0, l2 = pre0 ++ x :: post /\ pre = l1 ++ pre0.
Proof.
  revert pre. induction l1 as [|y l1 IH]; intros pre E Hx; cbn in E.
  - exists pre. auto.
  - destruct pre as [|z pre]; cbn in E; injection E as E1 E2.
    + subst. exfalso. apply Hx. left. reflexivity.
    + subst z. destruct (IH pre E2 ltac:(intros h; apply Hx; right; exact h)) as (pre0 & -> & ->). exists pre0. auto.
Qed.

Lemma NoDup_mid3 {X} (l1 l2 l3 : list X) : NoDup (l1 ++ l3) -> NoDup l2 ->
  (forall x, In x l2 -> ~ In x l1 /\ ~ In x l3) -> NoDup (l1 ++ l2 ++ l3).
Proof.
  intros H1 H2 H3. induction l2 as [|y l2 IH]; [exact H1|]. inversion H2 as [|? ? Hy H2']; subst.
  cbn. apply NoDup_mid; [|apply IH; [exact H2'|intros x Hx; apply H3; right; exact Hx]].
  destruct (H3 y (or_introl eq_refl)) as [A B]. rewrite !in_app_iff. tauto.
Qed.

(** The group of a round: the pending atoms of bucket [k] that [P] selects. *)
Lemma bres_group_iff todo s P k g nb a : SC Σ Γ lvl todo s -> bres P (am_bucket (ss_map s) k) = (g, nb) ->
  In a g <-> pendb s a = true /\ snd (akey a) = k /\ P a = true.
Proof.
  intros H Eb. pose proof (bres_group P (am_bucket (ss_map s) k) a) as G. rewrite Eb in G. cbn in G. rewrite G.
  destruct (sc_mwf _ _ _ _ _ H k) as [W1 W2]. rewrite pendb_true. split.
  - intros ((n & Hn) & HP). pose proof (W2 _ _ Hn) as Ek. subst k. split; [exists n|split; [reflexivity|exact HP]].
    apply sm_find_iff; [apply (sc_mwf _ _ _ _ _ H)|exact Hn].
  - intros ((n & Hn) & <- & HP). split; [exists n|exact HP]. apply (sm_find_iff _ _ _ (sc_mwf _ _ _ _ _ H)), Hn.
Qed.

Lemma emit_spec P k s g nb : SC Σ Γ lvl [] s -> bres P (am_bucket (ss_map s) k) = (g, nb) ->
  let ab := map (fun a => (a, atom_body Σ Γ a)) g in
  let se := mksstate (am_put (ss_map s) k nb) (ss_pend s) (ss_npend s - #|g|) (ss_low s) (ab ++ ss_out s) (ss_st s) in
  SC Σ Γ lvl ab se /\ rmono s se.
Proof.
  intros H Eb ab se.
  assert (G := fun a => bres_group_iff [] s P k g nb a H Eb).
  assert (Enb : nb = snd (bres P (am_bucket (ss_map s) k))) by (rewrite Eb; reflexivity).
  assert (F : forall y, sfind se y = match sfind s y with
                                     | Some (p, n) => Some (if eqb (snd (akey y)) k then p && negb (P y) else p, n)
                                     | None => None end).
  { intros y. unfold sfind. cbn [ss_map se]. rewrite Enb. apply sm_find_bres, (sc_mwf _ _ _ _ _ H). }
  assert (Pb : forall y, pendb se y = true <-> pendb s y = true /\ ~ In y g).
  { intros y. rewrite G. unfold pendb. rewrite F. destruct (sfind s y) as [[[|] n]|]; cbn;
      destruct (eqb_spec (snd (akey y)) k) as [Ek|Ek]; cbn; try destruct (P y); cbn; intuition congruence. }
  assert (Fd : forall y, (exists n, sfind se y = Some (false, n)) <-> (exists n, sfind s y = Some (false, n)) \/ In y g).
  { intros y. rewrite G, pendb_true, F. destruct (sfind s y) as [[[|] n]|]; cbn.
    - destruct (eqb_spec (snd (akey y)) k) as [Ek|Ek]; cbn; [destruct (P y) eqn:EP; cbn|].
      + split; [intros _; right; split; [exists n; reflexivity|auto]|intros _; exists n; reflexivity].
      + split; [intros (n' & [=])|intros [(n' & [=])|(_ & _ & [=])]].
      + split; [intros (n' & [=])|intros [(n' & [=])|(_ & h & _)]; contradiction].
    - split; [intros _; left; exists n; reflexivity|intros _; exists n; destruct (eqb _ k); reflexivity].
    - split; [intros (n' & [=])|intros [(n' & [=])|((n' & [=]) & _)]]. }
  assert (Hmg : map fst ab = g) by (unfold ab; rewrite map_map; apply map_id).
  assert (Gn : NoDup g).
  { pose proof (bres_nodup P (am_bucket (ss_map s) k) (proj1 (sc_mwf _ _ _ _ _ H k))) as N. rewrite Eb in N. exact N. }
  assert (Gp : forall y, In y g -> In y (ss_pend s) /\ ~ In y (map fst (ss_out s))) by (intros y Hy; apply (sc_pend _ _ _ _ _ H), G, Hy).
  assert (Mo : rmono s se).
  { split; [|repeat split; cbn; auto; intros x h; exact h]. intros a p n E. rewrite F, E. eexists. reflexivity. }
  split; [|exact Mo]. destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 H8' H9 H10 H11 H11' H12 H13 H14 H15].
  constructor; cbn [se ss_map ss_pend ss_npend ss_low ss_out ss_st].
  - rewrite Enb. apply mwf_put_bres, H1.
  - intros a p n E. rewrite F in E. destruct (sfind s a) as [[p0 n0]|] eqn:E0; [|discriminate]. injection E as _ <-. apply (H2 a p0), E0.
  - intros a. rewrite Pb, H3, map_app, Hmg, in_app_iff. tauto.
  - intros a. rewrite Fd, H4, map_app, Hmg, !in_app_iff. tauto.
  - rewrite map_app, Hmg. apply NoDup_mid3; [exact H5|exact Gn|]. intros y Hy. destruct (Gp y Hy) as [Hp Ho].
    split; [intros Hl; pose proof (H7 y Hl); pose proof (H8 y Hp); congruence|exact Ho].
  - exact H6.
  - exact H7.
  - exact H8.
  - intros a. rewrite map_app, Hmg, in_app_iff. intros [h|h]; [apply H8, (Gp a h)|apply H8', h].
  - rewrite H9. rewrite (length_filter_split (pendb s) (fun y => eqb (snd (akey y)) k && P y)).
    assert (E1 : length (filter (fun y => pendb s y && (eqb (snd (akey y)) k && P y)) (ss_pend s)) = #|g|).
    { symmetry. apply length_same; [exact Gn|apply NoDup_filter, H6|]. intros y. rewrite filter_In, G.
      rewrite !andb_true_iff. split.
      - intros (Hp & Ek & HP). split; [apply H3, Hp|]. split; [exact Hp|split; [apply eqb_iff, Ek|exact HP]].
      - intros (_ & Hp & Ek & HP). split; [exact Hp|split; [apply eqb_iff, Ek|exact HP]]. }
    rewrite E1. replace (length (filter (fun y => pendb s y && negb (eqb (snd (akey y)) k && P y)) (ss_pend s)) + #|g| - #|g|)
      with (length (filter (fun y => pendb s y && negb (eqb (snd (akey y)) k && P y)) (ss_pend s))) by lia.
    f_equal. apply filter_ext. intros y. destruct (pendb se y) eqn:Ey.
    + apply Pb in Ey as [Ey Ng]. rewrite Ey. cbn. destruct (eqb (snd (akey y)) k && P y) eqn:Eh; [|reflexivity].
      exfalso. apply Ng, G. apply andb_true_iff in Eh as [Ek HP]. split; [exact Ey|split; [apply eqb_iff, Ek|exact HP]].
    + destruct (pendb s y) eqn:Ey'; [|reflexivity]. cbn. destruct (eqb (snd (akey y)) k && P y) eqn:Eh; [reflexivity|].
      exfalso. assert (Hh : pendb se y = true) by (apply Pb; split; [exact Ey'|intros Hg; apply G in Hg as (_ & Ek & HP);
        rewrite (proj2 (eqb_iff _ _) Ek), HP in Eh; discriminate]). congruence.
  - intros a b Hin. apply in_app_iff in Hin as [Hin|Hin]; [|apply H10, Hin].
    unfold ab in Hin. apply in_map_iff in Hin as (a' & [= <- <-] & _). reflexivity.
  - intros x Hx. apply in_app_iff. left. exact Hx.
  - unfold ab. apply (NoDup_map_inv fst). rewrite map_map. cbn. rewrite map_id. exact Gn.
  - intros a b Hin Ht c Hc. apply in_app_iff in Hin as [Hin|Hin]; [contradiction|]. apply (known_mono s se c Mo), (H12 a b Hin (fun h => h) c Hc).
  - intros a b Hin Ht l Hl. apply in_app_iff in Hin as [Hin|Hin]; [contradiction|]. apply (recd_mono s se l Mo), (H13 a b Hin (fun h => h) l Hl).
  - intros Hb pre a v post Eo Ht c Hc. destruct (app_decomp _ _ _ _ _ Eo Ht) as (pre0 & Eo0 & ->).
    destruct (H14 Hb pre0 a v post Eo0 (fun h => h) c Hc) as [h|[h|h]]; [left; exact h| |right; right; rewrite map_app, in_app_iff; right; exact h].
    destruct (in_dec latom_eq_dec c g) as [Hg|Hg]; [right; right; rewrite map_app, Hmg, in_app_iff; left; exact Hg|].
    right; left. apply Pb. split; [exact h|exact Hg].
  - exact H15.
Qed.

Lemma sround_spec P k s s' : SC Σ Γ lvl [] s -> sround Σ Γ lvl P k s = Some s' -> SC Σ Γ lvl [] s' /\ rmono s s'.
Proof.
  intros H E. unfold sround in E. destruct (bres P (am_bucket (ss_map s) k)) as [g nb] eqn:Eb.
  destruct g as [|a0 g']; [discriminate|]. injection E as <-.
  destruct (emit_spec P k s (a0 :: g') nb H Eb) as [S1 M1].
  destruct (sproc_fold _ _ S1) as [S2 M2]. split; [exact S2|exact (rmono_trans _ _ _ M1 M2)].
Qed.

Lemma sround2_spec kn s : SC Σ Γ lvl [] s -> SC Σ Γ lvl [] (sround2 Σ Γ lvl kn s) /\ rmono s (sround2 Σ Γ lvl kn s).
Proof.
  intros H. unfold sround2. destruct (sround Σ Γ lvl (gnamed kn) (snd kn) s) as [s1|] eqn:E1; [|split; [exact H|apply rmono_refl]].
  destruct (sround_spec _ _ _ _ H E1) as [S1 M1].
  destruct (sround Σ Γ lvl (gnamed kn) (snd kn) s1) as [s2|] eqn:E2; [|split; [exact S1|exact M1]].
  destruct (sround_spec _ _ _ _ S1 E2) as [S2 M2]. split; [exact S2|exact (rmono_trans _ _ _ M1 M2)].
Qed.

Lemma shyps_spec Γr : forall j s, SC Σ Γ lvl [] s -> SC Σ Γ lvl [] (shyps Σ Γ lvl j Γr s) /\ rmono s (shyps Σ Γ lvl j Γr s).
Proof.
  induction Γr as [|d Γr IH]; intros j s H; cbn [shyps]; [split; [exact H|apply rmono_refl]|].
  destruct (sround Σ Γ lvl (eqb_latom (AHyp j)) (snd (akey (AHyp j))) s) as [s1|] eqn:E1.
  - destruct (sround_spec _ _ _ _ H E1) as [S1 M1]. destruct (IH (S j) _ S1) as [S2 M2]. split; [exact S2|exact (rmono_trans _ _ _ M1 M2)].
  - apply IH, H.
Qed.

Lemma sdecls_spec Σr : forall s, SC Σ Γ lvl [] s -> SC Σ Γ lvl [] (sdecls Σ Γ lvl Σr s) /\ rmono s (sdecls Σ Γ lvl Σr s).
Proof.
  induction Σr as [|[kn d] Σr IH]; intros s H; cbn [sdecls]; destruct (ss_npend s); try (split; [exact H|apply rmono_refl]).
  destruct (sround2_spec kn s H) as [S1 M1]. destruct (IH _ S1) as [S2 M2]. split; [exact S2|exact (rmono_trans _ _ _ M1 M2)].
Qed.

Definition s0 : sstate := mksstate am_empty [] 0 [] [] st_empty.

Lemma SC_s0 : SC Σ Γ lvl [] s0.
Proof.
  constructor; cbn [s0 ss_map ss_pend ss_npend ss_low ss_out ss_st].
  - apply mwf_empty.
  - intros a p n E. unfold sfind in E. cbn in E. discriminate.
  - intros a. unfold pendb, sfind. cbn. split; [discriminate|intros [[] _]].
  - intros a. unfold sfind. cbn. split; [intros (n & [=])|intros [[]|[]]].
  - constructor.
  - constructor.
  - intros a [].
  - intros a [].
  - intros a [].
  - reflexivity.
  - intros a b [].
  - intros x [].
  - constructor.
  - intros a b [].
  - intros a b [].
  - intros _ pre a v post E. destruct pre; discriminate.
  - repeat split; try apply linv_empty.
Qed.

Lemma SC_setst todo s S : SC Σ Γ lvl todo s -> linvs S -> smono (ss_st s) S ->
  (st_bad S = false -> st_bad (ss_st s) = false) -> SC Σ Γ lvl todo (ss_setst s S) /\ rmono s (ss_setst s S).
Proof.
  intros H HL HM HB. assert (Mo : rmono s (ss_setst s S)).
  { split; [intros a' p n E; exists p; exact E|]. destruct HM as (A & B & C & D & E). repeat split; assumption. }
  split; [|exact Mo]. destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 H8' H9 H10 H11 H11' H12 H13 H14 H15].
  constructor; cbn [ss_setst ss_map ss_pend ss_npend ss_low ss_out ss_st].
  1-13: assumption.
  - exact H12.
  - intros a b Hab Ht l Hl. apply (recd_mono s _ l Mo), (H13 a b Hab Ht l Hl).
  - intros Hb. apply H14, HB, Hb.
  - exact HL.
Qed.

(** The goal's leaves: its children known, its other leaves recorded. *)
Definition RC (ls : list leaf) (s : sstate) : Prop :=
  (forall c, In c (leaf_kids ls) -> known s c) /\ (forall l, In l ls -> recd s l).

Lemma RC_mono ls s s' : rmono s s' -> RC ls s -> RC ls s'.
Proof. intros M [A B]. split; [intros c h; apply (known_mono s s' c M), A, h|intros l h; apply (recd_mono s s' l M), B, h]. Qed.

Lemma sroot_spec ls : SC Σ Γ lvl [] (sroot Σ ls) /\ RC ls (sroot Σ ls).
Proof.
  unfold sroot. fold s0.
  destruct (kids_fold Σ Γ lvl [] false (leaf_kids ls) s0 SC_s0) as (S1 & M1 & K1 & _).
  set (s1 := fold_left (kid_add Σ false) (leaf_kids ls) s0) in *.
  destruct (lpass_spec (ss_map s1) ls (ss_st s1) (sc_linvs _ _ S1)) as (LS & LM & LR).
  destruct (SC_setst [] s1 _ S1 LS LM) as [S2 M2].
  - intros Hb. destruct (st_bad (ss_st s1)) eqn:E; [|reflexivity]. destruct LM as (_ & _ & _ & _ & LB). rewrite (LB E) in Hb. discriminate.
  - split; [exact S2|split].
    + intros c h. apply (known_mono s1 _ c M2), K1, h.
    + intros l h. rewrite recd_eq. apply LR, h.
Qed.

Theorem sweep_spec ls : SC Σ Γ lvl [] (sweep Σ Γ lvl ls) /\ RC ls (sweep Σ Γ lvl ls).
Proof.
  unfold sweep. destruct (sroot_spec ls) as [S0 R0].
  destruct (shyps_spec Γ 0 _ S0) as [S1 M1]. destruct (sdecls_spec Σ _ S1) as [S2 M2].
  split; [exact S2|exact (RC_mono _ _ _ (rmono_trans _ _ _ M1 M2) R0)].
Qed.

End Steps.

(** ** 8. The program *)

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

Lemma lazy_checks_eq bad ng code fok : lazy_checks bad ng code fok = negb bad && iscoped ng 0 code && fok.
Proof. reflexivity. Qed.

Lemma low_body Σ Γ a : low_kind a = true -> atom_body Σ Γ a = None.
Proof. destruct a; cbn; congruence. Qed.

Lemma inert_body Σ Γ lvl a : inert Σ Γ lvl a = true -> atom_body Σ Γ a = None.
Proof. unfold inert. destruct (atom_body Σ Γ a); [discriminate|reflexivity]. Qed.

Section ProgOk.
Variables (Σ : E.global_declarations) (Γ : E.context) (t : T.term) (s : sstate).
Local Abbreviation lvl := (front_level Σ).
Hypothesis HS : SC Σ Γ lvl [] s.
Hypothesis HR : RC (leaves_at lvl Σ 0 t) s.
Local Abbreviation P := (prog_of_sweep s Σ Γ lazy_policy t).
Hypothesis Hok : lp_ok P = true.

Local Abbreviation U := (sunres s).
Local Abbreviation ab := (map (fun a => (a, @None T.term)) (U ++ ss_low s) ++ ss_out s).
Local Abbreviation Ls := (lp_lists P).
Local Abbreviation tb := (lp_tb P).

Lemma po_unres : U = filter (pendb s) (ss_pend s).
Proof.
  unfold sunres. pose proof (sc_npend _ _ _ _ _ HS) as E. destruct (ss_npend s); [|reflexivity].
  symmetry in E. apply length_zero_iff_nil in E. rewrite E. reflexivity.
Qed.

Lemma po_checks : st_bad (ss_st s) = false /\ forallb (inert Σ Γ lvl) U = true /\
  iscoped (gidx_of_nat (lp_ng P)) 0 (lp_code P) = true /\
  forallb (fun x => match snd x with Some v => fixok_at lvl Σ v | None => true end) ab = true.
Proof.
  pose proof Hok as H. cbn [prog_of_sweep lp_ok] in H. rewrite lazy_checks_eq in H.
  apply andb_true_iff in H as [[H1 H2]%andb_true_iff H3]. apply negb_true_iff, orb_false_iff in H1 as [H1 H1'].
  apply negb_false_iff in H1'. auto.
Qed.

Lemma po_atoms : l_atoms Ls = U ++ ss_low s ++ map fst (ss_out s).
Proof. change (l_atoms Ls) with (map fst ab). rewrite map_app, map_map. cbn. rewrite map_id, <- app_assoc. reflexivity. Qed.

Lemma po_ng : lp_ng P = length ab. Proof. reflexivity. Qed.

Lemma po_ab_atoms : map fst ab = l_atoms Ls. Proof. reflexivity. Qed.

Lemma po_known a : known s a <-> In a (l_atoms Ls).
Proof.
  rewrite po_atoms, po_unres, (known_iff _ _ _ _ _ a HS), !in_app_iff, filter_In. split.
  - intros [Hp|[Hl|Ho]]; [|right; left; exact Hl|right; right; exact Ho].
    destruct (in_dec latom_eq_dec a (map fst (ss_out s))) as [Ho|Ho]; [right; right; exact Ho|].
    left. split; [exact Hp|]. apply (sc_pend _ _ _ _ _ HS). auto.
  - intros [[Hp _]|[Hl|Ho]]; auto.
Qed.

Lemma po_unres_pend a : In a U -> pendb s a = true /\ In a (ss_pend s) /\ ~ In a (ss_low s) /\ ~ In a (map fst (ss_out s)).
Proof.
  rewrite po_unres, filter_In. intros [Hp Hb]. split; [exact Hb|split; [exact Hp|split]].
  - intros Hl. exact (low_not_pend _ _ _ _ _ a HS Hl Hp).
  - apply (sc_pend _ _ _ _ _ HS), Hb.
Qed.

Lemma po_nodup : NoDup (l_atoms Ls).
Proof.
  rewrite po_atoms. apply NoDup_app.
  - rewrite po_unres. apply NoDup_filter, (sc_pnodup _ _ _ _ _ HS).
  - apply (sc_nodup _ _ _ _ _ HS).
  - intros a Ha. destruct (po_unres_pend a Ha) as (_ & _ & A & B). rewrite in_app_iff. tauto.
Qed.

Lemma combine_map_r {X Y} (f : X -> Y) l : combine l (map f l) = map (fun x => (x, f x)) l.
Proof. induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma po_ncs : l_nctors Ls = map (ccount_at (ss_map s)) (l_atoms Ls).
Proof. reflexivity. Qed.

Lemma po_lists_wf : lists_wf Ls.
Proof.
  assert (Hcnt : Forall (fun x => length (sctors (fst x) (snd x)) = snd x) (combine (l_atoms Ls) (l_nctors Ls))).
  { rewrite po_ncs, combine_map_r. apply Forall_map, Forall_forall. intros a Ha. cbn [fst snd].
    destruct a as [| | |i u]; [| | |apply length_sctors_AInd].
    all: apply po_known in Ha; unfold known, sfind in Ha; unfold ccount_at;
         destruct (sm_find (ss_map s) _) as [[p n]|] eqn:E; [|congruence];
         pose proof (sc_cnt _ _ _ _ _ HS _ p n E) as En; cbn in En |- *; subst n; reflexivity. }
  split.
  - apply po_nodup.
  - rewrite po_ncs, length_map. reflexivity.
  - exact Hcnt.
  - assert (Hl : length (sstruct (l_atoms Ls) (l_nctors Ls)) = nstruct Ls)
      by (apply length_sstruct; [rewrite po_ncs, length_map; reflexivity|exact Hcnt]).
    change (l_ctors Ls) with (sstruct (l_atoms Ls) (l_nctors Ls) ++ fst (st_ctors (ss_st s))).
    rewrite <- Hl, skipn_app, Nat.sub_diag, skipn_all. reflexivity.
Qed.

Lemma po_body_ab a b : In (a, b) ab -> b = atom_body Σ Γ a.
Proof.
  intros H. apply in_app_iff in H as [H|H]; [|apply (sc_body _ _ _ _ _ HS), H].
  apply in_map_iff in H as (a' & [= <- <-] & H). apply in_app_iff in H as [H|H].
  - destruct po_checks as (_ & Hu & _). rewrite forallb_forall in Hu. symmetry. apply inert_body with lvl, Hu, H.
  - symmetry. apply low_body, (sc_lowk _ _ _ _ _ HS), H.
Qed.

Lemma po_body g : lp_body P g = match nth_error ab (gidx_to_nat g) with Some x => snd x | None => None end.
Proof. cbn [prog_of_sweep lp_body]. rewrite get_or_of, nth_error_map. destruct (nth_error _ (gidx_to_nat g)); reflexivity. Qed.

Lemma po_atom_of g : tb_atom_of tb g = match nth_error ab (gidx_to_nat g) with Some x => fst x | None => AHyp 0 end.
Proof.
  change tb with (lazy_tables Ls). rewrite (tb_atom_of_nth Ls). rewrite <- po_ab_atoms, nth_error_map.
  destruct (nth_error ab (gidx_to_nat g)); reflexivity.
Qed.

Lemma po_gcode g : lp_gcode P g = match lp_body P g with Some v => trans_at Σ tb lvl lazy_policy 0 v | None => Irel 0 end.
Proof.
  rewrite po_body. cbn [prog_of_sweep lp_gcode]. rewrite get_or_of, !nth_error_map.
  destruct (nth_error _ (gidx_to_nat g)) as [[a [v|]]|]; cbn; rewrite ?Thunk.force_delay, ?Thunk.force_pure; reflexivity.
Qed.

Lemma po_nth_body (g : nat) a b : nth_error ab g = Some (a, b) -> b = atom_body Σ Γ a.
Proof. intros E. apply po_body_ab. eapply nth_error_In, E. Qed.

(** A recorded non-atom leaf is a member. *)
Lemma po_recd l : recd s l -> l <> Lbad -> (forall a, l <> Latom a) -> tbl_mem Ls l.
Proof.
  intros H Hb Ha. destruct l as [a|i k u|i b|u o|p|]; cbn [recd tbl_mem] in H |- *.
  - exfalso. exact (Ha a eq_refl).
  - change (l_ctors Ls) with (sstruct (l_atoms Ls) (l_nctors Ls) ++ fst (st_ctors (ss_st s))). apply in_app_iff.
    destruct H as [H|H]; [left|right; exact H].
    unfold ccount in H. destruct (sm_find (ss_map s) (AInd i u)) as [[p n]|] eqn:E; [|lia].
    assert (Hin : In (AInd i u) (l_atoms Ls)) by (apply po_known; unfold known, sfind; rewrite E; discriminate).
    unfold sstruct. apply in_concat. exists (sctors (AInd i u) n). split.
    + apply in_map_iff. exists (AInd i u, n). split; [reflexivity|]. rewrite po_ncs, combine_map_r. apply in_map_iff.
      exists (AInd i u). split; [|exact Hin]. unfold ccount_at, sfind. rewrite E. reflexivity.
    + cbn. apply in_map_iff. exists k. split; [reflexivity|]. apply in_seq. lia.
  - exact H.
  - exact H.
  - exact H.
  - contradiction.
Qed.

Lemma po_nobad : ~ recd s Lbad.
Proof. cbn. destruct po_checks as [Hb _]. congruence. Qed.

Lemma po_mem_goal l : In l (leaves_at lvl Σ 0 t) -> tbl_mem Ls l.
Proof.
  intros H. destruct HR as [HK HL]. destruct l as [a| | | | |]; [apply po_known, HK, leaf_kids_in, H|..].
  all: apply po_recd; [apply HL, H|intros E; apply po_nobad; try rewrite <- E; apply HL, H|intros ? [=]].
Qed.

Lemma po_out a v : In a (l_atoms Ls) -> atom_body Σ Γ a = Some v -> In (a, Some v) (ss_out s).
Proof.
  rewrite po_atoms, !in_app_iff. intros [H|[H|H]] Hv.
  - destruct po_checks as (_ & Hu & _). rewrite forallb_forall in Hu. rewrite (inert_body _ _ lvl a (Hu a H)) in Hv. discriminate.
  - rewrite (low_body Σ Γ a (sc_lowk _ _ _ _ _ HS a H)) in Hv. discriminate.
  - apply in_map_iff in H as ([a' b] & E & H). cbn in E. subst a'.
    rewrite (sc_body _ _ _ _ _ HS a b H), Hv in H. exact H.
Qed.

Lemma po_mem_body a v l : tbl_mem Ls (Latom a) -> atom_body Σ Γ a = Some v -> In l (leaves_at lvl Σ 0 v) -> tbl_mem Ls l.
Proof.
  intros Ha Hv Hl. pose proof (po_out a v Ha Hv) as Ho.
  assert (Hl' : In l (aleaves Σ Γ lvl a)) by (unfold aleaves; rewrite Hv; apply in_app_iff; left; exact Hl).
  destruct l as [c| | | | |];
    [apply po_known; apply (sc_kids _ _ _ _ _ HS a (Some v) Ho (fun h => h)); apply (body_kids_in Σ Γ lvl a v c Hv Hl)|..].
  all: apply po_recd; [apply (sc_leaves _ _ _ _ _ HS a (Some v) Ho (fun h => h)), Hl'
       |intros E; apply po_nobad; try rewrite <- E; apply (sc_leaves _ _ _ _ _ HS a (Some v) Ho (fun h => h)), Hl'
       |intros ? [=]].
Qed.

Lemma po_atom_lt a : tbl_mem Ls (Latom a) -> gidx_to_nat (tb_atom tb a) < lp_ng P.
Proof. intros H. change tb with (lazy_tables Ls). rewrite po_ng, <- (length_map fst ab), po_ab_atoms. apply tb_atom_lt, H. Qed.

Lemma po_atom_idx (g : nat) a b : nth_error ab g = Some (a, b) -> tb_atom tb a = gidx_of_nat g.
Proof.
  intros E. change tb with (lazy_tables Ls). rewrite tb_atom_mem.
  - f_equal. apply (index_of_nodup _ eqb_latom_iff); [apply po_nodup|].
    rewrite <- po_ab_atoms, nth_error_map, E. reflexivity.
  - rewrite <- po_ab_atoms. apply in_map_iff. exists (a, b). split; [reflexivity|eapply nth_error_In, E].
Qed.

Lemma po_body_atom a : tbl_mem Ls (Latom a) -> lp_body P (tb_atom tb a) = atom_body Σ Γ a.
Proof.
  intros Ha. cbn [tbl_mem] in Ha. rewrite <- po_ab_atoms in Ha. apply in_map_iff in Ha as ([a' b] & E & Hab). cbn in E. subst a'.
  apply In_nth_error in Hab as (g & Eg).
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

Lemma nth_error_firstn_skipn {X} (l : list X) i x : nth_error l i = Some x -> l = firstn i l ++ x :: skipn (S i) l.
Proof.
  revert i. induction l as [|y l IH]; intros [|i] E; cbn in E |- *; try discriminate.
  - injection E as ->. reflexivity.
  - f_equal. apply IH, E.
Qed.

Lemma index_of_firstn {X} (eqa : X -> X -> bool) (Heq : forall a b, eqa a b = true <-> a = b) x l g :
  In x (firstn g l) -> index_of eqa x l < g.
Proof.
  revert g. induction l as [|y l IH]; intros g H; destruct g as [|g]; cbn in H; try contradiction.
  destruct H as [<-|H]; cbn.
  - rewrite (proj2 (Heq y y) eq_refl). lia.
  - destruct (eqa x y); [lia|]. specialize (IH g H). lia.
Qed.

(** E1: a δ body's leaves are fine against the atoms older than its
    own, by the sweep's construction (no check). *)
Lemma po_body_LA g v : lp_body P g = Some v ->
  Forall (LA tb (fun g' => gidx_to_nat g' < gidx_to_nat g)) (leaves_at lvl Σ 0 v).
Proof.
  intros Hv. pose proof Hv as Hv'. rewrite po_body in Hv'.
  destruct (nth_error ab (gidx_to_nat g)) as [[a b]|] eqn:E; cbn in Hv'; [subst b|discriminate].
  set (n0 := length (U ++ ss_low s)).
  assert (Hge : n0 <= gidx_to_nat g).
  { destruct (Nat.le_gt_cases n0 (gidx_to_nat g)) as [h|h]; [exact h|]. exfalso.
    rewrite nth_error_app1 in E by (rewrite length_map; exact h). apply nth_error_map_some in E as (x & _ & [=]). }
  rewrite nth_error_app2 in E by (rewrite length_map; exact Hge). rewrite length_map in E. fold n0 in E.
  set (i := gidx_to_nat g - n0) in E.
  pose proof (nth_error_firstn_skipn (ss_out s) i (a, Some v) E) as Eo.
  assert (Hi : length (firstn i (ss_out s)) = i).
  { apply firstn_length_le. assert (h : nth_error (ss_out s) i <> None) by congruence. apply nth_error_Some in h. lia. }
  destruct po_checks as (Hb & _).
  pose proof (sc_order _ _ _ _ _ HS Hb _ a v _ Eo (fun h => h)) as Ho.
  assert (Hv0 : atom_body Σ Γ a = Some v) by (symmetry; apply (sc_body _ _ _ _ _ HS a (Some v)); rewrite Eo; apply in_app_iff; right; left; reflexivity).
  assert (Hpre : firstn (gidx_to_nat g) (l_atoms Ls) = U ++ ss_low s ++ map fst (firstn i (ss_out s))).
  { rewrite po_atoms, app_assoc. replace (gidx_to_nat g) with (length (U ++ ss_low s) + i) by (fold n0; lia).
    rewrite firstn_app_2, <- firstn_map, <- app_assoc. reflexivity. }
  assert (Hkid : forall c, In (Latom c) (leaves_at lvl Σ 0 v) -> gidx_to_nat (tb_atom tb c) < gidx_to_nat g).
  { intros c Hc. pose proof (body_kids_in Σ Γ lvl a v c Hv0 Hc) as Hk.
    assert (Hm : In c (l_atoms Ls)) by (apply po_known, (sc_kids _ _ _ _ _ HS a (Some v)); [rewrite Eo; apply in_app_iff; right; left; reflexivity|intros []|exact Hk]).
    change tb with (lazy_tables Ls). rewrite tb_atom_mem, gidx_to_of by exact Hm.
    apply (index_of_firstn _ eqb_latom_iff). rewrite Hpre, !in_app_iff.
    destruct (Ho c Hk) as [h|[h|h]]; [right; left; exact h| |right; right; exact h].
    left. rewrite po_unres, filter_In. split; [|exact h]. apply (sc_pend _ _ _ _ _ HS), h. }
  apply Forall_forall. intros l Hl. destruct l; cbn; auto; [apply Hkid, Hl|].
  apply po_nobad. apply (sc_leaves _ _ _ _ _ HS a (Some v)); [rewrite Eo; apply in_app_iff; right; left; reflexivity|intros []|].
  unfold aleaves. rewrite Hv0. apply in_app_iff. left. exact Hl.
Qed.

(** E1: a δ body's code mentions only older atoms (no check). *)
Lemma po_below g v : lp_body P g = Some v -> forall g', In g' (atoms_of (lp_gcode P g)) -> gidx_to_nat g' < gidx_to_nat g.
Proof.
  intros Hv g' Hg'. rewrite po_gcode, Hv in Hg'.
  exact (code_atoms Σ tb (fun g' => gidx_to_nat g' < gidx_to_nat g) lvl lazy_policy v 0 (po_body_LA g v Hv) g' Hg').
Qed.

Lemma po_body_lt g v : lp_body P g = Some v -> gidx_to_nat g < lp_ng P.
Proof.
  intros Hv. rewrite po_body in Hv. rewrite po_ng.
  destruct (nth_error ab (gidx_to_nat g)) eqn:E; [|discriminate]. apply nth_error_Some. congruence.
Qed.

(** E2: a δ slot's code is scoped, proved once ([LazyFrontTotal.code_ok]
    from [po_body_LA] and the [fixok_at] check) rather than checked per
    slot: the codes are suspensions, built on force. *)
Lemma po_scoped g v : lp_body P g = Some v -> iscoped (gidx_of_nat (lp_ng P)) 0 (lp_gcode P g) = true.
Proof.
  intros Hv. rewrite po_gcode, Hv.
  assert (Hf : fixok_at lvl Σ v = true).
  { pose proof Hv as Hv'. rewrite po_body in Hv'.
    destruct (nth_error ab (gidx_to_nat g)) as [[a b]|] eqn:E; cbn in Hv'; [subst b|discriminate].
    destruct po_checks as (_ & _ & _ & Hc). rewrite forallb_forall in Hc.
    exact (Hc (a, Some v) (nth_error_In _ _ E)). }
  pose proof (po_body_lt g v Hv) as Hlt.
  destruct (code_ok Σ tb (fun g' => gidx_to_nat g' < lp_ng P) lvl lazy_policy v 0) as (A1 & A2 & A3); [|exact Hf|].
  - pose proof (po_body_LA g v Hv) as HL. rewrite Forall_forall in HL |- *. intros l Hl. specialize (HL l Hl).
    destruct l; cbn [LA LOK] in HL |- *; auto. lia.
  - unfold iscoped. rewrite A1, A2. cbn. apply forallb_forall. intros g' Hg'.
    rewrite gidx_ltb_of_nat. apply Nat.ltb_lt, A3, Hg'.
Qed.

Lemma po_ctor i k u : tbl_mem Ls (Lctor i k u) ->
  cr_ind (lp_rd P) (tb_ctor tb i k u) = tb_ind tb i false /\ cr_c (lp_rd P) (tb_ctor tb i k u) = k /\
  mr_npars (lp_mr P) (tb_ctor tb i k u) = fst (ctor_shape Σ (i, k, u)) /\
  mr_arity (lp_mr P) (tb_ctor tb i k u) = snd (ctor_shape Σ (i, k, u)).
Proof.
  intros H. cbn [tbl_mem] in H.
  assert (E : nth_error (l_ctors Ls) (gidx_to_nat (tb_ctor tb i k u)) = Some (i, k, u))
    by (change tb with (lazy_tables Ls); apply (tb_ctor_nth Ls po_lists_wf), H).
  change (lp_rd P) with (lazy_readings Ls tb). change (lp_mr P) with (lazy_mreadings Σ Ls (lazy_readings Ls tb)).
  unfold lazy_mreadings. rewrite (mreadings_list Σ Ls po_lists_wf).
  cbn [lazy_readings cr_ind cr_c mr_npars mr_arity mr_shape]. rewrite !get_or_of, !nth_error_map, E. cbn. auto.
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

Theorem prog_of_sweep_facts : front_facts Σ Γ t P.
Proof.
  split.
  - reflexivity.
  - reflexivity.
  - rewrite po_ng, <- po_ab_atoms, length_map. reflexivity.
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
    split; [reflexivity|]. apply (po_scoped g v Hv).
  - intros g Hg. rewrite po_delta in Hg. destruct (lp_body P g) as [v|] eqn:Hv; [|discriminate].
    apply Forall_forall. intros g' Hg'. change (lp_glob P g) with (strip (lp_gcode P g)) in Hg'.
    rewrite atoms_of_strip in Hg'. apply (po_below g v Hv), Hg'.
  - apply po_nodup.
  - apply po_mem_goal.
  - apply po_mem_body.
  - intros l H. change tb with (lazy_tables Ls). apply (tbl_mem_inv Ls po_lists_wf), H.
  - apply po_atom_lt.
  - intros g Hg. rewrite po_atom_of. rewrite po_ng in Hg.
    destruct (nth_error ab (gidx_to_nat g)) as [[a b]|] eqn:E; [|apply nth_error_None in E; lia]. cbn [fst].
    split; [cbn [tbl_mem]; rewrite <- po_ab_atoms; apply in_map_iff; exists (a, b); split; [reflexivity|eapply nth_error_In, E]|].
    rewrite (po_atom_idx _ a b E). apply gidx_of_to.
  - intros a H. rewrite po_delta, po_body_atom by exact H. reflexivity.
  - intros g Hg. rewrite po_delta, po_body_eq. destruct (Nat.ltb_spec (gidx_to_nat g) (lp_ng P)); [lia|reflexivity].
  - intros a v Ha Hv. rewrite po_glob, po_body_atom, Hv by exact Ha. reflexivity.
  - intros i b j c Hi Hj E. change tb with (lazy_tables Ls) in E.
    pose proof (tbl_mem_inv Ls po_lists_wf _ Hi) as Ii. pose proof (tbl_mem_inv Ls po_lists_wf _ Hj) as Ij. cbn [leaf_inv] in Ii, Ij.
    rewrite E in Ii. rewrite Ii in Ij. injection Ij. auto.
  - intros i k u H. destruct (po_ctor i k u H) as (A & B & _). auto.
  - apply po_proj.
Qed.

End ProgOk.

Lemma mk_lazy_prog_eq Σ Γ π t :
  mk_lazy_prog Σ Γ π t = prog_of_sweep (sweep Σ Γ (front_level Σ) (leaves_at (front_level Σ) Σ 0 t)) Σ Γ π t.
Proof. rewrite mk_lazy_prog_ix, leaves_acc_nil. reflexivity. Qed.

Lemma lazy_front_eq p Σ Γ t : lazy_front p Σ Γ t =
  let P := prog_of_sweep (sweep Σ Γ (front_level Σ) (leaves_at (front_level Σ) Σ 0 t)) Σ Γ lazy_policy t in
  if lp_ok P then Some P else None.
Proof. unfold lazy_front. rewrite mk_lazy_prog_eq. reflexivity. Qed.

(** The front end satisfies its interface. *)
Theorem lazy_front_facts : forall p Σ Γ t P, lazy_front p Σ Γ t = Some P -> front_facts Σ Γ t P.
Proof.
  intros p Σ Γ t P H. rewrite lazy_front_eq in H. cbv zeta in H.
  destruct (sweep_spec Σ Γ (front_level Σ) (leaves_at (front_level Σ) Σ 0 t)) as [HS HR].
  revert H HS HR. generalize (sweep Σ Γ (front_level Σ) (leaves_at (front_level Σ) Σ 0 t)). intros s H HS HR.
  destruct (lp_ok (prog_of_sweep s Σ Γ lazy_policy t)) eqn:Hok; [|discriminate]. injection H as <-.
  apply prog_of_sweep_facts; assumption.
Qed.

(** ** 9. Provenance (for the totality, [LazyFrontEnv]): an atom's entry
    never changes but by a round's resolution; a new pending atom is a
    child met unknown. *)

Lemma kid_add_entry Σ hb s c x e : sfind s x = Some e -> sfind (kid_add Σ hb s c) x = Some e.
Proof.
  intros E. unfold kid_add. destruct (sm_find (ss_map s) c) as [[[|] n]|] eqn:Ec; [exact E|destruct (_ || _); exact E|].
  destruct (low_kind c); unfold sfind; cbn; rewrite sm_find_add; destruct (eqb_latom x c) eqn:Exc; try exact E.
  all: apply eqb_latom_iff in Exc; subst; unfold sfind in E; congruence.
Qed.

Lemma kid_add_new Σ hb s c x : pendb (kid_add Σ hb s c) x = true -> pendb s x = true \/ (x = c /\ sfind s x = None).
Proof.
  unfold kid_add. destruct (sm_find (ss_map s) c) as [[[|] n]|] eqn:Ec; [auto|destruct (_ || _); [auto|]|].
  - unfold pendb, sfind. cbn. auto.
  - unfold pendb, sfind. destruct (low_kind c); cbn; rewrite sm_find_add; destruct (eqb_latom x c) eqn:Exc; intros H.
    + discriminate.
    + left. exact H.
    + apply eqb_latom_iff in Exc. subst. right. split; [reflexivity|exact Ec].
    + left. exact H.
Qed.

Lemma kids_fold_entry Σ hb cs : forall s x e, sfind s x = Some e -> sfind (fold_left (kid_add Σ hb) cs s) x = Some e.
Proof. induction cs as [|c cs IH]; intros s x e E; cbn; [exact E|]. apply IH, kid_add_entry, E. Qed.

Lemma kids_fold_new Σ hb cs : forall s x, pendb (fold_left (kid_add Σ hb) cs s) x = true ->
  pendb s x = true \/ (In x cs /\ sfind s x = None).
Proof.
  induction cs as [|c cs IH]; intros s x H; cbn in H; [auto|].
  destruct (IH _ _ H) as [H1|[H1 H2]].
  - destruct (kid_add_new Σ hb s c x H1) as [h|[-> h]]; [auto|right; split; [left; reflexivity|exact h]].
  - destruct (sfind s x) as [e|] eqn:E; [|right; split; [right; exact H1|reflexivity]].
    rewrite (kid_add_entry Σ hb s c x e E) in H2. discriminate.
Qed.

Lemma sproc_entry Σ lvl s ab x e : sfind s x = Some e -> sfind (sproc Σ lvl s ab) x = Some e.
Proof. intros E. unfold sproc. unfold sfind. cbn. apply kids_fold_entry, E. Qed.

Lemma sproc_new Σ lvl s a b x : pendb (sproc Σ lvl s (a, b)) x = true ->
  pendb s x = true \/ (In x (atom_kids Σ a (atom_leaves Σ lvl a b)) /\ sfind s x = None).
Proof. unfold sproc. cbn [fst snd]. intros H. apply (kids_fold_new Σ (is_somet b) _ s x). exact H. Qed.

Lemma lstep_bad M S l : l <> Lbad -> st_bad (lstep M S l) = st_bad S.
Proof.
  intros H. destruct l as [a|i k u|i b|u o|p|]; cbn [lstep]; try reflexivity; [|congruence].
  destruct (Nat.ltb k (ccount M i u)); reflexivity.
Qed.

Lemma lpass_bad M ls S : (forall l, In l ls -> l <> Lbad) -> st_bad (lpass M None None ls S) = st_bad S.
Proof.
  intros H. rewrite lpass_eq by discriminate. revert S. induction ls as [|l ls IH]; intros S; cbn; [reflexivity|].
  rewrite IH by (intros; apply H; right; assumption). apply lstep_bad, H. left. reflexivity.
Qed.

Lemma kids_fold_bad Σ hb cs : forall s, st_bad (ss_st (fold_left (kid_add Σ hb) cs s)) = false -> st_bad (ss_st s) = false.
Proof.
  induction cs as [|c cs IH]; intros s H; cbn in H; [exact H|]. apply IH in H.
  unfold kid_add in H. destruct (sm_find (ss_map s) c) as [[[|] n]|]; [exact H|destruct (_ || _); [exact H|discriminate]|].
  destruct (low_kind c); exact H.
Qed.

Lemma sproc_fold_new Σ lvl todo : forall s x, pendb (fold_left (sproc Σ lvl) todo s) x = true ->
  pendb s x = true \/ ((exists a b, In (a, b) todo /\ In x (atom_kids Σ a (atom_leaves Σ lvl a b))) /\ sfind s x = None).
Proof.
  induction todo as [|[a b] todo IH]; intros s x H; cbn in H; [auto|].
  destruct (IH _ _ H) as [H1|[(a' & b' & Hin & Hk) H2]].
  - destruct (sproc_new Σ lvl s a b x H1) as [h|[Hk h]]; [auto|right; split; [exists a, b; split; [left; reflexivity|exact Hk]|exact h]].
  - destruct (sfind s x) as [e|] eqn:E; [|right; split; [exists a', b'; split; [right; exact Hin|exact Hk]|reflexivity]].
    rewrite (sproc_entry Σ lvl s (a, b) x e E) in H2. discriminate.
Qed.

Lemma sproc_fold_entry Σ lvl todo : forall s x e, sfind s x = Some e -> sfind (fold_left (sproc Σ lvl) todo s) x = Some e.
Proof. induction todo as [|ab todo IH]; intros s x e E; cbn; [exact E|]. apply IH, sproc_entry, E. Qed.

(** A round's emission keeps every entry, and its group is no longer pending. *)
Lemma emit_entry s P k g nb pend n low out st x e : mwf (ss_map s) -> bres P (am_bucket (ss_map s) k) = (g, nb) ->
  sfind s x = Some e -> exists p, sfind (mksstate (am_put (ss_map s) k nb) pend n low out st) x = Some (p, snd e).
Proof.
  intros HW Eb E. assert (Enb : nb = snd (bres P (am_bucket (ss_map s) k))) by (rewrite Eb; reflexivity).
  unfold sfind. cbn. rewrite Enb, sm_find_bres by exact HW. fold (sfind s x). rewrite E. destruct e as [p0 n0]. eexists. reflexivity.
Qed.

Lemma emit_none s P k g nb pend n low out st x : mwf (ss_map s) -> bres P (am_bucket (ss_map s) k) = (g, nb) ->
  sfind (mksstate (am_put (ss_map s) k nb) pend n low out st) x = None -> sfind s x = None.
Proof.
  intros HW Eb E. destruct (sfind s x) as [e|] eqn:Ex; [|reflexivity].
  destruct (emit_entry s P k g nb pend n low out st x e HW Eb Ex) as (p & E'). congruence.
Qed.

Lemma emit_pendb Σ Γ lvl s P k g nb pend n low out st x : SC Σ Γ lvl [] s -> bres P (am_bucket (ss_map s) k) = (g, nb) ->
  pendb (mksstate (am_put (ss_map s) k nb) pend n low out st) x = true -> pendb s x = true /\ ~ In x g.
Proof.
  intros H Eb Hx. assert (G := bres_group_iff Σ Γ lvl [] s P k g nb x H Eb).
  assert (Enb : nb = snd (bres P (am_bucket (ss_map s) k))) by (rewrite Eb; reflexivity).
  unfold pendb, sfind in Hx. cbn in Hx. rewrite Enb, (sm_find_bres _ _ _ _ (sc_mwf _ _ _ _ _ H)) in Hx.
  fold (sfind s x) in Hx. unfold pendb. destruct (sfind s x) as [[p n']|]; [|discriminate].
  destruct (eqb_spec (snd (akey x)) k) as [Ek|Ek].
  - destruct p, (P x) eqn:EP; cbn in Hx; try discriminate. split; [reflexivity|]. rewrite G. intros (_ & _ & h). congruence.
  - destruct p; [|discriminate]. split; [reflexivity|]. rewrite G. intros (_ & h & _). contradiction.
Qed.

Lemma kid_add_out' Σ hb s c : ss_out (kid_add Σ hb s c) = ss_out s.
Proof. unfold kid_add. destruct (sm_find (ss_map s) c) as [[[|] n]|]; [reflexivity|destruct (_ || _); reflexivity|destruct (low_kind c); reflexivity]. Qed.

Lemma sproc_out Σ lvl s ab : ss_out (sproc Σ lvl s ab) = ss_out s.
Proof.
  unfold sproc. cbn. generalize s. induction (atom_kids Σ (fst ab) (atom_leaves Σ lvl (fst ab) (snd ab))) as [|c cs IH]; intros s0; cbn; [reflexivity|].
  rewrite IH. apply kid_add_out'.
Qed.

Lemma sproc_fold_out Σ lvl todo : forall s, ss_out (fold_left (sproc Σ lvl) todo s) = ss_out s.
Proof. induction todo as [|ab todo IH]; intros s; cbn; [reflexivity|]. rewrite IH. apply sproc_out. Qed.

(** A round's outcome, unfolded. *)
Lemma sround_some Σ Γ lvl P k s s' : sround Σ Γ lvl P k s = Some s' ->
  exists g nb, bres P (am_bucket (ss_map s) k) = (g, nb) /\ g <> [] /\
  s' = fold_left (sproc Σ lvl) (map (fun a => (a, atom_body Σ Γ a)) g)
         (mksstate (am_put (ss_map s) k nb) (ss_pend s) (ss_npend s - #|g|) (ss_low s)
                   (map (fun a => (a, atom_body Σ Γ a)) g ++ ss_out s) (ss_st s)).
Proof.
  unfold sround. destruct (bres P (am_bucket (ss_map s) k)) as [g nb] eqn:Eb. intros E.
  exists g, nb. split; [reflexivity|]. destruct g as [|a0 g']; [discriminate|]. injection E as <-. split; [discriminate|reflexivity].
Qed.

Lemma sround_none Σ Γ lvl P k s : SC Σ Γ lvl [] s -> sround Σ Γ lvl P k s = None ->
  forall a, pendb s a = true -> snd (akey a) = k -> P a = true -> False.
Proof.
  intros H E a Hp Hk HP. unfold sround in E. destruct (bres P (am_bucket (ss_map s) k)) as [g nb] eqn:Eb.
  destruct g; [|discriminate]. apply (proj2 (bres_group_iff Σ Γ lvl [] s P k [] nb a H Eb)). auto.
Qed.

Lemma pend_not_out todo Σ Γ lvl s a : SC Σ Γ lvl todo s -> In a (map fst (ss_out s)) -> pendb s a = false.
Proof. intros H Ho. destruct (pendb s a) eqn:E; [|reflexivity]. apply (sc_pend _ _ _ _ _ H) in E as [_ h]. contradiction. Qed.

(** E1: the constructor membership test is sound. *)
Lemma ctor_memb_sound P i n u : ctor_memb P i n u = true -> In (i, n, u) (l_ctors (lp_lists P)).
Proof.
  unfold ctor_memb. rewrite (lp_ix_eq P). cbn [lindex_of ix_carr]. rewrite arr_get_of.
  destruct (nth_error (l_ctors (lp_lists P)) _) as [y|] eqn:E; [|discriminate].
  intros H. apply eq_ctor_iff in H. subst y. eapply nth_error_In, E.
Qed.
