(** * ILLazyInv.v — the invariant of the tree evaluator's values (R7c, DESIGN §20 C50)

    [twf v]: the value [v] is one the evaluator ([ILLazyMachine]) builds
    from well-formed inputs.  It records

    - the scoping of the code a value holds (closures, fixpoints, thunks,
      let and switch accumulators, the ghost parameters of blocks): closed
      under the value's environment, fixpoint indices in range
      ([ifix_ok]), so that a later run of the code is well formed;
    - the **thunk invariant**, on [Thunk.force th] (never on [th]): either
      the suspension forces to no value ([Tbot]: fuel ran out), or to a
      well-formed non-thunk value whose decoding is a reduct of every
      decoding of the thunk;
    - the stuck-ness facts of accumulators and partial applications
      ([ILReadback.stuck_obj]'s clauses over trees, C31), which the
      readback's normal-form proof consumes (soundness does not);
    - structural recursion into environments, arguments, fields, atoms.

    [twf Tbot] is false.  [gtab_ok]: every slot of the global table is
    well formed and decodes to its atom, and a non-δ atom without slot
    may stand blocked. *)

From Stdlib Require Import List Arith PArith Lia.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode.
From IL2 Require ILStepCalc.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Definition is_thunk (v : tvalue) : bool := match v with Tthunk _ _ => true | _ => false end.

Section Inv.
(** WP-V6a (G-mix): three flag parameters.  [F]: the machine's (β, ζ,
    ι, fix, projections: [pap_ok], [twa_*]); [dA]: the atoms that may
    stand blocked ([twa_id]); [Ft]: the thunks' (a global thunk is a δ
    atom of [Ft], a forced suspension's decoding an [ired Ft] reduct).
    No clause reads [f_delta F].  The evaluator's own instantiation is
    [twf F (f_delta F) F]; a lazy engine mixing values of δ-off runs and
    of δ-on runs takes [dA := fun _ => false] ("any atom may be blocked")
    and [Ft :=] the δ-on flags. *)
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings).

(** The partial applications the evaluator builds (C31).  A closure pap
    only with β on, without the skip bit, and with fewer arguments than
    binders (a closure skip pap is never built: the [apply] branch for it
    is dead code).  A fixpoint pap without the skip bit holds at most
    [fd_rarg d] arguments ([GRABREC]'s "too few" case); with the skip bit
    (built by [bind_nest] after a fixpoint step, [GRABREC]'s entered
    case) only with fix and β on, the recursive argument relevant
    ([fd_rel_ok], FixRel), present and a
    constructor value, and fewer arguments than the body's binders.  The
    skip pap under [TAfix] (exactly [fd_rarg d] arguments) is described
    by the [TAfix] clause, not by this one. *)
Definition pap_ok (f : tvalue) (args : list tvalue) (skip : bool) : Prop :=
  match f with
  | Tclos t _ => skip = false /\ f_beta F = true /\ length args < tnest_arity t
  | Tfix mfix _ i => exists d, nth_error mfix i = Some d /\
      if skip then f_fix F = true /\ fd_rel_ok d = true /\ f_beta F = true /\
        (exists a, nth_error args (fd_rarg d) = Some a /\ tis_ctor a = true) /\
        length args < tnest_arity (fd_body d)
      else length args <= fd_rarg d
  | _ => False
  end.

(** ARCH-A: the thunk invariant over an ABSTRACT reduction relation [R]
    (the machine's steps are [ired] steps and the kernel steps T1/T2 of
    [ILLazyMachine], whose relation the instance chooses: §2.18): [ktwf F
    dA Ft mr R] is the invariant with the reducts' relation [R], clause for
    clause.  A stuck switch is the same accumulator whether or not T1 is
    on (ι does not fire on its scrutinee): T1 adds no clause.  [twf F dA Ft
    mr glob] (below) is [ktwf] at [R := ired (mr_rd mr) glob Ft]. *)
Variable R : il -> il -> Prop.

Inductive ktwf : tvalue -> Prop :=
| tw_clos : forall t rho,
    Forall ktwf rho -> iclosed (length rho) t = true -> ifix_ok t = true -> is_lam t = true ->
    ktwf (Tclos t rho)
| tw_pap : forall f args skip,
    ktwf f -> Forall ktwf args -> pap_ok f args skip ->
    ktwf (Tpap f args skip)
| tw_fix : forall mfix rho i,
    Forall ktwf rho -> iclosed (length rho) (Ifix mfix i) = true -> ifix_ok (Ifix mfix i) = true ->
    ktwf (Tfix mfix rho i)
(** the thunk invariant: a local thunk's payload is scoped in its
    environment, a global thunk is a δ-atom's; the suspension forces to
    [Tbot] or to a well-formed non-thunk reduct of the thunk *)
| tw_thunk : forall og p e th,
    Forall ktwf e ->
    match og with
    | None => iclosed (length e) p = true /\ ifix_ok p = true
    | Some g => f_delta Ft g = true
    end ->
    (Thunk.force th = Tbot \/
     (ktwf (Thunk.force th) /\ is_thunk (Thunk.force th) = false /\
      forall T, tdec (Tthunk (og, p, e) th) T ->
        exists u, tdec (Thunk.force th) u /\ R T u)) ->
    ktwf (Tthunk (og, p, e) th)
| tw_blk : forall r np bt prho fs,
    Forall ktwf prho -> Forall ktwf fs ->
    length (tblock_pars np bt) = np ->
    forallb (iclosed (length prho)) (tblock_pars np bt) = true ->
    forallb ifix_ok (tblock_pars np bt) = true ->
    np = mr_npars mr r -> length fs = mr_arity mr r ->
    ktwf (Tblock r np bt prho fs)
(** C1: the codomain is a λ-closure *)
| tw_prod : forall na vA t rho,
    ktwf vA -> ktwf (Tclos t rho) -> ktwf (Tprod na vA (Tclos t rho))
| tw_accu : forall a args,
    ktwf_atom a -> Forall ktwf args -> ktwf (Taccu a args)

with ktwf_atom : tatom -> Prop :=
(** a free atom: allowed blocked by [dA] (δ off at it, [dA = f_delta F]) *)
| twa_id : forall g, dA g = false -> ktwf_atom (TAid g)
| twa_ctor : forall r, ktwf_atom (TActor r)
(** a closure applied with β off *)
| twa_clos : forall t rho, f_beta F = false -> ktwf (Tclos t rho) -> ktwf_atom (TAclos (Tclos t rho))
| twa_let : forall na d A b rho,
    f_zeta F = false -> Forall ktwf rho ->
    iclosed (length rho) (Ilet na d A b) = true -> ifix_ok (Ilet na d A b) = true ->
    ktwf_atom (TAlet na d A b rho)
(** a blocked fixpoint: the pap up to the recursive argument (exactly
    [fd_rarg d] arguments), the recursive argument; with fix on, the
    latter is forced and not a constructor, provided the recursive
    argument is relevant (FixRel, [fd_rel_ok]; otherwise it is left as
    is, as with fix off) *)
| twa_fix : forall r mfix rho i args d,
    ktwf r -> ktwf (Tfix mfix rho i) -> Forall ktwf args ->
    nth_error mfix i = Some d -> length args = fd_rarg d ->
    (f_fix F = true -> fd_rel_ok d = true -> tis_ctor r = false /\ is_thunk r = false) ->
    ktwf_atom (TAfix r (Tpap (Tfix mfix rho i) args true))
(** a blocked projection: the scrutinee forced; if the rule's test
    passes, the index is out of range *)
| twa_proj : forall p v,
    ktwf v -> is_thunk v = false ->
    (proj_fires F mr p v = true -> tctor_n v <= pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) ->
    ktwf_atom (TAproj p v)
(** a blocked match: the scrutinee forced, ι does not fire *)
| twa_switch : forall ci pars pr v brs rho,
    ktwf v -> is_thunk v = false -> iota_br F mr ci brs v = None ->
    Forall ktwf rho -> switch_closed (length rho) ci pars pr brs = true ->
    ifix_ok (Icase ci pars pr (Ictor gidx_first) brs) = true ->
    ktwf_atom (TAswitch ci pars pr v brs rho)
(** a product applied *)
| twa_app : forall na vA vB, ktwf (Tprod na vA vB) -> ktwf_atom (TAapp (Tprod na vA vB)).

(** The global table: every slot well formed, decoding to its atom; an
    atom without slot that the machine does not unfold ([f_delta F g =
    false]) may stand blocked (WP-U7f3h: the evaluator reads it as the
    neutral [Taccu (TAid g) nil], a free variable of the context). *)
Definition kgtab_ok (G : gtab) : Prop :=
  (forall g v, gget G g = Some v -> ktwf v /\ tdec v (Iatom g)) /\
  (forall g, gget G g = None -> f_delta F g = false -> dA g = false).

Lemma kgtab_ok_slot : forall G g v, kgtab_ok G -> gget G g = Some v -> ktwf v /\ tdec v (Iatom g).
Proof. intros G g v HG E. exact (proj1 HG g v E). Qed.

Lemma kgtab_ok_free : forall G g, kgtab_ok G -> gget G g = None -> f_delta F g = false -> dA g = false.
Proof. intros G g HG E Ed. exact (proj2 HG g E Ed). Qed.

Lemma ktwf_not_bot : ~ ktwf Tbot.
Proof. intros H. inversion H. Qed.

Lemma ktwf_neq_bot : forall v, ktwf v -> v <> Tbot.
Proof. intros v H ->. exact (ktwf_not_bot H). Qed.

End Inv.


(** ** The global table *)

Lemma pt_get_leaf : forall {A} p, @pt_get A PLeaf p = None.
Proof. intros A p. destruct p; reflexivity. Qed.

Lemma pt_get_set : forall {A} (t : ptrie A) p q a, pt_get (pt_set t p a) q = if Pos.eqb p q then Some a else pt_get t q.
Proof.
  intros A t p; revert t. induction p as [p IH|p IH|]; intros t q a; destruct t as [|l o r];
    destruct q as [q|q|]; cbn; rewrite ?IH, ?pt_get_leaf; try reflexivity;
    destruct (Pos.eqb p q); reflexivity.
Qed.

Lemma gget_leaf : forall g, gget PLeaf g = None.
Proof. intros. apply pt_get_leaf. Qed.

Lemma gget_gset : forall G g g' v,
  gget (gset G g v) g' = if Nat.eqb (gidx_to_nat g) (gidx_to_nat g') then Some v else gget G g'.
Proof.
  intros G g g' v. unfold gget, gset. rewrite pt_get_set.
  change (Pos.eqb g g') with (gidx_eqb g g'). rewrite gidx_eqb_spec. reflexivity.
Qed.

(** ** Fixpoint environments *)

Fixpoint fsub (m : list (aname * il * nat * il)) (n : nat) : list il :=
  match n with O => [] | S n => Ifix m n :: fsub m n end.

Lemma ifix_subst_fsub : forall m, ifix_subst m = fsub m (length m).
Proof. intros m. unfold ifix_subst. induction (length m) as [|n IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma length_tfix_env_from : forall mfix rho k, length (tfix_env_from mfix rho k) = k + length rho.
Proof. intros mfix rho k; induction k; cbn; auto. Qed.

Lemma iclosed_fix_any : forall k mfix i j, iclosed k (Ifix mfix i) = iclosed k (Ifix mfix j).
Proof. reflexivity. Qed.

Lemma ifix_ok_fix_any : forall mfix i j, j < length mfix -> ifix_ok (Ifix mfix i) = true -> ifix_ok (Ifix mfix j) = true.
Proof.
  intros mfix i j Hj H. cbn [ifix_ok] in H |- *. unfold fix_hdr_ok in H |- *.
  apply andb_prop in H as [H H']. apply andb_prop in H as [_ H]. rewrite H, H'.
  apply Nat.ltb_lt in Hj. rewrite Hj. reflexivity.
Qed.

Lemma tdecs_tfix_env_from : forall mfix rho es0 k, tdecs rho es0 ->
  iclosed (length rho) (Ifix mfix 0) = true -> k <= length mfix ->
  tdecs (tfix_env_from mfix rho k) (fsub (ILStepCalc.fix_dec es0 mfix) k ++ es0).
Proof.
  intros mfix rho es0 k Hd Hc. induction k as [|k IH]; intros Hk; cbn; [exact Hd|].
  constructor; [|apply IH; lia].
  rewrite <- ILStepCalc.dsubst_fix. constructor; [exact Hd|exact Hc|exact Hk].
Qed.

Lemma tdecs_fix_env : forall mfix rho es0 i, tdecs rho es0 -> iclosed (length rho) (Ifix mfix i) = true ->
  tdecs (tfix_env_from mfix rho (length mfix)) (ifix_subst (ILStepCalc.fix_dec es0 mfix) ++ es0).
Proof.
  intros mfix rho es0 i Hd Hc. rewrite ifix_subst_fsub, ILStepCalc.length_fix_dec.
  apply tdecs_tfix_env_from; auto.
Qed.

Section KInvLemmas.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (R : il -> il -> Prop).

Lemma ktwf_tfix_env_from : forall mfix rho i k, ktwf F dA Ft mr R (Tfix mfix rho i) -> k <= length mfix ->
  Forall (ktwf F dA Ft mr R) (tfix_env_from mfix rho k).
Proof.
  intros mfix rho i k H Hk. inversion H as [| |? ? ? Hr Hc Hf| | | |]; subst.
  induction k as [|k IH]; cbn; [exact Hr|]. constructor; [|apply IH; lia].
  constructor; [exact Hr|exact Hc|]. eapply ifix_ok_fix_any; [|exact Hf]. lia.
Qed.

End KInvLemmas.

(** Packet M: the invariant is monotone in the reducts' relation (the
    relation occurs in the thunk clause only, positively). *)
Section KInvRel.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (R1 R2 : il -> il -> Prop).
Hypothesis HR : forall t u, R1 t u -> R2 t u.

Fixpoint ktwf_rel (v : tvalue) (H : ktwf F dA Ft mr R1 v) {struct H} : ktwf F dA Ft mr R2 v
with ktwf_atom_rel (a : tatom) (H : ktwf_atom F dA Ft mr R1 a) {struct H} : ktwf_atom F dA Ft mr R2 a.
Proof.
  - destruct H as [t rho Hrho Hc Hf Hl|f args skip Hf Hargs Hp|mfix rho i Hrho Hc Hf|og p e th He Hog Hth
                  |r np bt prho fs Hp Hfs H1 H2 H3 H4 H5|na vA t rho HA HB|a args Ha Hargs].
    + constructor; [|exact Hc|exact Hf|exact Hl].
      exact ((fix go l (Hl : Forall (ktwf F dA Ft mr R1) l) : Forall (ktwf F dA Ft mr R2) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (ktwf_rel x Hx) (go l Hl') end) rho Hrho).
    + constructor; [exact (ktwf_rel f Hf)| |exact Hp].
      exact ((fix go l (Hl : Forall (ktwf F dA Ft mr R1) l) : Forall (ktwf F dA Ft mr R2) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (ktwf_rel x Hx) (go l Hl') end) args Hargs).
    + constructor; [|exact Hc|exact Hf].
      exact ((fix go l (Hl : Forall (ktwf F dA Ft mr R1) l) : Forall (ktwf F dA Ft mr R2) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (ktwf_rel x Hx) (go l Hl') end) rho Hrho).
    + apply tw_thunk; [|exact Hog|].
      * exact ((fix go l (Hl : Forall (ktwf F dA Ft mr R1) l) : Forall (ktwf F dA Ft mr R2) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (ktwf_rel x Hx) (go l Hl') end) e He).
      * destruct Hth as [Hb|(Hw & Hnt & Hd)]; [left; exact Hb|right].
        split; [exact (ktwf_rel _ Hw)|]. split; [exact Hnt|].
        intros T HT. destruct (Hd T HT) as (u & Hu & Hr). exists u. split; [exact Hu|exact (HR _ _ Hr)].
    + constructor; [| |exact H1|exact H2|exact H3|exact H4|exact H5].
      * exact ((fix go l (Hl : Forall (ktwf F dA Ft mr R1) l) : Forall (ktwf F dA Ft mr R2) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (ktwf_rel x Hx) (go l Hl') end) prho Hp).
      * exact ((fix go l (Hl : Forall (ktwf F dA Ft mr R1) l) : Forall (ktwf F dA Ft mr R2) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (ktwf_rel x Hx) (go l Hl') end) fs Hfs).
    + constructor; [exact (ktwf_rel _ HA)|exact (ktwf_rel _ HB)].
    + constructor; [exact (ktwf_atom_rel a Ha)|].
      exact ((fix go l (Hl : Forall (ktwf F dA Ft mr R1) l) : Forall (ktwf F dA Ft mr R2) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (ktwf_rel x Hx) (go l Hl') end) args Hargs).
  - destruct H as [g Hg|r|t rho Hb Hc|na d A b rho Hz Hrho Hc Hf|r mfix rho i args d Hr Hfx Hargs Ed Hlen Hrel
                  |p v Hv Hnt Hpf|ci pars pr v brs rho Hv Hnt Hio Hrho Hcl Hfo|na vA vB Hp].
    + constructor. exact Hg.
    + constructor.
    + constructor; [exact Hb|exact (ktwf_rel _ Hc)].
    + constructor; [exact Hz| |exact Hc|exact Hf].
      exact ((fix go l (Hl : Forall (ktwf F dA Ft mr R1) l) : Forall (ktwf F dA Ft mr R2) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (ktwf_rel x Hx) (go l Hl') end) rho Hrho).
    + econstructor; [exact (ktwf_rel _ Hr)|exact (ktwf_rel _ Hfx)| |exact Ed|exact Hlen|exact Hrel].
      exact ((fix go l (Hl : Forall (ktwf F dA Ft mr R1) l) : Forall (ktwf F dA Ft mr R2) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (ktwf_rel x Hx) (go l Hl') end) args Hargs).
    + constructor; [exact (ktwf_rel _ Hv)|exact Hnt|exact Hpf].
    + constructor; [exact (ktwf_rel _ Hv)|exact Hnt|exact Hio| |exact Hcl|exact Hfo].
      exact ((fix go l (Hl : Forall (ktwf F dA Ft mr R1) l) : Forall (ktwf F dA Ft mr R2) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (ktwf_rel x Hx) (go l Hl') end) rho Hrho).
    + constructor. exact (ktwf_rel _ Hp).
Qed.

Lemma ktwfs_rel : forall l, Forall (ktwf F dA Ft mr R1) l -> Forall (ktwf F dA Ft mr R2) l.
Proof. intros l H. induction H; constructor; [exact (ktwf_rel _ H)|exact IHForall]. Qed.

Lemma kgtab_ok_rel : forall G, kgtab_ok F dA Ft mr R1 G -> kgtab_ok F dA Ft mr R2 G.
Proof.
  intros G HG. split.
  - intros g v E. destruct (proj1 HG g v E) as [Hw Hd]. split; [exact (ktwf_rel v Hw)|exact Hd].
  - exact (proj2 HG).
Qed.

End KInvRel.

(** ** The instance at [ired]: the evaluator's own invariant

    [twf F dA Ft mr glob] is [ktwf] at the reduction [ired (mr_rd mr) glob
    Ft] of the instance without kernel steps (the evaluator at [gr_none]),
    clause for clause the invariant before ARCH-A. *)
Abbreviation twf F dA Ft mr glob := (ktwf F dA Ft mr (ired (mr_rd mr) glob Ft)).
Abbreviation twf_atom F dA Ft mr glob := (ktwf_atom F dA Ft mr (ired (mr_rd mr) glob Ft)).
Abbreviation gtab_ok F dA Ft mr glob := (kgtab_ok F dA Ft mr (ired (mr_rd mr) glob Ft)).
(** Review F1: the invariant at the non-block fragment ([ILRed.ired_nb]);
    [ktwf_rel]/[kgtab_ok_rel] with [ired_nb_ired] give [twf]/[gtab_ok]. *)
Abbreviation twf_nb F dA Ft mr glob := (ktwf F dA Ft mr (ired_nb (mr_rd mr) glob Ft)).
Abbreviation gtab_ok_nb F dA Ft mr glob := (kgtab_ok F dA Ft mr (ired_nb (mr_rd mr) glob Ft)).

Section InvLemmas.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).

Lemma gtab_ok_slot : forall G g v, gtab_ok F dA Ft mr glob G -> gget G g = Some v ->
  twf F dA Ft mr glob v /\ tdec v (Iatom g).
Proof. apply kgtab_ok_slot. Qed.

Lemma gtab_ok_free : forall G g, gtab_ok F dA Ft mr glob G -> gget G g = None -> f_delta F g = false -> dA g = false.
Proof. apply kgtab_ok_free. Qed.

Lemma twf_not_bot : ~ twf F dA Ft mr glob Tbot.
Proof. apply ktwf_not_bot. Qed.

Lemma twf_neq_bot : forall v, twf F dA Ft mr glob v -> v <> Tbot.
Proof. apply ktwf_neq_bot. Qed.

Lemma twf_tfix_env_from : forall mfix rho i k, twf F dA Ft mr glob (Tfix mfix rho i) -> k <= length mfix ->
  Forall (twf F dA Ft mr glob) (tfix_env_from mfix rho k).
Proof. apply ktwf_tfix_env_from. Qed.

End InvLemmas.
