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
    well formed and decodes to its atom. *)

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
Variables (F : flags) (dA : nat -> bool) (Ft : flags) (mr : mreadings) (glob : nat -> il).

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

Inductive twf : tvalue -> Prop :=
| tw_clos : forall t rho,
    Forall twf rho -> iclosed (length rho) t = true -> ifix_ok t = true -> is_lam t = true ->
    twf (Tclos t rho)
| tw_pap : forall f args skip,
    twf f -> Forall twf args -> pap_ok f args skip ->
    twf (Tpap f args skip)
| tw_fix : forall mfix rho i,
    Forall twf rho -> iclosed (length rho) (Ifix mfix i) = true -> ifix_ok (Ifix mfix i) = true ->
    twf (Tfix mfix rho i)
(** the thunk invariant: a local thunk's payload is scoped in its
    environment, a global thunk is a δ-atom's; the suspension forces to
    [Tbot] or to a well-formed non-thunk reduct of the thunk *)
| tw_thunk : forall og p e th,
    Forall twf e ->
    match og with
    | None => iclosed (length e) p = true /\ ifix_ok p = true
    | Some g => f_delta Ft g = true
    end ->
    (Thunk.force th = Tbot \/
     (twf (Thunk.force th) /\ is_thunk (Thunk.force th) = false /\
      forall T, tdec (Tthunk (og, p, e) th) T ->
        exists u, tdec (Thunk.force th) u /\ ired (mr_rd mr) glob Ft T u)) ->
    twf (Tthunk (og, p, e) th)
| tw_blk : forall r np bt prho fs,
    Forall twf prho -> Forall twf fs ->
    length (tblock_pars np bt) = np ->
    forallb (iclosed (length prho)) (tblock_pars np bt) = true ->
    forallb ifix_ok (tblock_pars np bt) = true ->
    np = mr_npars mr r -> length fs = mr_arity mr r ->
    twf (Tblock r np bt prho fs)
(** C1: the codomain is a λ-closure *)
| tw_prod : forall na vA t rho,
    twf vA -> twf (Tclos t rho) -> twf (Tprod na vA (Tclos t rho))
| tw_accu : forall a args,
    twf_atom a -> Forall twf args -> twf (Taccu a args)

with twf_atom : tatom -> Prop :=
(** a free atom: allowed blocked by [dA] (δ off at it, [dA = f_delta F]) *)
| twa_id : forall g, dA g = false -> twf_atom (TAid g)
| twa_ctor : forall r, twf_atom (TActor r)
(** a closure applied with β off *)
| twa_clos : forall t rho, f_beta F = false -> twf (Tclos t rho) -> twf_atom (TAclos (Tclos t rho))
| twa_let : forall na d A b rho,
    f_zeta F = false -> Forall twf rho ->
    iclosed (length rho) (Ilet na d A b) = true -> ifix_ok (Ilet na d A b) = true ->
    twf_atom (TAlet na d A b rho)
(** a blocked fixpoint: the pap up to the recursive argument (exactly
    [fd_rarg d] arguments), the recursive argument; with fix on, the
    latter is forced and not a constructor, provided the recursive
    argument is relevant (FixRel, [fd_rel_ok]; otherwise it is left as
    is, as with fix off) *)
| twa_fix : forall r mfix rho i args d,
    twf r -> twf (Tfix mfix rho i) -> Forall twf args ->
    nth_error mfix i = Some d -> length args = fd_rarg d ->
    (f_fix F = true -> fd_rel_ok d = true -> tis_ctor r = false /\ is_thunk r = false) ->
    twf_atom (TAfix r (Tpap (Tfix mfix rho i) args true))
(** a blocked projection: the scrutinee forced; if the rule's test
    passes, the index is out of range *)
| twa_proj : forall p v,
    twf v -> is_thunk v = false ->
    (proj_fires F mr p v = true -> tctor_n v <= pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) ->
    twf_atom (TAproj p v)
(** a blocked match: the scrutinee forced, ι does not fire *)
| twa_switch : forall ci pars pr v brs rho,
    twf v -> is_thunk v = false -> iota_br F mr ci brs v = None ->
    Forall twf rho -> switch_closed (length rho) ci pars pr brs = true ->
    ifix_ok (Icase ci pars pr (Ictor 0) brs) = true ->
    twf_atom (TAswitch ci pars pr v brs rho)
(** a product applied *)
| twa_app : forall na vA vB, twf (Tprod na vA vB) -> twf_atom (TAapp (Tprod na vA vB)).

(** The global table: every slot well formed, decoding to its atom. *)
Definition gtab_ok (G : gtab) : Prop :=
  forall g v, gget G g = Some v -> twf v /\ tdec v (Iatom g).

Lemma twf_not_bot : ~ twf Tbot.
Proof. intros H. inversion H. Qed.

Lemma twf_neq_bot : forall v, twf v -> v <> Tbot.
Proof. intros v H ->. exact (twf_not_bot H). Qed.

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

Lemma gget_gset : forall G g g' v, gget (gset G g v) g' = if Nat.eqb g g' then Some v else gget G g'.
Proof.
  intros G g g' v. unfold gget, gset. rewrite pt_get_set.
  destruct (Nat.eqb_spec g g') as [->|Hne]; [rewrite Pos.eqb_refl; reflexivity|].
  destruct (Pos.eqb_spec (Pos.of_succ_nat g) (Pos.of_succ_nat g')) as [E|]; [|reflexivity].
  apply SuccNat2Pos.inj in E. contradiction.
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

Section InvLemmas.
Variables (F : flags) (dA : nat -> bool) (Ft : flags) (mr : mreadings) (glob : nat -> il).

Lemma twf_tfix_env_from : forall mfix rho i k, twf F dA Ft mr glob (Tfix mfix rho i) -> k <= length mfix ->
  Forall (twf F dA Ft mr glob) (tfix_env_from mfix rho k).
Proof.
  intros mfix rho i k H Hk. inversion H as [| |? ? ? Hr Hc Hf| | | |]; subst.
  induction k as [|k IH]; cbn; [exact Hr|]. constructor; [|apply IH; lia].
  constructor; [exact Hr|exact Hc|]. eapply ifix_ok_fix_any; [|exact Hf]. lia.
Qed.

End InvLemmas.
