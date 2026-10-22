(** * ILLazyDecode.v — decoding the tree evaluator's values (R7c, DESIGN §20 C50)

    [tdec v T]: the value [v] of [ILLazyMachine] decodes to the closed,
    [strip]ped IL term [T].  The clauses are [ILDecode.dval]'s with the
    pointers replaced by the objects: a closure is its λ-nest closed by
    its environment's decodings, a thunk its payload closed by its
    environment's ([Tthunk]'s ghost field, erased by extraction), a
    global thunk its atom [Iatom g] (C30), a block the saturated
    constructor spine with its ghost parameters decoded in their
    environment (D-22), a product [Iprod] of the domain and the
    codomain closure's body (C1), an accumulator its atom applied to its
    arguments.  [Tbot] decodes to nothing.

    A relation (C50): the evaluator's soundness is existential in the
    decoding of its result and universal in those of its inputs, the
    readback's universal in the decoding of its input.  (R7c, trigger
    R7c-1: the thunk's ghost is a [Type] field, erased by extraction, so
    inverting [tdec] on a thunk recovers its tag and payload; with R7b's
    [Prop] ghost it could not, and the universal statements were
    refutable under proof irrelevance.) *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Inductive tdec : tvalue -> il -> Prop :=
| td_clos : forall t rho es,
    tdecs rho es -> iclosed (length rho) t = true -> is_lam t = true ->
    tdec (Tclos t rho) (dsubst es 0 t)
| td_pap : forall f args skip tf ts,
    tdec f tf -> tdecs args ts ->
    tdec (Tpap f args skip) (mkIApps tf ts)
| td_fix : forall mfix rho i es,
    tdecs rho es -> iclosed (length rho) (Ifix mfix i) = true -> i < length mfix ->
    tdec (Tfix mfix rho i) (dsubst es 0 (Ifix mfix i))
(** a thunk, whatever the state of its suspension: its ghost payload *)
| td_thunk : forall p e th es,
    tdecs e es -> iclosed (length e) p = true ->
    tdec (Tthunk (None, p, e) th) (dsubst es 0 p)
(** a global thunk: its atom (δ is its force, C30) *)
| td_gthunk : forall g p e th,
    tdec (Tthunk (Some g, p, e) th) (Iatom g)
| td_blk : forall r np bt prho fs es ts,
    tdecs prho es -> forallb (iclosed (length prho)) (tblock_pars np bt) = true -> tdecs fs ts ->
    tdec (Tblock r np bt prho fs) (mkIApps (Ictor r) (map (dsubst es 0) (tblock_pars np bt) ++ ts))
(** C1: the codomain is a λ-closure *)
| td_prod : forall na vA vB tA na' A' B',
    tdec vA tA -> tdec vB (Ilam na' A' B') ->
    tdec (Tprod na vA vB) (Iprod na tA B')
| td_accu : forall a args ta ts,
    tdec_atom a ta -> tdecs args ts ->
    tdec (Taccu a args) (mkIApps ta ts)

with tdec_atom : tatom -> il -> Prop :=
| tda_id : forall g, tdec_atom (TAid g) (Iatom g)
| tda_ctor : forall r, tdec_atom (TActor r) (Ictor r)
| tda_clos : forall v t, tdec v t -> tdec_atom (TAclos v) t
| tda_let : forall na d A b rho es,
    tdecs rho es -> iclosed (length rho) (Ilet na d A b) = true ->
    tdec_atom (TAlet na d A b rho) (dsubst es 0 (Ilet na d A b))
(** the recursive argument after the pap of the fixpoint up to it *)
| tda_fix : forall r fp tr tfp, tdec r tr -> tdec fp tfp -> tdec_atom (TAfix r fp) (Iapp tfp tr)
| tda_proj : forall p v t, tdec v t -> tdec_atom (TAproj p v) (Iproj p t)
| tda_switch : forall ci pars pr v brs rho tv es,
    tdec v tv -> tdecs rho es -> switch_closed (length rho) ci pars pr brs = true ->
    tdec_atom (TAswitch ci pars pr v brs rho) (switch_term es ci pars pr tv brs)
| tda_app : forall v t, tdec v t -> tdec_atom (TAapp v) t

with tdecs : list tvalue -> list il -> Prop :=
| tds_nil : tdecs nil nil
| tds_cons : forall v vs t ts, tdec v t -> tdecs vs ts -> tdecs (v :: vs) (t :: ts).

Scheme tdec_ind' := Induction for tdec Sort Prop
  with tdec_atom_ind' := Induction for tdec_atom Sort Prop
  with tdecs_ind' := Induction for tdecs Sort Prop.
Combined Scheme tdec_mutind from tdec_ind', tdec_atom_ind', tdecs_ind'.

(** ** Lists of decodings *)

Lemma tdecs_length : forall vs ts, tdecs vs ts -> length vs = length ts.
Proof. induction 1; cbn; auto. Qed.

Lemma tdecs_app : forall vs1 vs2 ts1 ts2, tdecs vs1 ts1 -> tdecs vs2 ts2 -> tdecs (vs1 ++ vs2) (ts1 ++ ts2).
Proof. induction 1; intros; cbn; auto. constructor; auto. Qed.

Lemma tdecs_app_inv : forall vs1 vs2 ts, tdecs (vs1 ++ vs2) ts ->
  exists ts1 ts2, ts = ts1 ++ ts2 /\ tdecs vs1 ts1 /\ tdecs vs2 ts2.
Proof.
  induction vs1 as [|v vs1 IH]; intros vs2 ts H; cbn in H.
  - exists [], ts. split; [reflexivity|]. split; [constructor|exact H].
  - inversion H as [|? ? t ts' Ht Hts]; subst. destruct (IH _ _ Hts) as (ts1 & ts2 & -> & H1 & H2).
    exists (t :: ts1), ts2. split; [reflexivity|]. split; [constructor; assumption|exact H2].
Qed.

Lemma tdecs_rev : forall vs ts, tdecs vs ts -> tdecs (List.rev vs) (List.rev ts).
Proof. induction 1; cbn; [constructor|]. apply tdecs_app; auto. repeat constructor; auto. Qed.

Lemma tdecs_inth : forall vs ts i v, tdecs vs ts -> inth i vs = Some v -> exists t, nth_error ts i = Some t /\ tdec v t.
Proof.
  intros vs ts i v H; revert i; induction H; intros i Hi; destruct i; cbn in *; try discriminate.
  - injection Hi as <-. eauto.
  - auto.
Qed.

Lemma tdecs_nth : forall vs ts i v, tdecs vs ts -> nth_error vs i = Some v -> exists t, nth_error ts i = Some t /\ tdec v t.
Proof.
  intros vs ts i v H; revert i; induction H; intros i Hi; destruct i; cbn in *; try discriminate.
  - injection Hi as <-. eauto.
  - auto.
Qed.

Lemma tdecs_Forall2 : forall vs ts, tdecs vs ts <-> Forall2 tdec vs ts.
Proof.
  split; induction 1; constructor; auto.
Qed.

(** ** Decodings are closed *)

Lemma dsubst_iclosed : forall es k t, forallb (iclosed 0) es = true -> iclosed (length es + k) t = true ->
  iclosed k (dsubst es k t) = true.
Proof.
  intros es k t Hes Ht. unfold dsubst. apply isubst_iclosed; [exact Hes|]. rewrite iclosed_strip. exact Ht.
Qed.

(** A stuck match is the decoding of its code with the scrutinee
    replaced. *)
Lemma switch_term_dsubst : forall es ci pars pr tv brs,
  switch_term es ci pars pr tv brs =
  match dsubst es 0 (Icase ci pars pr (Ictor gidx_first) brs) with
  | Icase ci' pars' pr' _ brs' => Icase ci' pars' pr' tv brs'
  | x => x
  end.
Proof.
  intros. unfold switch_term, dsubst, dbrs, dctx. cbn [strip isubst]. rewrite Nat.add_0_r. f_equal.
  - rewrite map_map. reflexivity.
  - rewrite map_map. apply map_ext. intros br. cbn. rewrite length_map, Nat.add_0_r. reflexivity.
Qed.

Lemma tdec_closed_mut :
  (forall v t, tdec v t -> iclosed 0 t = true) /\
  (forall a t, tdec_atom a t -> iclosed 0 t = true) /\
  (forall vs ts, tdecs vs ts -> forallb (iclosed 0) ts = true).
Proof.
  apply tdec_mutind.
  - intros t rho es Hd IH Hc _. apply (dsubst_iclosed es 0 t); [exact IH|].
    rewrite <- (tdecs_length _ _ Hd), Nat.add_0_r. exact Hc.
  - intros f args skip tf ts _ IHf _ IHa. rewrite iclosed_mkIApps, IHf. exact IHa.
  - intros mfix rho i es Hd IH Hc _. apply (dsubst_iclosed es 0 (Ifix mfix i)); [exact IH|].
    rewrite <- (tdecs_length _ _ Hd), Nat.add_0_r. exact Hc.
  - intros p e th es Hd IH Hc. apply (dsubst_iclosed es 0 p); [exact IH|].
    rewrite <- (tdecs_length _ _ Hd), Nat.add_0_r. exact Hc.
  - intros. reflexivity.
  - intros r np bt prho fs es ts Hd IH Hc _ IHf. rewrite iclosed_mkIApps. cbn. rewrite forallb_app, IHf, Bool.andb_true_r.
    rewrite forallb_map. apply forallb_forall. intros p Hp. rewrite forallb_forall in Hc.
    apply (dsubst_iclosed es 0 p); [exact IH|]. rewrite <- (tdecs_length _ _ Hd), Nat.add_0_r. apply Hc, Hp.
  - intros na vA vB tA na' A' B' _ IHA _ IHB. cbn in IHB |- *. apply andb_prop in IHB as [_ IHB]. rewrite IHA, IHB. reflexivity.
  - intros a args ta ts _ IHa _ IHs. rewrite iclosed_mkIApps, IHa, IHs. reflexivity.
  - intros. reflexivity.
  - intros. reflexivity.
  - intros v t _ IH. exact IH.
  - intros na d A b rho es Hd IH Hc. apply (dsubst_iclosed es 0 (Ilet na d A b)); [exact IH|].
    rewrite <- (tdecs_length _ _ Hd), Nat.add_0_r. exact Hc.
  - intros r fp tr tfp _ IHr _ IHf. cbn. rewrite IHr, IHf. reflexivity.
  - intros p v t _ IH. exact IH.
  - intros ci pars pr v brs rho tv es _ IHv Hd IH Hc. unfold switch_closed in Hc.
    pose proof (dsubst_iclosed es 0 (Icase ci pars pr (Ictor gidx_first) brs) IH) as Hc'.
    rewrite <- (tdecs_length _ _ Hd), Nat.add_0_r in Hc'. specialize (Hc' Hc).
    rewrite switch_term_dsubst. unfold dsubst in Hc' |- *. cbn [strip isubst iclosed] in Hc' |- *.
    rewrite !Bool.andb_true_iff in Hc' |- *. destruct Hc' as [[[Hp Hr] _] Hb].
    split; [split; [split|]|]; assumption.
  - intros v t _ IH. exact IH.
  - reflexivity.
  - intros v vs t ts _ IH _ IHs. cbn. rewrite IH, IHs. reflexivity.
Qed.

Lemma tdec_closed : forall v t, tdec v t -> iclosed 0 t = true.
Proof. exact (proj1 tdec_closed_mut). Qed.

Lemma tdecs_closed : forall vs ts, tdecs vs ts -> forallb (iclosed 0) ts = true.
Proof. exact (proj2 (proj2 tdec_closed_mut)). Qed.
