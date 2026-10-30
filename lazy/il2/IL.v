(** * IL.v — the PCUIC-shaped IL (il2/DESIGN.md §2, §12 R0, §13 R1)

    M0 (DESIGN.md §10), ported from il2/experiment/IL.v (§11 step 1)
    unchanged.  The datatype of DESIGN.md §2 with:
    - D1 (decided at R0): binder names are MetaRocq's [aname];
    - E1: a branch carries its [bcontext] as [(name, optional let body)]
      pairs, head = innermost declaration as in PCUIC, the bodies
      Σ-relative (context: the case's parameters, then the outer
      declarations), never touched by [isubst];
    - [cinfo] keeps [ci_npar] and [ci_relevance] (D1 at R0) and the
      [pcontext] names; the inductive and the universe instance are table
      indices;
    - [Iprod] is a term former; the product's machine object and the
      evaluation order of its fields (R1, C1: codomain closure first) are
      M1's [expand]/[Oprod], not the IL's.

    [cref], [pref] and [Iatom] are binary indices ([GIdx.gidx]) into tables outside the
    IL ([TransSyntax.tables]); the calculus reads constructor and
    projection entries through [readings] ([ILRed.v]).  This file imports
    only Stdlib and MetaRocq's [BasicAst] (for [aname], [relevance]). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Export GIdx.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Record cinfo : Type := mkcinfo {
  ci_ind_i  : gidx;           (** table index of [ci_ind] *)
  ci_npar_i : nat;            (** [ci_npar] *)
  ci_rel_i  : relevance;      (** [ci_relevance] *)
  ci_inst_i : gidx;           (** table index of [puinst] *)
  ci_pnames : list aname      (** the [pcontext] names *)
}.

Inductive il : Type :=
| Irel   : nat -> il
| Iatom  : gidx -> il
| Iprod  : aname -> il -> il -> il
| Ilam   : aname -> il -> il -> il
| Ilet   : aname -> il -> il -> il -> il
| Iapp   : il -> il -> il
| Ictor  : gidx -> il
| Icase  : cinfo -> list il -> il -> il -> list (list (aname * option il) * il) -> il
          (** parameters, return predicate (under [|ci_pnames|] binders),
              scrutinee, branches (context, body under [|context|] binders) *)
| Iproj  : gidx -> il -> il
| Ifix   : list (aname * il * nat * il) -> nat -> il
          (** per component: name, type, rarg, body (the whole λ-nest) *)
| Ithunk : il -> il
| Iforce : il -> il.

(** Accessors for fixpoint components. *)
Definition fd_name (d : aname * il * nat * il) : aname := let '(na, _, _, _) := d in na.
Definition fd_type (d : aname * il * nat * il) : il := let '(_, ty, _, _) := d in ty.
Definition fd_rarg (d : aname * il * nat * il) : nat := let '(_, _, ra, _) := d in ra.
Definition fd_body (d : aname * il * nat * il) : il := let '(_, _, _, b) := d in b.

(** ** Induction principle through the nested lists *)

Section IlInd.
  Variable P : il -> Prop.
  Hypothesis Hrel  : forall n, P (Irel n).
  Hypothesis Hatom : forall n : gidx, P (Iatom n).
  Hypothesis Hprod : forall na A B, P A -> P B -> P (Iprod na A B).
  Hypothesis Hlam  : forall na A b, P A -> P b -> P (Ilam na A b).
  Hypothesis Hlet  : forall na d A b, P d -> P A -> P b -> P (Ilet na d A b).
  Hypothesis Happ  : forall f a, P f -> P a -> P (Iapp f a).
  Hypothesis Hctor : forall r : gidx, P (Ictor r).
  Hypothesis Hcase : forall ci pars pr c brs,
    Forall P pars -> P pr -> P c ->
    Forall (fun br => Forall (fun d => match snd d with Some b => P b | None => True end) (fst br)
                      /\ P (snd br)) brs ->
    P (Icase ci pars pr c brs).
  Hypothesis Hproj : forall (p : gidx) c, P c -> P (Iproj p c).
  Hypothesis Hfix  : forall mfix i, Forall (fun d => P (fd_type d) /\ P (fd_body d)) mfix -> P (Ifix mfix i).
  Hypothesis Hthk  : forall p, P p -> P (Ithunk p).
  Hypothesis Hforce: forall p, P p -> P (Iforce p).

  Fixpoint il_ind' (t : il) {struct t} : P t :=
    let fix L (l : list il) : Forall P l :=
      match l with
      | nil => Forall_nil _
      | a :: l' => Forall_cons _ (il_ind' a) (L l')
      end in
    let fix C (l : list (aname * option il)) :
        Forall (fun d => match snd d with Some b => P b | None => True end) l :=
      match l with
      | nil => Forall_nil _
      | (na, None) :: l' => @Forall_cons _ (fun d => match snd d with Some b => P b | None => True end)
                               (na, None) l' I (C l')
      | (na, Some b) :: l' => @Forall_cons _ (fun d => match snd d with Some b => P b | None => True end)
                               (na, Some b) l' (il_ind' b) (C l')
      end in
    let fix B (l : list (list (aname * option il) * il)) :
        Forall (fun br => Forall (fun d => match snd d with Some b => P b | None => True end) (fst br)
                          /\ P (snd br)) l :=
      match l with
      | nil => Forall_nil _
      | (ctx, b) :: l' =>
          @Forall_cons _ (fun br => Forall (fun d => match snd d with Some b => P b | None => True end) (fst br)
                                    /\ P (snd br)) (ctx, b) l' (conj (C ctx) (il_ind' b)) (B l')
      end in
    let fix D (l : list (aname * il * nat * il)) : Forall (fun d => P (fd_type d) /\ P (fd_body d)) l :=
      match l with
      | nil => Forall_nil _
      | (na, ty, ra, b) :: l' =>
          @Forall_cons _ (fun d => P (fd_type d) /\ P (fd_body d)) (na, ty, ra, b) l'
                       (conj (il_ind' ty) (il_ind' b)) (D l')
      end in
    match t with
    | Irel n => Hrel n
    | Iatom n => Hatom n
    | Iprod na A B => Hprod na _ _ (il_ind' A) (il_ind' B)
    | Ilam na A b => Hlam na _ _ (il_ind' A) (il_ind' b)
    | Ilet na d A b => Hlet na _ _ _ (il_ind' d) (il_ind' A) (il_ind' b)
    | Iapp f a => Happ _ _ (il_ind' f) (il_ind' a)
    | Ictor r => Hctor r
    | Icase ci pars pr c brs => Hcase ci _ _ _ _ (L pars) (il_ind' pr) (il_ind' c) (B brs)
    | Iproj p c => Hproj p _ (il_ind' c)
    | Ifix mfix i => Hfix _ i (D mfix)
    | Ithunk p => Hthk _ (il_ind' p)
    | Iforce p => Hforce _ (il_ind' p)
    end.
End IlInd.

(** ** Substitution: parallel, un-lifted (for closed substituends), on every
    position except the branch contexts' let bodies (E1: Σ-relative). *)

Definition map_br (f : nat -> il -> il) (k : nat) (br : list (aname * option il) * il)
  : list (aname * option il) * il :=
  (fst br, f (length (fst br) + k) (snd br)).

Definition map_fd (f : nat -> il -> il) (k n : nat) (d : aname * il * nat * il) : aname * il * nat * il :=
  let '(na, ty, ra, b) := d in (na, f k ty, ra, f (n + k) b).

Fixpoint isubst (s : list il) (k : nat) (t : il) {struct t} : il :=
  match t with
  | Irel n =>
      if Nat.leb k n then
        match nth_error s (n - k) with
        | Some u => u
        | None => Irel (n - length s)
        end
      else Irel n
  | Iatom g => Iatom g
  | Iprod na A B => Iprod na (isubst s k A) (isubst s (S k) B)
  | Ilam na A b => Ilam na (isubst s k A) (isubst s (S k) b)
  | Ilet na d A b => Ilet na (isubst s k d) (isubst s k A) (isubst s (S k) b)
  | Iapp f a => Iapp (isubst s k f) (isubst s k a)
  | Ictor r => Ictor r
  | Icase ci pars pr c brs =>
      Icase ci (map (isubst s k) pars) (isubst s (length (ci_pnames ci) + k) pr) (isubst s k c)
            (map (fun br => (fst br, isubst s (length (fst br) + k) (snd br))) brs)
  | Iproj p c => Iproj p (isubst s k c)
  | Ifix mfix i =>
      Ifix (map (fun d => let '(na, ty, ra, b) := d in
                          (na, isubst s k ty, ra, isubst s (length mfix + k) b)) mfix) i
  | Ithunk p => Ithunk (isubst s k p)
  | Iforce p => Iforce (isubst s k p)
  end.

(** Scoping: [iclosed k t] — every free index below [k]; a branch context's
    let body at depth [#|pars| + #outer declarations] (PCUIC's
    [test_context_k closedn #|pparams|]). *)
Fixpoint iclosed (k : nat) (t : il) {struct t} : bool :=
  match t with
  | Irel n => Nat.ltb n k
  | Iatom _ | Ictor _ => true
  | Iprod _ A B | Ilam _ A B => iclosed k A && iclosed (S k) B
  | Ilet _ d A b => iclosed k d && iclosed k A && iclosed (S k) b
  | Iapp f a => iclosed k f && iclosed k a
  | Icase ci pars pr c brs =>
      forallb (iclosed k) pars && iclosed (length (ci_pnames ci) + k) pr && iclosed k c &&
      forallb (fun br =>
        (fix ctxc (ctx : list (aname * option il)) : bool :=
           match ctx with
           | [] => true
           | (_, None) :: ctx' => ctxc ctx'
           | (_, Some b) :: ctx' => ctxc ctx' && iclosed (length ctx' + length pars) b
           end) (fst br) && iclosed (length (fst br) + k) (snd br)) brs
  | Iproj _ c => iclosed k c
  | Ifix mfix _ =>
      forallb (fun d => let '(_, ty, _, b) := d in iclosed k ty && iclosed (length mfix + k) b) mfix
  | Ithunk p | Iforce p => iclosed k p
  end.

(** [strip] erases the laziness markers and nothing else. *)
Fixpoint strip (t : il) : il :=
  match t with
  | Irel n => Irel n
  | Iatom g => Iatom g
  | Iprod na A B => Iprod na (strip A) (strip B)
  | Ilam na A b => Ilam na (strip A) (strip b)
  | Ilet na d A b => Ilet na (strip d) (strip A) (strip b)
  | Iapp f a => Iapp (strip f) (strip a)
  | Ictor r => Ictor r
  | Icase ci pars pr c brs =>
      Icase ci (map strip pars) (strip pr) (strip c)
            (map (fun br => (map (fun d => (fst d, option_map strip (snd d))) (fst br), strip (snd br))) brs)
  | Iproj p c => Iproj p (strip c)
  | Ifix mfix i => Ifix (map (fun d => let '(na, ty, ra, b) := d in (na, strip ty, ra, strip b)) mfix) i
  | Ithunk p => strip p
  | Iforce p => strip p
  end.

(** [is_marker t]: [t] is a laziness marker. *)
Definition is_marker (t : il) : bool :=
  match t with Ithunk _ | Iforce _ => true | _ => false end.

(** [nmh t] ("no marker heads"): no application in [t] has a marker as its head.  Markers may
    occur anywhere else (arguments, binder bodies, branches); the front delays only arguments,
    let definitions and fix types, and the view closures put [Iforce] under λ's. *)
Fixpoint nmh (t : il) : bool :=
  match t with
  | Irel _ | Iatom _ | Ictor _ => true
  | Iprod _ A B => nmh A && nmh B
  | Ilam _ A b => nmh A && nmh b
  | Ilet _ d A b => nmh d && nmh A && nmh b
  | Iapp f a => nmh f && nmh a && negb (is_marker f)
  | Icase _ pars pr c brs =>
      forallb nmh pars && nmh pr && nmh c &&
      forallb (fun br => forallb (fun d => match snd d with Some b => nmh b | None => true end) (fst br)
                         && nmh (snd br)) brs
  | Iproj _ c => nmh c
  | Ifix mfix _ => forallb (fun d => let '(_, ty, _, b) := d in nmh ty && nmh b) mfix
  | Ithunk p | Iforce p => nmh p
  end.

Lemma nmh_app f a : nmh (Iapp f a) = true -> nmh f = true /\ nmh a = true /\ is_marker f = false.
Proof.
  cbn [nmh]. intros h. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
  destruct (is_marker f); [discriminate h3|]. auto.
Qed.

(** ** Spines *)

Fixpoint mkIApps (f : il) (args : list il) : il :=
  match args with
  | [] => f
  | a :: args' => mkIApps (Iapp f a) args'
  end.

Lemma nmh_mkIApps : forall l f, nmh (mkIApps f l) = true -> nmh f = true /\ Forall (fun x => nmh x = true) l.
Proof.
  induction l as [|a l IH]; intros f h; cbn in h; [split; [exact h|constructor]|].
  destruct (IH _ h) as [h1 h2]. destruct (nmh_app _ _ h1) as (hf & ha & _). split; [exact hf|constructor; assumption].
Qed.

Lemma nmh_fix_comp mfix i j na ty ra b : nmh (Ifix mfix i) = true -> nth_error mfix j = Some (na, ty, ra, b) ->
  nmh ty = true /\ nmh b = true.
Proof.
  cbn [nmh]. intros h e. rewrite forallb_forall in h. apply nth_error_In in e. apply h in e. cbn in e.
  apply andb_prop in e. exact e.
Qed.

Lemma nmh_case_branch ci pars pr c brs k ctx b : nmh (Icase ci pars pr c brs) = true -> nth_error brs k = Some (ctx, b) ->
  nmh b = true.
Proof.
  cbn [nmh]. intros h e. apply andb_prop in h as [_ h]. rewrite forallb_forall in h.
  apply nth_error_In in e. apply h in e. cbn in e. apply andb_prop in e. exact (proj2 e).
Qed.

(** Splitting [nmh] of a compound code into its components. *)
Ltac nmh_inv N := cbn [nmh] in N; rewrite ?Bool.andb_true_iff in N; decompose [and] N; clear N.

(** [spine t = (head, args)]: the reading of DESIGN.md §4.1. *)
Fixpoint spine_acc (t : il) (acc : list il) : il * list il :=
  match t with
  | Iapp f a => spine_acc f (a :: acc)
  | _ => (t, acc)
  end.
Definition spine (t : il) : il * list il := spine_acc t [].

(** [lam_nest t = (n, domains, body)]: the maximal λ-nest (DESIGN.md §4.1). *)
Fixpoint lam_nest (t : il) : nat * list (aname * il) * il :=
  match t with
  | Ilam na A b => let '(n, ds, body) := lam_nest b in (S n, (na, A) :: ds, body)
  | _ => (0, [], t)
  end.

(** ** Basic facts *)

Lemma mkIApps_app : forall f l1 l2, mkIApps f (l1 ++ l2) = mkIApps (mkIApps f l1) l2.
Proof. intros f l1; revert f; induction l1; intros; cbn; auto. Qed.

Lemma mkIApps_snoc : forall f l a, mkIApps f (l ++ [a]) = Iapp (mkIApps f l) a.
Proof. intros. rewrite mkIApps_app. reflexivity. Qed.

Lemma spine_acc_mkIApps : forall t acc,
  let '(h, args) := spine_acc t acc in mkIApps h args = mkIApps t acc.
Proof.
  induction t; intros acc; cbn; try reflexivity.
  specialize (IHt1 (t2 :: acc)). destruct (spine_acc t1 (t2 :: acc)). exact IHt1.
Qed.

Lemma isubst_mkIApps : forall s k f args,
  isubst s k (mkIApps f args) = mkIApps (isubst s k f) (map (isubst s k) args).
Proof. intros s k f args; revert f; induction args; intros; cbn; [reflexivity|apply IHargs]. Qed.

Lemma strip_mkIApps : forall f args, strip (mkIApps f args) = mkIApps (strip f) (map strip args).
Proof. intros f args; revert f; induction args; intros; cbn; [reflexivity|apply IHargs]. Qed.

(** Closed substituends: substitution of a closed term leaves it unchanged. *)
Lemma iclosed_up : forall t k k', k <= k' -> iclosed k t = true -> iclosed k' t = true.
Proof.
  induction t using il_ind'; intros k k' Hk Hcl; cbn in *.
  - apply Nat.ltb_lt. apply Nat.ltb_lt in Hcl. lia.
  - reflexivity.
  - apply andb_prop in Hcl as [H1 H2]. rewrite (IHt1 k k'), (IHt2 (S k) (S k')); auto; lia.
  - apply andb_prop in Hcl as [H1 H2]. rewrite (IHt1 k k'), (IHt2 (S k) (S k')); auto; lia.
  - apply andb_prop in Hcl as [Hcl H3]. apply andb_prop in Hcl as [H1 H2].
    rewrite (IHt1 k k'), (IHt2 k k'), (IHt3 (S k) (S k')); auto; lia.
  - apply andb_prop in Hcl as [H1 H2]. rewrite (IHt1 k k'), (IHt2 k k'); auto.
  - reflexivity.
  - rename H into Hpars, H0 into Hbrs.
    apply andb_prop in Hcl as [Hcl Hb]. apply andb_prop in Hcl as [Hcl Hc]. apply andb_prop in Hcl as [Hp Hr].
    assert (E1 : iclosed (length (ci_pnames ci) + k') t1 = true) by (eapply IHt1; [|exact Hr]; lia).
    assert (E2 : iclosed k' t2 = true) by eauto.
    rewrite E1, E2. rewrite !Bool.andb_true_r.
    rewrite forallb_forall in Hp, Hb. rewrite Forall_forall in Hpars, Hbrs.
    apply andb_true_intro; split.
    + apply forallb_forall. intros x Hx. eapply Hpars; eauto.
    + apply forallb_forall. intros x Hx. specialize (Hb x Hx). specialize (Hbrs x Hx).
      apply andb_prop in Hb as [Hb1 Hb2]. rewrite Hb1. cbn. eapply (proj2 Hbrs); [|exact Hb2]; lia.
  - eauto.
  - rename H into Hm.
    rewrite forallb_forall in *. rewrite Forall_forall in *. intros x Hx. specialize (Hcl x Hx).
    specialize (Hm x Hx). destruct x as [[[na ty] ra] b]. cbn in *.
    apply andb_prop in Hcl as [H0 H0']. destruct Hm as [Hty Hbd].
    rewrite (Hty k k'), (Hbd (length mfix + k) (length mfix + k')); auto; lia.
  - eauto.
  - eauto.
Qed.

Lemma isubst_closed : forall t k s, iclosed k t = true -> isubst s k t = t.
Proof.
  induction t using il_ind'; intros k s Hcl; cbn in *.
  - apply Nat.ltb_lt in Hcl. destruct (Nat.leb_spec k n); [lia|reflexivity].
  - reflexivity.
  - apply andb_prop in Hcl as [H1 H2]. f_equal; eauto.
  - apply andb_prop in Hcl as [H1 H2]. f_equal; eauto.
  - apply andb_prop in Hcl as [Hcl H3]. apply andb_prop in Hcl as [H1 H2]. f_equal; eauto.
  - apply andb_prop in Hcl as [H1 H2]. f_equal; eauto.
  - reflexivity.
  - rename H into Hpars, H0 into Hbrs.
    apply andb_prop in Hcl as [Hcl Hb]. apply andb_prop in Hcl as [Hcl Hc]. apply andb_prop in Hcl as [Hp Hr].
    f_equal; eauto.
    + rewrite forallb_forall in Hp. rewrite Forall_forall in Hpars.
      rewrite <- (map_id pars) at 2. apply map_ext_in. intros a Ha. eapply Hpars; eauto.
    + rewrite forallb_forall in Hb. rewrite Forall_forall in Hbrs.
      rewrite <- (map_id brs) at 2. apply map_ext_in. intros [ctx b] Hx.
      specialize (Hb _ Hx). specialize (Hbrs _ Hx). cbn in *. apply andb_prop in Hb as [_ Hb].
      f_equal. eapply (proj2 Hbrs). exact Hb.
  - f_equal; eauto.
  - rename H into Hm. f_equal. rewrite forallb_forall in Hcl. rewrite Forall_forall in Hm.
    rewrite <- (map_id mfix) at 2. apply map_ext_in. intros [[[na ty] ra] b] Hx.
    specialize (Hcl _ Hx). specialize (Hm _ Hx). cbn in *. apply andb_prop in Hcl as [H1 H2].
    destruct Hm as [Hty Hbd]. rewrite (Hty k s H1), (Hbd _ s H2). reflexivity.
  - f_equal; eauto.
  - f_equal; eauto.
Qed.

(** The λ-nest is stable under substituting non-λ terms (§11 step 2(c)):
    [fix_subst] substitutes [Ifix] terms, so unfolding a fixpoint does not
    regroup its body's nest. *)
Definition not_lam (t : il) : Prop := match t with Ilam _ _ _ => False | _ => True end.

Lemma lam_nest_isubst : forall t s k, Forall not_lam s ->
  let '(n, _, body) := lam_nest t in
  let '(n', _, body') := lam_nest (isubst s k t) in
  n = n' /\ body' = isubst s (n + k) body.
Proof.
  induction t; intros s k Hs; cbn [lam_nest isubst]; try (split; reflexivity).
  - destruct (Nat.leb k n) eqn:E.
    + destruct (nth_error s (n - k)) eqn:E2.
      * pose proof (nth_error_In _ _ E2) as Hi. rewrite Forall_forall in Hs. specialize (Hs _ Hi).
        destruct i; try contradiction; cbn; rewrite ?E, ?E2; split; reflexivity.
      * cbn. rewrite E, E2. split; reflexivity.
    + cbn. rewrite E. split; reflexivity.
  - specialize (IHt2 s (S k) Hs). destruct (lam_nest t2) as [[n ds] body].
    destruct (lam_nest (isubst s (S k) t2)) as [[n' ds'] body']. destruct IHt2 as [-> ->].
    split; [reflexivity|]. f_equal. lia.
Qed.

Lemma iclosed_mkIApps : forall k f args,
  iclosed k (mkIApps f args) = iclosed k f && forallb (iclosed k) args.
Proof.
  intros k f args; revert f; induction args as [|a args IH]; intros f; cbn.
  - rewrite Bool.andb_true_r. reflexivity.
  - rewrite IH. cbn. rewrite Bool.andb_assoc. reflexivity.
Qed.

(** Substituting closed terms closes. *)
Lemma isubst_iclosed : forall t s k, forallb (iclosed 0) s = true ->
  iclosed (length s + k) t = true -> iclosed k (isubst s k t) = true.
Proof.
  induction t using il_ind'; intros s k Hs Hcl; cbn in *.
  - destruct (Nat.leb_spec k n).
    + destruct (nth_error s (n - k)) eqn:E.
      * rewrite forallb_forall in Hs. eapply iclosed_up; [|apply Hs; eapply nth_error_In; eauto]. lia.
      * apply nth_error_None in E. apply Nat.ltb_lt in Hcl. cbn. apply Nat.ltb_lt. lia.
    + cbn. apply Nat.ltb_lt. lia.
  - reflexivity.
  - apply andb_prop in Hcl as [H1 H2]. rewrite IHt1, IHt2; auto. rewrite <- H2. f_equal. lia.
  - apply andb_prop in Hcl as [H1 H2]. rewrite IHt1, IHt2; auto. rewrite <- H2. f_equal. lia.
  - apply andb_prop in Hcl as [Hcl H3]. apply andb_prop in Hcl as [H1 H2].
    rewrite IHt1, IHt2, IHt3; auto. rewrite <- H3. f_equal. lia.
  - apply andb_prop in Hcl as [H1 H2]. rewrite IHt1, IHt2; auto.
  - reflexivity.
  - rename H into Hpars, H0 into Hbrs.
    apply andb_prop in Hcl as [Hcl Hb]. apply andb_prop in Hcl as [Hcl Hc]. apply andb_prop in Hcl as [Hp Hr].
    assert (E1 : iclosed (length (ci_pnames ci) + k) (isubst s (length (ci_pnames ci) + k) t1) = true).
    { apply IHt1; auto. rewrite <- Hr. f_equal. lia. }
    assert (E2 : iclosed k (isubst s k t2) = true) by auto.
    rewrite E1, E2, !length_map, !Bool.andb_true_r.
    rewrite forallb_forall in Hp, Hb. rewrite Forall_forall in Hpars, Hbrs.
    apply andb_true_intro; split.
    + apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy). eapply Hpars; eauto.
    + apply forallb_forall. intros x Hx. apply in_map_iff in Hx as ([ctx b] & <- & Hy).
      specialize (Hb _ Hy). specialize (Hbrs _ Hy). cbn in *. apply andb_prop in Hb as [Hb1 Hb2].
      rewrite Hb1. cbn. apply (proj2 Hbrs); auto. rewrite <- Hb2. f_equal. lia.
  - eauto.
  - rename H into Hm. rewrite forallb_forall in Hcl |- *. rewrite Forall_forall in Hm. intros x Hx.
    apply in_map_iff in Hx as ([[[na ty] ra] b] & <- & Hy). specialize (Hcl _ Hy). specialize (Hm _ Hy).
    cbn in *. apply andb_prop in Hcl as [H1 H2]. destruct Hm as [Hty Hbd]. rewrite length_map.
    assert (E1 : iclosed k (isubst s k ty) = true) by auto.
    assert (E2 : iclosed (length mfix + k) (isubst s (length mfix + k) b) = true).
    { apply Hbd; auto. rewrite <- H2. f_equal. lia. }
    rewrite E1, E2. reflexivity.
  - eauto.
  - eauto.
Qed.

(** ** M1's IL library (R3, C24): substitution algebra, [strip], free
    variables, atoms.  Σ-free and machine-free: the decoding, the heap
    invariant and the age ordering of M1 consume these. *)

(** Closed terms are left alone at any depth. *)
Lemma isubst_closed_k : forall t s k, iclosed 0 t = true -> isubst s k t = t.
Proof. intros t s k H. apply isubst_closed. eapply iclosed_up; [|exact H]. lia. Qed.

Lemma isubst_nil : forall t k, isubst [] k t = t.
Proof.
  induction t using il_ind'; intros k; cbn; f_equal; auto.
  - destruct (Nat.leb k n); [|reflexivity]. destruct (n - k); cbn; f_equal; lia.
  - rewrite <- (map_id pars) at 2. apply map_ext_in. intros a Ha. rewrite Forall_forall in H. auto.
  - rewrite <- (map_id brs) at 2. apply map_ext_in. intros [ctx b] Hx. rewrite Forall_forall in H0.
    specialize (H0 _ Hx). cbn in *. f_equal. apply (proj2 H0).
  - rewrite <- (map_id mfix) at 2. apply map_ext_in. intros [[[na ty] ra] b] Hx. rewrite Forall_forall in H.
    specialize (H _ Hx). cbn in *. destruct H as [H1 H2]. rewrite H1, H2. reflexivity.
Qed.

(** Composition: substituting [es] (closed) under [#ws] binders, then [ws]
    (arbitrary), is substituting [ws ++ es] — the decoding of an environment
    extended by binders (closures, [let], branches, fixpoint components). *)
Lemma isubst_compose : forall t ws es d, forallb (iclosed 0) es = true ->
  isubst ws d (isubst es (length ws + d) t) = isubst (ws ++ es) d t.
Proof.
  induction t using il_ind'; intros ws es d Hc; cbn.
  - destruct (Nat.leb_spec (length ws + d) n) as [H1|H1].
    + destruct (Nat.leb_spec d n) as [H2|H2]; [|lia].
      rewrite nth_error_app2 by lia. replace (n - d - length ws) with (n - (length ws + d)) by lia.
      destruct (nth_error es (n - (length ws + d))) as [u|] eqn:E.
      * apply isubst_closed_k. rewrite forallb_forall in Hc. apply Hc. eapply nth_error_In; eauto.
      * apply nth_error_None in E. cbn.
        destruct (Nat.leb_spec d (n - length es)) as [H3|H3]; [|lia].
        rewrite (proj2 (nth_error_None ws (n - length es - d))) by lia.
        rewrite length_app. f_equal. lia.
    + cbn. destruct (Nat.leb_spec d n) as [H2|H2]; [|reflexivity].
      rewrite nth_error_app1 by lia.
      destruct (nth_error ws (n - d)) eqn:E; [reflexivity|]. apply nth_error_None in E. lia.
  - reflexivity.
  - rewrite IHt1 by auto. f_equal. rewrite <- IHt2 by auto. f_equal. f_equal. lia.
  - rewrite IHt1 by auto. f_equal. rewrite <- IHt2 by auto. f_equal. f_equal. lia.
  - rewrite IHt1, IHt2 by auto. f_equal. rewrite <- IHt3 by auto. f_equal. f_equal. lia.
  - rewrite IHt1, IHt2 by auto. reflexivity.
  - reflexivity.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs. f_equal.
    + rewrite map_map. apply map_ext_in. intros a Ha. apply Hpars; auto.
    + replace (length (ci_pnames ci) + (length ws + d)) with (length ws + (length (ci_pnames ci) + d)) by lia.
      apply IHt1; auto.
    + apply IHt2; auto.
    + rewrite map_map. apply map_ext_in. intros [ctx b] Hx. cbn. f_equal.
      replace (length ctx + (length ws + d)) with (length ws + (length ctx + d)) by lia.
      apply (proj2 (Hbrs _ Hx)); auto.
  - rewrite IHt by auto. reflexivity.
  - rename H into Hm. rewrite Forall_forall in Hm. f_equal. rewrite map_map, length_map. apply map_ext_in.
    intros [[[na ty] ra] b] Hx. destruct (Hm _ Hx) as [Hty Hb]. cbn in *. rewrite Hty by auto. f_equal.
    replace (length mfix + (length ws + d)) with (length ws + (length mfix + d)) by lia. apply Hb; auto.
  - rewrite IHt by auto. reflexivity.
  - rewrite IHt by auto. reflexivity.
Qed.

Corollary isubst_compose0 : forall t ws es, forallb (iclosed 0) es = true ->
  isubst ws 0 (isubst es (length ws) t) = isubst (ws ++ es) 0 t.
Proof. intros. rewrite <- (Nat.add_0_r (length ws)). apply isubst_compose; auto. Qed.

(** Splitting an environment (the converse reading). *)
Corollary isubst_app : forall t s1 s2 k, forallb (iclosed 0) s2 = true ->
  isubst (s1 ++ s2) k t = isubst s1 k (isubst s2 (length s1 + k) t).
Proof. intros. symmetry. apply isubst_compose; auto. Qed.

(** *** [strip] *)

Lemma strip_isubst : forall t s k, strip (isubst s k t) = isubst (map strip s) k (strip t).
Proof.
  induction t using il_ind'; intros s k; cbn; try (f_equal; auto; fail).
  - destruct (Nat.leb k n); [|reflexivity]. rewrite nth_error_map.
    destruct (nth_error s (n - k)); cbn; rewrite ?length_map; reflexivity.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs. f_equal.
    + rewrite !map_map. apply map_ext_in. intros a Ha. apply Hpars; auto.
    + apply IHt1.
    + apply IHt2.
    + rewrite !map_map. apply map_ext_in. intros [ctx b] Hx. cbn. rewrite length_map. f_equal.
      apply (proj2 (Hbrs _ Hx)).
  - rename H into Hm. rewrite Forall_forall in Hm. f_equal. rewrite !map_map, length_map. apply map_ext_in.
    intros [[[na ty] ra] b] Hx. destruct (Hm _ Hx) as [Hty Hb]. cbn in *. rewrite Hty, Hb. reflexivity.
Qed.

Lemma forallb_map {A B} (f : B -> bool) (g : A -> B) : forall l, forallb f (map g l) = forallb (fun x => f (g x)) l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma forallb_ext_in {A} (f g : A -> bool) : forall l, (forall a, In a l -> f a = g a) -> forallb f l = forallb g l.
Proof.
  induction l as [|a l IH]; intros H; cbn; [reflexivity|].
  rewrite H by (left; reflexivity). rewrite IH by (intros; apply H; right; assumption). reflexivity.
Qed.

Lemma iclosed_strip : forall t k, iclosed k (strip t) = iclosed k t.
Proof.
  induction t using il_ind'; intros k; cbn; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs. rewrite length_map.
    f_equal; [f_equal; f_equal|].
    + rewrite forallb_map. apply forallb_ext_in. intros a Ha. apply Hpars; auto.
    + rewrite forallb_map. apply forallb_ext_in. intros [ctx b] Hx. destruct (Hbrs _ Hx) as [Hctx Hb]. cbn in *.
      rewrite length_map, Hb. f_equal. clear Hx Hb. induction ctx as [|[na [c|]] ctx IH]; cbn; auto.
      * inversion Hctx as [|? ? Hc Hctx']; subst. cbn in Hc. rewrite IH by auto. rewrite length_map, Hc. reflexivity.
      * inversion Hctx; subst. auto.
  - rename H into Hm. rewrite Forall_forall in Hm. rewrite forallb_map, length_map. apply forallb_ext_in.
    intros [[[na ty] ra] b] Hx. destruct (Hm _ Hx) as [Hty Hb]. cbn in *. rewrite Hty, Hb. reflexivity.
Qed.

Lemma strip_idem : forall t, strip (strip t) = strip t.
Proof.
  induction t using il_ind'; cbn; try (f_equal; auto; fail); auto.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs. f_equal.
    + rewrite map_map. apply map_ext_in. intros a Ha. apply Hpars; auto.
    + apply IHt1.
    + apply IHt2.
    + rewrite map_map. apply map_ext_in. intros [ctx b] Hx. destruct (Hbrs _ Hx) as [Hctx Hb]. cbn in *.
      rewrite Hb. f_equal. clear Hx Hb. induction ctx as [|[na [c|]] ctx IH]; cbn; [reflexivity| |];
        inversion Hctx as [|? ? Hc Hctx']; subst; cbn in Hc; f_equal; auto.
      rewrite Hc. reflexivity.
  - rename H into Hm. rewrite Forall_forall in Hm. f_equal. rewrite map_map. apply map_ext_in.
    intros [[[na ty] ra] b] Hx. destruct (Hm _ Hx) as [Hty Hb]. cbn in *. rewrite Hty, Hb. reflexivity.
Qed.

(** *** Free variables ([fvs]): the thunk's captures (DESIGN.md §2, E11)

    [fvs k t]: the free indices of [t] above [k], shifted down by [k] —
    every position [isubst] substitutes in (annotations included, the
    branch contexts' let bodies not: they are Σ-relative, E1).  With
    repetitions; the VM's capture vector is its sorted, duplicate-free
    reading ([Compile], M3), and [fvs_comp] (computational positions only)
    is M3's too. *)
Fixpoint fvs (k : nat) (t : il) {struct t} : list nat :=
  match t with
  | Irel n => if Nat.ltb n k then [] else [n - k]
  | Iatom _ | Ictor _ => []
  | Iprod _ A B | Ilam _ A B => fvs k A ++ fvs (S k) B
  | Ilet _ d A b => fvs k d ++ fvs k A ++ fvs (S k) b
  | Iapp f a => fvs k f ++ fvs k a
  | Icase ci pars pr c brs =>
      flat_map (fvs k) pars ++ fvs (length (ci_pnames ci) + k) pr ++ fvs k c ++
      flat_map (fun br => fvs (length (fst br) + k) (snd br)) brs
  | Iproj _ c => fvs k c
  | Ifix mfix _ => flat_map (fun d => fvs k (fd_type d) ++ fvs (length mfix + k) (fd_body d)) mfix
  | Ithunk p | Iforce p => fvs k p
  end.

(** [iclosed] of everything but the branch contexts' let bodies: what
    [fvs] sees. *)
Fixpoint iclosed_nc (k : nat) (t : il) {struct t} : bool :=
  match t with
  | Irel n => Nat.ltb n k
  | Iatom _ | Ictor _ => true
  | Iprod _ A B | Ilam _ A B => iclosed_nc k A && iclosed_nc (S k) B
  | Ilet _ d A b => iclosed_nc k d && iclosed_nc k A && iclosed_nc (S k) b
  | Iapp f a => iclosed_nc k f && iclosed_nc k a
  | Icase ci pars pr c brs =>
      forallb (iclosed_nc k) pars && iclosed_nc (length (ci_pnames ci) + k) pr && iclosed_nc k c &&
      forallb (fun br => iclosed_nc (length (fst br) + k) (snd br)) brs
  | Iproj _ c => iclosed_nc k c
  | Ifix mfix _ => forallb (fun d => iclosed_nc k (fd_type d) && iclosed_nc (length mfix + k) (fd_body d)) mfix
  | Ithunk p | Iforce p => iclosed_nc k p
  end.

Lemma fvs_iclosed_gen : forall t d k, iclosed_nc (d + k) t = true <-> Forall (fun i => i < k) (fvs d t).
Proof.
  induction t using il_ind'; intros d k; cbn [iclosed_nc fvs];
    rewrite ?Bool.andb_true_iff, ?Forall_app; try (split; [constructor|reflexivity]).
  - rewrite Nat.ltb_lt. destruct (Nat.ltb_spec n d); split; intros H'.
    + constructor.
    + lia.
    + constructor; [lia|constructor].
    + inversion H'. lia.
  - rewrite IHt1, <- IHt2. replace (S d + k) with (S (d + k)) by lia. reflexivity.
  - rewrite IHt1, <- IHt2. replace (S d + k) with (S (d + k)) by lia. reflexivity.
  - rewrite IHt1, IHt2, <- IHt3. replace (S d + k) with (S (d + k)) by lia. tauto.
  - rewrite IHt1, IHt2. reflexivity.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs.
    replace (length (ci_pnames ci) + (d + k)) with ((length (ci_pnames ci) + d) + k) by lia.
    rewrite IHt1, IHt2.
    rewrite !Forall_flat_map, forallb_forall, forallb_forall, !Forall_forall. split.
    + intros [[[H1 H2] H3] H4]. split; [intros x Hx; apply Hpars; auto|]. split; [exact H2|]. split; [exact H3|].
      intros x Hx. apply (proj2 (Hbrs x Hx)). replace (length (fst x) + d + k) with (length (fst x) + (d + k)) by lia.
      apply H4; auto.
    + intros (H1 & H2 & H3 & H4). split; [split; [split|]|]; auto.
      * intros x Hx. apply Hpars; auto.
      * intros x Hx. replace (length (fst x) + (d + k)) with (length (fst x) + d + k) by lia.
        apply (proj2 (Hbrs x Hx)). auto.
  - apply IHt.
  - rename H into Hm. rewrite Forall_forall in Hm. rewrite Forall_flat_map, forallb_forall, Forall_forall. split.
    + intros H x Hx. destruct (Hm x Hx) as [Hty Hb]. specialize (H x Hx). apply andb_prop in H as [H1 H2].
      apply Forall_app. split; [apply Hty; auto|]. apply Hb.
      replace (length mfix + d + k) with (length mfix + (d + k)) by lia. exact H2.
    + intros H x Hx. destruct (Hm x Hx) as [Hty Hb]. specialize (H x Hx). apply Forall_app in H as [H1 H2].
      apply andb_true_intro. split; [apply Hty; auto|].
      replace (length mfix + (d + k)) with (length mfix + d + k) by lia. apply Hb. exact H2.
  - apply IHt.
  - apply IHt.
Qed.

(** [fvs] is exact for scoping (outside the Σ-relative context bodies). *)
Corollary fvs_iclosed : forall t k, iclosed_nc k t = true <-> Forall (fun i => i < k) (fvs 0 t).
Proof. intros t k. apply (fvs_iclosed_gen t 0 k). Qed.

Lemma iclosed_nc_iclosed : forall t k, iclosed k t = true -> iclosed_nc k t = true.
Proof.
  induction t using il_ind'; intros k Hc; cbn in *; rewrite ?Bool.andb_true_iff in *; try tauto; auto.
  - intuition auto.
  - intuition auto.
  - intuition auto.
  - intuition auto.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs. rewrite !forallb_forall in *.
    destruct Hc as [[[H1 H2] H3] H4]. refine (conj (conj (conj _ _) _) _).
    + intros x Hx. apply Hpars; auto.
    + auto.
    + auto.
    + intros x Hx. specialize (H4 x Hx). apply andb_prop in H4 as [_ H4]. apply (proj2 (Hbrs x Hx)). exact H4.
  - rename H into Hm. rewrite Forall_forall in Hm. rewrite !forallb_forall in *. intros x Hx.
    destruct (Hm x Hx) as [Hty Hb]. specialize (Hc x Hx). destruct x as [[[na ty] ra] b]. cbn in *.
    apply andb_prop in Hc as [H1 H2]. rewrite Hty, Hb by auto. reflexivity.
Qed.

(** *** Atoms ([atoms_of]): the globals a term mentions (E7/F4)

    Every position, the branch contexts' let bodies included (the machine
    runs them as let thunks). *)
Fixpoint atoms_of (t : il) : list gidx :=
  match t with
  | Irel _ | Ictor _ => []
  | Iatom g => [g]
  | Iprod _ A B | Ilam _ A B => atoms_of A ++ atoms_of B
  | Ilet _ d A b => atoms_of d ++ atoms_of A ++ atoms_of b
  | Iapp f a => atoms_of f ++ atoms_of a
  | Icase _ pars pr c brs =>
      flat_map atoms_of pars ++ atoms_of pr ++ atoms_of c ++
      flat_map (fun br => flat_map (fun d => match snd d with Some b => atoms_of b | None => [] end) (fst br)
                          ++ atoms_of (snd br)) brs
  | Iproj _ c => atoms_of c
  | Ifix mfix _ => flat_map (fun d => atoms_of (fd_type d) ++ atoms_of (fd_body d)) mfix
  | Ithunk p | Iforce p => atoms_of p
  end.

(** Substitution adds exactly the substituends' atoms. *)
Lemma atoms_of_isubst : forall t s k g, In g (atoms_of (isubst s k t)) ->
  In g (atoms_of t) \/ exists u, In u s /\ In g (atoms_of u).
Proof.
  induction t using il_ind'; intros s k g Hg; cbn [isubst atoms_of] in *;
    rewrite ?in_app_iff in *; try tauto.
  - destruct (Nat.leb k n); [|cbn in Hg; tauto].
    destruct (nth_error s (n - k)) as [u|] eqn:E; [|cbn in Hg; tauto].
    right. exists u. split; [eapply nth_error_In; eauto|exact Hg].
  - destruct Hg as [Hg|Hg]; [apply IHt1 in Hg|apply IHt2 in Hg]; tauto.
  - destruct Hg as [Hg|Hg]; [apply IHt1 in Hg|apply IHt2 in Hg]; tauto.
  - destruct Hg as [Hg|[Hg|Hg]]; [apply IHt1 in Hg|apply IHt2 in Hg|apply IHt3 in Hg]; tauto.
  - destruct Hg as [Hg|Hg]; [apply IHt1 in Hg|apply IHt2 in Hg]; tauto.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs. rewrite !in_flat_map in *.
    destruct Hg as [(x & Hx & Hg)|[Hg|[Hg|(x & Hx & Hg)]]].
    + apply in_map_iff in Hx as (y & <- & Hy). destruct (Hpars y Hy s k g Hg) as [H|H]; [|tauto].
      left. left. eauto.
    + apply IHt1 in Hg. tauto.
    + apply IHt2 in Hg. tauto.
    + apply in_map_iff in Hx as ([ctx b] & <- & Hy). cbn in Hg. rewrite in_app_iff in Hg.
      destruct Hg as [Hg|Hg].
      * left. right. right. right. exists (ctx, b). split; [exact Hy|]. apply in_app_iff. left. exact Hg.
      * destruct (proj2 (Hbrs _ Hy) s _ g Hg) as [H|H]; [|tauto].
        left. right. right. right. exists (ctx, b). split; [exact Hy|]. apply in_app_iff. right. exact H.
  - apply IHt in Hg. tauto.
  - rename H into Hm. rewrite Forall_forall in Hm. rewrite !in_flat_map in *.
    destruct Hg as (x & Hx & Hg). apply in_map_iff in Hx as ([[[na ty] ra] b] & <- & Hy).
    destruct (Hm _ Hy) as [Hty Hb]. cbn in *. rewrite in_app_iff in Hg. destruct Hg as [Hg|Hg].
    + destruct (Hty s k g Hg) as [H|H]; [|tauto]. left. exists (na, ty, ra, b). split; [exact Hy|].
      apply in_app_iff. left. exact H.
    + destruct (Hb s _ g Hg) as [H|H]; [|tauto]. left. exists (na, ty, ra, b). split; [exact Hy|].
      apply in_app_iff. right. exact H.
  - apply IHt in Hg. tauto.
  - apply IHt in Hg. tauto.
Qed.

Lemma flat_map_ext_in' {A B} (f g : A -> list B) : forall l, (forall a, In a l -> f a = g a) -> flat_map f l = flat_map g l.
Proof. intros l H. rewrite !flat_map_concat_map. f_equal. apply map_ext_in. exact H. Qed.

Lemma atoms_of_strip : forall t, atoms_of (strip t) = atoms_of t.
Proof.
  induction t using il_ind'; cbn; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs. f_equal.
    + rewrite flat_map_concat_map, map_map, <- flat_map_concat_map. apply flat_map_ext_in'. auto.
    + f_equal. f_equal. rewrite flat_map_concat_map, map_map, <- flat_map_concat_map. apply flat_map_ext_in'.
      intros [ctx b] Hx. destruct (Hbrs _ Hx) as [Hctx Hb]. cbn in *. rewrite Hb. f_equal.
      clear Hx Hb. induction ctx as [|[na [c|]] ctx IH]; cbn; auto.
      * inversion Hctx as [|? ? Hc Hctx']; subst. cbn in Hc. rewrite Hc, IH by auto. reflexivity.
      * inversion Hctx; subst. auto.
  - rename H into Hm. rewrite Forall_forall in Hm. rewrite flat_map_concat_map, map_map, <- flat_map_concat_map.
    apply flat_map_ext_in'. intros [[[na ty] ra] b] Hx. destruct (Hm _ Hx) as [Hty Hb]. cbn in *. rewrite Hty, Hb.
    reflexivity.
Qed.

(** *** Fixpoint indices in range (part of the machine's scoping, M1) *)

(** Lazy port, WP-D3: the recursive argument's binder is found on the
    type's syntactic telescope ([ILRed.itele_binder] is [Some _]:
    [LazyReadbackFacts.itele_ok_binder]).  Part of [ifix_ok], so that the code of
    every fixpoint value has it: a component blocked on its code
    ([fd_rel_ok d = false]) is then blocked on every decoding
    ([ILRed.fd_rel_ok_dsubst_eq]).  Typed fixpoints have it
    ([wf_fixpoint]); the front end checks it with [iscoped]. *)
Fixpoint itele_ok (k : nat) (t : il) : bool :=
  match t with
  | Iprod _ _ B => match k with 0 => true | S k => itele_ok k B end
  | Ilet _ _ _ b => itele_ok k b
  | Ithunk p | Iforce p => itele_ok k p
  | _ => false
  end.

Definition fd_tele_ok (d : aname * il * nat * il) : bool := itele_ok (fd_rarg d) (fd_type d).

(** The header of a fixpoint: the index in range, every component's
    telescope. *)
Definition fix_hdr_ok (mfix : list (aname * il * nat * il)) (i : nat) : bool :=
  Nat.ltb i (length mfix) && forallb fd_tele_ok mfix.

Fixpoint ifix_ok (t : il) : bool :=
  match t with
  | Irel _ | Iatom _ | Ictor _ => true
  | Iprod _ A B | Ilam _ A B => ifix_ok A && ifix_ok B
  | Ilet _ d A b => ifix_ok d && ifix_ok A && ifix_ok b
  | Iapp f a => ifix_ok f && ifix_ok a
  | Icase _ pars pr c brs =>
      forallb ifix_ok pars && ifix_ok pr && ifix_ok c &&
      forallb (fun br => forallb (fun d => match snd d with Some b => ifix_ok b | None => true end) (fst br)
                         && ifix_ok (snd br)) brs
  | Iproj _ c => ifix_ok c
  | Ifix mfix i => fix_hdr_ok mfix i && forallb (fun d => ifix_ok (fd_type d) && ifix_ok (fd_body d)) mfix
  | Ithunk p | Iforce p => ifix_ok p
  end.

(** The machine's scoping of a code term, in a context of [n] entries with
    [ng] globals (M1): IL-closed, fixpoint indices in range, atoms in range.
    Decidable; from typing for [trans] images (M2). *)
Definition iscoped (ng : gidx) (n : nat) (t : il) : bool :=
  iclosed n t && ifix_ok t && forallb (fun g => gidx_ltb g ng) (atoms_of t).
