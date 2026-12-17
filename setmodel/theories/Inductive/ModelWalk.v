(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.

(** * Run 274, T0: the δ walk

    A reduction search whose only measure is δ.  A δ step that unfolds the
    constant [c] continues with the suffix of the environment walk strictly
    after the declaration of [c] (newest first: a constant body only
    mentions earlier declarations); a δ on a constant that is not in the
    current suffix stops.  Between two δ steps at most four non-δ steps
    ([ns]) are applied, by the fixed composition [nseq4]; there is no
    numeric or list bound on them.

    A result is [(accepted, progressed, reduct)]: [accepted] when the
    reduct satisfies [P] (the first one met), [progressed] when at least
    one step was taken. *)

Section Walk.
Context (ns : term -> option term) (ds : term -> option (kername * term)) (P : term -> bool).

Definition wres := (bool * bool * term)%type.

(** One non-δ step, then the continuation [k] unless the reduct is accepted. *)
Definition nst (k : term -> wres) (t : term) : wres :=
  match ns t with
  | None => (false, false, t)
  | Some t1 => if P t1 then (true, true, t1) else let '(a, _, t2) := k t1 in (a, true, t2)
  end.

Definition nlast (t : term) : wres := (false, false, t).

(** At most four non-δ steps (written out). *)
Definition nseq4 (t : term) : wres :=
  if P t then (true, false, t) else nst (nst (nst (nst nlast))) t.

(** Name test, the short identifier first (the module paths of an environment share long prefixes). *)
Definition kn_eqf (k c : kername) : bool := if eqb k.2 c.2 then eqb k c else false.

(** [t1] is the δ-reduct of [t0], whose head constant is [c]. *)
Fixpoint dwalk (c : kername) (t0 t1 : term) (l : global_declarations) : wres :=
  match l with
  | [] => (false, false, t0)
  | (k, _) :: l' =>
    if kn_eqf k c then
      let '(a, _, t2) := nseq4 t1 in
      if a then (true, true, t2) else
      match ds t2 with
      | Some (c', t3) => let '(a', _, t4) := dwalk c' t2 t3 l' in (a', true, t4)
      | None => (false, true, t2)
      end
    else dwalk c t0 t1 l'
  end.

Definition walk (l : global_declarations) (t : term) : wres :=
  let '(a, p, t1) := nseq4 t in
  if a then (true, p, t1) else
  match l with
  | [] => (false, p, t1)
  | _ :: _ =>
    match ds t1 with
    | Some (c, t2) => let '(a', p', t3) := dwalk c t1 t2 l in (a', if p then true else p', t3)
    | None => (false, p, t1)
    end
  end.

Section R.
Context (R : term -> term -> SProp) (hR : forall t, R t t) (hT : forall a b c, R a b -> R b c -> R a c)
  (hns : forall t t', ns t = Some t' -> R t t') (hds : forall t c t', ds t = Some (c, t') -> R t t').

Lemma nst_R (k : term -> wres) (t : term) : (forall t, R t (k t).2) -> R t (nst k t).2.
Proof.
  intros hk. unfold nst. destruct (ns t) as [t1|] eqn:e; [|exact (hR t)].
  have h1 := hns _ _ e. destruct (P t1); [exact h1|].
  have h2 := hk t1. destruct (k t1) as [[a p] t2]. exact (hT _ _ _ h1 h2).
Qed.

Lemma nseq4_R t : R t (nseq4 t).2.
Proof.
  unfold nseq4. destruct (P t); [exact (hR t)|].
  apply nst_R; intros t1; apply nst_R; intros t2; apply nst_R; intros t3; apply nst_R; intros t4. exact (hR _).
Qed.

Lemma dwalk_R c l : forall t0 t1, R t0 t1 -> R t0 (dwalk c t0 t1 l).2.
Proof.
  induction l as [|[k d] l IH] in c |- *; intros t0 t1 h; cbn [dwalk]; [exact (hR t0)|].
  destruct (kn_eqf k c); [|exact (IH c t0 t1 h)].
  have h2 := hT _ _ _ h (nseq4_R t1). destruct (nseq4 t1) as [[a p] t2]. destruct a; [exact h2|].
  destruct (ds t2) as [[c' t3]|] eqn:e; [|exact h2].
  have h3 := IH c' t2 t3 (hds _ _ _ e). destruct (dwalk c' t2 t3 l) as [[a' p'] t4].
  exact (hT _ _ _ h2 h3).
Qed.

Lemma walk_R l t : R t (walk l t).2.
Proof.
  unfold walk. have h1 := nseq4_R t. destruct (nseq4 t) as [[a p] t1]. destruct a; [exact h1|].
  destruct l as [|d l0]; [exact h1|]. destruct (ds t1) as [[c t2]|] eqn:e; [|exact h1].
  have h2 := dwalk_R c (d :: l0) t1 t2 (hds _ _ _ e). destruct (dwalk c t1 t2 (d :: l0)) as [[a' p'] t3].
  exact (hT _ _ _ h1 h2).
Qed.
End R.

Lemma nst_P (k : term -> wres) (t : term) : (forall t, fst (fst (k t)) -> P (k t).2) -> fst (fst (nst k t)) -> P (nst k t).2.
Proof.
  intros hk. unfold nst. destruct (ns t) as [t1|]; [|discriminate].
  destruct (P t1) eqn:hp; [intros _; exact hp|].
  have h := hk t1. destruct (k t1) as [[a p] t2]. exact h.
Qed.

Lemma nseq4_P t : fst (fst (nseq4 t)) -> P (nseq4 t).2.
Proof.
  unfold nseq4. destruct (P t) eqn:hp; [intros _; exact hp|].
  apply nst_P; intros t1; apply nst_P; intros t2; apply nst_P; intros t3; apply nst_P; intros t4. discriminate.
Qed.

Lemma dwalk_P c l : forall t0 t1, fst (fst (dwalk c t0 t1 l)) -> P (dwalk c t0 t1 l).2.
Proof.
  induction l as [|[k d] l IH] in c |- *; intros t0 t1; cbn [dwalk]; [discriminate|].
  destruct (kn_eqf k c); [|exact (IH c t0 t1)].
  have h := nseq4_P t1. destruct (nseq4 t1) as [[a p] t2]. destruct a; [exact h|].
  destruct (ds t2) as [[c' t3]|]; [|discriminate].
  have h' := IH c' t2 t3. destruct (dwalk c' t2 t3 l) as [[a' p'] t4]. exact h'.
Qed.

Lemma walk_P l t : fst (fst (walk l t)) -> P (walk l t).2.
Proof.
  unfold walk. have h1 := nseq4_P t. destruct (nseq4 t) as [[a p] t1]. destruct a; [exact h1|].
  destruct l as [|d l0]; [discriminate|]. destruct (ds t1) as [[c t2]|]; [|discriminate].
  have h2 := dwalk_P c (d :: l0) t1 t2. destruct (dwalk c t1 t2 (d :: l0)) as [[a' p'] t3]. exact h2.
Qed.
End Walk.
