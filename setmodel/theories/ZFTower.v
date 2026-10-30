(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import ZFTrees.

(** * A tower of small universes and coded trees

    [tower n] is a type of codes [U n : Type@{i}] with decoding [El n],
    closed under the type formers that the universe axioms of [IZFU] need.
    [Vc n] are the trees whose index types are coded at level [n]; their
    embeddings into [V] form the universe [𝕍 n] ([ZFTreeUniv.v]).  Tree
    description [δc] on [Vc n] gives a code of an element of [𝕍 n] as a
    function of the element.

    Main results: [embed_univ_code] (a code of [𝕍 n] at level [S n]) and
    [code_spec].

    Axioms: [tower], [code_below], [lift], [El_lift], [δc], [descc1],
    [descc_inj].  Model in ZF + inaccessibles [λ_0 < λ_1 < … < κ] with
    [Type@{i} := V_κ]: [U n := V_{λ_n}], [El := id], codes are the sets they
    interpret. *)

Inductive Wt (A : Type@{ZFTrees.i}) (B : A -> Type@{ZFTrees.i}) : Type@{ZFTrees.i} :=
  wsup (a : A) (f : B a -> Wt A B).
Arguments wsup {_ _} _ _.

(** ** The tower *)

(** [El]-equations are Leibniz equalities of types, used only through
    [eq_rect] ([cst] below). *)
Record Closed (U : Type@{ZFTrees.i}) (El : U -> Type@{ZFTrees.i}) : Type@{ZFTrees.j} := {
  c_Prop : Prop -> U ; El_Prop : forall P, El (c_Prop P) = P ;
  c_PropU : U ; El_PropU : El c_PropU = Prop ;
  c_bool : U ; El_bool : El c_bool = bool ;
  c_nat : U ; El_nat : El c_nat = nat ;
  c_sig : forall c, (El c -> U) -> U ;
  El_sig : forall c d, El (c_sig c d) = {a : El c & El (d a)} ;
  c_pi : forall c, (El c -> U) -> U ;
  El_pi : forall c d, El (c_pi c d) = forall a : El c, El (d a) ;
  c_W : forall c, (El c -> U) -> U ;
  El_W : forall c d, El (c_W c d) = Wt (El c) (fun a => El (d a)) }.
Arguments c_Prop {_ _} _ _. Arguments El_Prop {_ _} _ _.
Arguments c_PropU {_ _} _. Arguments El_PropU {_ _} _.
Arguments c_bool {_ _} _. Arguments El_bool {_ _} _.
Arguments c_nat {_ _} _. Arguments El_nat {_ _} _.
Arguments c_sig {_ _} _ _ _. Arguments El_sig {_ _} _ _ _.
Arguments c_pi {_ _} _ _ _. Arguments El_pi {_ _} _ _ _.
Arguments c_W {_ _} _ _ _. Arguments El_W {_ _} _ _ _.

Record SmallUniv : Type@{ZFTrees.j} :=
  { Ucar : Type@{ZFTrees.i} ; Uel : Ucar -> Type@{ZFTrees.i} ; Ucl : Closed Ucar Uel }.

(** [U n := V_{λ_n}], [El := id]: [V_{λ_n}] is closed under these formers
    since [λ_n] is inaccessible, and [Prop := {0,1}] is in it. *)
Axiom tower : nat -> SmallUniv.
Abbreviation U n := (Ucar (tower n)).
Abbreviation El n := (Uel (tower n)).
Abbreviation CL n := (Ucl (tower n)).

(** [V_{λ_n} ∈ V_{λ_{n+1}}] and [V_{λ_n} ⊆ V_{λ_{n+1}}]: [lift := id]. *)
Axiom code_below : forall n, { c : U (S n) & El (S n) c = U n }.
Axiom lift : forall n, U n -> U (S n).
Axiom El_lift : forall n c, El (S n) (lift n c) = El n c.

Abbreviation cst e x := (eq_rect _ (fun T => T) x _ e).

Lemma cst_cst {A B : Type} (e : A = B) (x : A) : cst (eq_sym e) (cst e x) = x.
Proof. destruct e; reflexivity. Qed.

Lemma cst_cst' {A B : Type} (e : A = B) (y : B) : cst e (cst (eq_sym e) y) = y.
Proof. destruct e; reflexivity. Qed.

Lemma cst_fun {X T : Type} (e : T = Prop) (P : X -> Prop) :
  (fun a => cst e (cst (eq_sym e) (P a))) = P.
Proof. subst T; reflexivity. Qed.

(** ** Coded trees *)

Definition Vc (n : nat) : Type@{ZFTrees.i} := Wt (U n) (El n).

Fixpoint embed {n} (t : Vc n) : V :=
  match t with wsup c f => sup (fun a : El n c => embed (f a)) end.

Definition root {n} (t : Vc n) : U n := match t with wsup c _ => c end.
Definition kids {n} (t : Vc n) : El n (root t) -> Vc n := match t with wsup _ f => f end.

Lemma embed_kids {n} (t : Vc n) : embed t = sup (fun a => embed (kids t a)).
Proof. destruct t; reflexivity. Qed.

(** Tree description on coded trees, as [δ] on [V].  Model: the canonical
    coded tree of the set denoted, [canon_n X := wsup X canon_n] (every set
    in [V_{λ_n}] is a code since [El = id]). *)
Axiom δc : forall n, (Vc n -> Prop) -> Vc n.
Axiom descc1 : forall n (P : Vc n -> Prop),
  (exists t : Vc n, forall t', P t' <-> embed t' ≈ embed t) -> P (δc n P).
(** Model: the children map of [canon_n X] is [canon_n] on [X], injective
    since [embed (canon_n x) ≈ x]; [canon_n ∅] has no children. *)
Axiom descc_inj : forall n (P : Vc n -> Prop) a a',
  (exists t : Vc n, forall t', P t' <-> embed t' ≈ embed t) ->
  embed (kids (δc n P) a) ≈ embed (kids (δc n P) a') -> a = a'.

Definition code n (s : V) : Vc n := δc n (fun t => embed t ≈ s).

Lemma code_class n s : (exists t : Vc n, s ≈ embed t) ->
  exists t : Vc n, forall t' : Vc n, embed t' ≈ s <-> embed t' ≈ embed t.
Proof.
  intros [t e]. exists t; intros t'; split; intros h.
  - exact (eqv_trans _ _ _ h e).
  - exact (eqv_trans _ _ _ h (eqv_sym _ _ e)).
Qed.

Lemma code_spec n s : (exists t : Vc n, s ≈ embed t) -> embed (code n s) ≈ s.
Proof. intros h. exact (descc1 n (fun t => embed t ≈ s) (code_class n s h)). Qed.

Lemma code_inj n s a a' : (exists t : Vc n, s ≈ embed t) ->
  embed (kids (code n s) a) ≈ embed (kids (code n s) a') -> a = a'.
Proof. intros h. exact (descc_inj n (fun t => embed t ≈ s) a a' (code_class n s h)). Qed.

(** ** A code of [Vc n] at level [S n] *)

Section Hierarchy.
  Context (n : nat).

  Fixpoint up (t : Vc n) : Vc (S n) :=
    match t with wsup c f => wsup (lift n c) (fun a => up (f (cst (El_lift n c) a))) end.

  Lemma embed_up t : embed (up t) ≈ embed t.
  Proof.
    induction t as [c f IH]; split.
    - intros a; exists (cst (El_lift n c) a); apply IH.
    - intros a; exists (cst (eq_sym (El_lift n c)) a); cbn; rewrite cst_cst'; apply IH.
  Qed.

  (* [X] is the decoding of the code of [U n]; generic so that [e] can be [subst]ed. *)
  Fixpoint down {X} (e : X = U n) (w : Wt X (fun x => El (S n) (lift n (cst e x)))) : Vc n :=
    match w with
    | wsup x g => wsup (cst e x) (fun a => down e (g (cst (eq_sym (El_lift n _)) a)))
    end.

  Lemma down_onto {X} (e : X = U n) (t : Vc n) : exists w, embed (down e w) ≈ embed t.
  Proof.
    subst X.
    pose (fix gen (t : Vc n) : Wt (U n) (fun c => El (S n) (lift n c)) :=
            match t with wsup c f => wsup c (fun b => gen (f (cst (El_lift n c) b))) end) as gen.
    exists (gen t). induction t as [c f IH]; split.
    - intros a; exists a; cbn; rewrite cst_cst'; apply IH.
    - intros a; exists a; cbn; rewrite cst_cst'; apply IH.
  Qed.

  Definition univ_code : Vc (S n) :=
    let e := projT2 (code_below n) in
    wsup (c_W (CL (S n)) (projT1 (code_below n)) (fun x => lift n (cst e x)))
      (fun w => up (down e (cst (El_W (CL (S n)) _ _) w))).

  Lemma embed_univ_code : embed univ_code ≈ sup (fun t : Vc n => embed t).
  Proof.
    split.
    - intros w; eexists; apply embed_up.
    - intros t. destruct (down_onto (projT2 (code_below n)) t) as [w hw].
      exists (cst (eq_sym (El_W (CL (S n)) _ _)) w); cbn; rewrite cst_cst'.
      exact (eqv_trans _ _ _ (embed_up _) hw).
  Qed.
End Hierarchy.

(** ** Decoding helpers for the closure proofs *)

Section Codes.
  Context (n : nat).

  Definition unsig {c d} (p : El n (c_sig (CL n) c d)) : {a : El n c & El n (d a)} :=
    cst (El_sig (CL n) c d) p.
  Definition resig {c d} (p : {a : El n c & El n (d a)}) : El n (c_sig (CL n) c d) :=
    cst (eq_sym (El_sig (CL n) c d)) p.
  Lemma unsig_resig {c d} p : @unsig c d (resig p) = p.
  Proof. apply cst_cst'. Qed.

  Definition toP {P : Prop} (x : El n (c_Prop (CL n) P)) : P := cst (El_Prop (CL n) P) x.
  Definition ofP {P : Prop} (p : P) : El n (c_Prop (CL n) P) := cst (eq_sym (El_Prop (CL n) P)) p.

  Let cP : U n := c_PropU (CL n).
  Definition dec {c} (P : El n (c_pi (CL n) c (fun _ => cP))) : El n c -> Prop :=
    fun a => cst (El_PropU (CL n)) (cst (El_pi (CL n) c (fun _ => cP)) P a).
  Definition enc {c} (P : El n c -> Prop) : El n (c_pi (CL n) c (fun _ => cP)) :=
    cst (eq_sym (El_pi (CL n) c (fun _ => cP))) (fun a => cst (eq_sym (El_PropU (CL n))) (P a)).

  Lemma dec_enc {c} (P : El n c -> Prop) : dec (enc P) = P.
  Proof.
    unfold dec, enc. rewrite cst_cst'. apply cst_fun.
  Qed.
End Codes.
Global Opaque unsig resig toP ofP dec enc.
