(* Distributed under the terms of the MIT license. *)
From Stdlib.Logic Require Import PropExtensionality FunctionalExtensionality.
From MetaRocq.SetModel Require Import ZFTrees.

(** * A tower of small universes and coded trees

    Each level [l] (a number [n] or [ltop]) is a type of codes
    [U l : Type@{i}] with decoding [El l], closed under the type formers that
    the universe axioms of [IZFU] need.  [Vc l] are the trees whose index
    types are coded at level [l]; their embeddings into [V] form [𝕍 l]
    ([in_univ l]).  Tree description [δc] on [Vc l] gives a code of an element
    of [𝕍 l] as a function of the element.

    Main results: [code_spec], [code_sound], [code_inj]; [embed_univ_code]
    (a code of [𝕍 n] at any level above [n]); closure of [𝕍 l] under the
    raw set operations ([in_univ_*]).

    Axioms: [tower], [δc], [descc1], [propositional_extensionality],
    [functional_extensionality_dep].  Model in ZF + inaccessibles
    [λ_0 < λ_1 < … < κ' < κ] with [Type@{i} := V_κ]: [U n := V_{λ_n}],
    [U ltop := V_κ'], [El := id], codes are the sets they interpret. *)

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

(** [V_{λ}] inside [V_{λ'}] for [λ < λ']: a code of the smaller universe and
    an inclusion of codes. *)
Record Below (A B : SmallUniv) : Type@{ZFTrees.j} := {
  b_code : Ucar B ; El_b_code : Uel B b_code = Ucar A ;
  b_lift : Ucar A -> Ucar B ; El_b_lift : forall c, Uel B (b_lift c) = Uel A c }.
Arguments b_code {_ _} _. Arguments El_b_code {_ _} _.
Arguments b_lift {_ _} _ _. Arguments El_b_lift {_ _} _ _.

(** The levels [n] and a level [ltop] above all of them, which carries the
    model ([ZFTreeOps.v]). *)
Inductive Lv : Type := lvl (n : nat) | ltop.
Coercion lvl : nat >-> Lv.

Record Tower : Type@{ZFTrees.j} := {
  level : Lv -> SmallUniv ;
  step : forall n : nat, Below (level n) (level (S n)) ;
  to_top : forall n : nat, Below (level n) (level ltop) }.

(** [level n := V_{λ_n}], [level ltop := V_κ'] for inaccessibles
    [λ_0 < λ_1 < … < κ' < κ], with [El := id], closed under these formers
    ([Prop := {0,1}]); [b_code := V_λ], [b_lift := id]. *)
Axiom tower : Tower.

Abbreviation U n := (Ucar (level tower n)).
Abbreviation El n := (Uel (level tower n)).
Abbreviation CL n := (Ucl (level tower n)).

Abbreviation cst e x := (eq_rect _ (fun T => T) x _ e).

Lemma cst_cst {A B : Type} (e : A = B) (x : A) : cst (eq_sym e) (cst e x) = x.
Proof. destruct e; reflexivity. Qed.

Lemma cst_cst' {A B : Type} (e : A = B) (y : B) : cst e (cst (eq_sym e) y) = y.
Proof. destruct e; reflexivity. Qed.

Lemma cst_fun {X T : Type} (e : T = Prop) (P : X -> Prop) :
  (fun a => cst e (cst (eq_sym e) (P a))) = P.
Proof. subst T; reflexivity. Qed.

(** ** Coded trees *)

Definition Vc (n : Lv) : Type@{ZFTrees.i} := Wt (U n) (El n).

Fixpoint embed {n} (t : Vc n) : V :=
  match t with wsup c f => sup (fun a : El n c => embed (f a)) end.

Definition root {n} (t : Vc n) : U n := match t with wsup c _ => c end.
Definition kids {n} (t : Vc n) : El n (root t) -> Vc n := match t with wsup _ f => f end.

Lemma embed_kids {n} (t : Vc n) : embed t = sup (fun a => embed (kids t a)).
Proof. destruct t; reflexivity. Qed.

(** Tree description on coded trees: [δc l P] satisfies [P] if [P] is a
    bisimulation class.  Model: the canonical coded tree of the set denoted,
    [canon X := wsup X canon] (every set in [U l] is a code since [El = id]). *)
Axiom δc : forall n, (Vc n -> Prop) -> Vc n.
Axiom descc1 : forall n (P : Vc n -> Prop),
  (exists t : Vc n, forall t', P t' <-> embed t' ≈ embed t) -> P (δc n P).
(** ** Decoding helpers for the closure proofs *)

Section Codes.
  Context (n : Lv).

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

  Lemma resig_unsig {c d} p : @resig c d (unsig p) = p.
  Proof. apply cst_cst. Qed.

  Lemma dec_inj {c} (P Q : El n (c_pi (CL n) c (fun _ => cP))) : dec P = dec Q -> P = Q.
  Proof.
    unfold dec. intros e.
    rewrite <- (cst_cst (El_pi (CL n) c (fun _ => cP)) P), <- (cst_cst (El_pi (CL n) c (fun _ => cP)) Q).
    f_equal. apply functional_extensionality_dep; intros a.
    rewrite <- (cst_cst (El_PropU (CL n)) (cst _ P a)), <- (cst_cst (El_PropU (CL n)) (cst _ Q a)).
    f_equal. exact (f_equal (fun F => F a) e).
  Qed.

  Lemma El_Prop_irrel {P : Prop} (x y : El n (c_Prop (CL n) P)) : x = y.
  Proof.
    revert x y; generalize (El_Prop (CL n) P); generalize (El n (c_Prop (CL n) P)).
    intros T e; subst T; apply proof_irrel.
  Qed.
End Codes.
Global Opaque unsig resig toP ofP dec enc.

(** ** Coded trees with injective children

    [qtree t] has the children of [t] up to bisimilarity, once each: its
    index type is the quotient of that of [t] by bisimilarity of children,
    coded as the predicates [qrel t b], and the child at a class is the
    [δc]-tree of the class.  So [code n s] has injective children
    ([code_inj]). *)

Definition qrel {n} (t : Vc n) (b b' : El n (root t)) : Prop :=
  embed (kids t b) ≈ embed (kids t b').

Definition qroot {n} (t : Vc n) : U n :=
  c_sig (CL n) (c_pi (CL n) (root t) (fun _ => c_PropU (CL n)))
    (fun Q => c_Prop (CL n) (exists b, dec n Q = qrel t b)).

Definition qpred {n} (t : Vc n) (q : El n (qroot t)) : El n (root t) -> Prop :=
  dec n (projT1 (unsig n q)).

Definition qkid {n} (t : Vc n) (q : El n (qroot t)) : Vc n :=
  δc n (fun u => exists b, qpred t q = qrel t b /\ embed u ≈ embed (kids t b)).

Definition qtree {n} (t : Vc n) : Vc n := wsup (qroot t) (qkid t).

Section Quot.
  Context {n : Lv} (t : Vc n).

  Lemma qpred_spec q : exists b, qpred t q = qrel t b.
  Proof. exact (toP n (projT2 (unsig n q))). Qed.

  Lemma qrel_eq b b' : qrel t b b' -> qrel t b = qrel t b'.
  Proof.
    intros e; apply functional_extensionality; intros x.
    apply propositional_extensionality; unfold qrel; split; intros h.
    - exact (eqv_trans _ _ _ (eqv_sym _ _ e) h).
    - exact (eqv_trans _ _ _ e h).
  Qed.

  Lemma qrel_inv b b' : qrel t b = qrel t b' -> qrel t b b'.
  Proof. intros e; rewrite e; apply eqv_refl. Qed.

  Lemma qkid_spec q b : qpred t q = qrel t b -> embed (qkid t q) ≈ embed (kids t b).
  Proof.
    intros hq.
    assert (back : forall u : Vc n, (exists b', qpred t q = qrel t b' /\ embed u ≈ embed (kids t b')) ->
                             embed u ≈ embed (kids t b)).
    { intros u [b' [hb' e]]. rewrite hq in hb'.
      exact (eqv_trans _ _ _ e (eqv_sym _ _ (qrel_inv _ _ hb'))). }
    apply back, (descc1 n (fun u => exists b, qpred t q = qrel t b /\ embed u ≈ embed (kids t b))).
    exists (kids t b); intros u; split; [apply back |].
    intros e; exists b; split; [exact hq | exact e].
  Qed.

  Lemma embed_qtree : embed (qtree t) ≈ embed t.
  Proof.
    rewrite (embed_kids t); split.
    - intros q; destruct (qpred_spec q) as [b hb]; exists b; exact (qkid_spec q b hb).
    - intros b.
      set (q := resig n (d := fun Q => c_Prop (CL n) (exists b, dec n Q = qrel t b))
                  (existT _ (enc n (qrel t b)) (ofP n (ex_intro _ b (dec_enc n _))))).
      exists q. apply qkid_spec. unfold q, qpred; rewrite unsig_resig; apply dec_enc.
  Qed.

  Lemma qkid_inj q q' : embed (qkid t q) ≈ embed (qkid t q') -> q = q'.
  Proof.
    intros e. destruct (qpred_spec q) as [b hb], (qpred_spec q') as [b' hb'].
    pose proof (eqv_trans _ _ _ (eqv_sym _ _ (qkid_spec q b hb))
                  (eqv_trans _ _ _ e (qkid_spec q' b' hb'))) as ebb.
    pose proof (eq_trans hb (eq_trans (qrel_eq _ _ ebb) (eq_sym hb'))) as ep.
    rewrite <- (resig_unsig n q), <- (resig_unsig n q'); f_equal.
    unfold qpred in ep. destruct (unsig n q) as [Q p], (unsig n q') as [Q' p']; cbn in ep.
    apply dec_inj in ep; subst Q'. f_equal; apply El_Prop_irrel.
  Qed.
End Quot.

Definition code n (s : V) : Vc n := qtree (δc n (fun t => embed t ≈ s)).

Lemma code_spec n s : (exists t : Vc n, s ≈ embed t) -> embed (code n s) ≈ s.
Proof.
  intros [t e]. refine (eqv_trans _ _ _ (embed_qtree _) (descc1 n (fun t => embed t ≈ s) _)).
  exists t; intros t'; split; intros h.
  - exact (eqv_trans _ _ _ h e).
  - exact (eqv_trans _ _ _ h (eqv_sym _ _ e)).
Qed.

Lemma code_inj n s a a' :
  embed (kids (code n s) a) ≈ embed (kids (code n s) a') -> a = a'.
Proof. apply qkid_inj. Qed.

Lemma code_sound n s s' : s ≈ s' -> code n s = code n s'.
Proof.
  intros e; unfold code; do 2 f_equal; apply functional_extensionality; intros t.
  apply propositional_extensionality; split; intros h.
  - exact (eqv_trans _ _ _ h e).
  - exact (eqv_trans _ _ _ h (eqv_sym _ _ e)).
Qed.

(** ** A code of [Vc m] at a level [n] above *)

Section Hierarchy.
  Context {m n : Lv} (h : Below (level tower m) (level tower n)).

  Fixpoint up (t : Vc m) : Vc n :=
    match t with wsup c f => wsup (b_lift h c) (fun a => up (f (cst (El_b_lift h c) a))) end.

  Lemma embed_up t : embed (up t) ≈ embed t.
  Proof.
    induction t as [c f IH]; split.
    - intros a; exists (cst (El_b_lift h c) a); apply IH.
    - intros a; exists (cst (eq_sym (El_b_lift h c)) a); cbn; rewrite cst_cst'; apply IH.
  Qed.

  (* [X] is the decoding of the code of [U m]; generic so that [e] can be [subst]ed. *)
  Fixpoint down {X} (e : X = U m) (w : Wt X (fun x => El n (b_lift h (cst e x)))) : Vc m :=
    match w with
    | wsup x g => wsup (cst e x) (fun a => down e (g (cst (eq_sym (El_b_lift h _)) a)))
    end.

  Lemma down_onto {X} (e : X = U m) (t : Vc m) : exists w, embed (down e w) ≈ embed t.
  Proof.
    subst X.
    pose (fix gen (t : Vc m) : Wt (U m) (fun c => El n (b_lift h c)) :=
            match t with wsup c f => wsup c (fun b => gen (f (cst (El_b_lift h c) b))) end) as gen.
    exists (gen t). induction t as [c f IH]; split.
    - intros a; exists a; cbn; rewrite cst_cst'; apply IH.
    - intros a; exists a; cbn; rewrite cst_cst'; apply IH.
  Qed.

  Definition univ_code : Vc n :=
    let e := El_b_code h in
    wsup (c_W (CL n) (b_code h) (fun x => b_lift h (cst e x)))
      (fun w => up (down e (cst (El_W (CL n) _ _) w))).

  Lemma embed_univ_code : embed univ_code ≈ sup (fun t : Vc m => embed t).
  Proof.
    split.
    - intros w; eexists; apply embed_up.
    - intros t. destruct (down_onto (El_b_code h) t) as [w hw].
      exists (cst (eq_sym (El_W (CL n) _ _)) w); cbn; rewrite cst_cst'.
      exact (eqv_trans _ _ _ (embed_up _) hw).
  Qed.
End Hierarchy.

(** ** Universes of raw trees

    [in_univ l s]: [s] is bisimilar to a tree coded at level [l].  The
    closure lemmas hold at every level, including [ltop]. *)

Definition univ_tree (l : Lv) : V := sup (fun t : Vc l => embed t).
Definition in_univ l (s : V) : Prop := mem s (univ_tree l).

Lemma in_univ_embed n (t : Vc n) : in_univ n (embed t).
Proof. exists t; apply eqv_refl. Qed.

Lemma in_univ_eqv n s s' : s ≈ s' -> in_univ n s -> in_univ n s'.
Proof. apply mem_eqv_l. Qed.

Lemma in_univ_mem n s s' : mem s s' -> in_univ n s' -> in_univ n s.
Proof.
  intros h [[c f] e]. destruct (mem_eqv_r _ _ _ e h) as [a ea]. exists (f a); exact ea.
Qed.

Lemma in_univ_up {m n} (h : Below (level tower m) (level tower n)) s :
  in_univ m s -> in_univ n s.
Proof.
  intros [t e]. exists (up h t). exact (eqv_trans _ _ _ e (eqv_sym _ _ (embed_up h t))).
Qed.

Lemma in_univ_univ {m n} (h : Below (level tower m) (level tower n)) : in_univ n (univ_tree m).
Proof. exists (univ_code h). exact (eqv_sym _ _ (embed_univ_code h)). Qed.

Lemma mem_embed {l} z (t : Vc l) : mem z (embed t) <-> exists b, z ≈ embed (kids t b).
Proof. rewrite (embed_kids t). split; intros h; exact h. Qed.

(** A tree is in [𝕍 n] if its children are, and its index type is the
    image of a coded type, up to bisimilarity of children. *)
Lemma in_univ_sup n (c : U n) {A : Type@{ZFTrees.i}} (k : El n c -> A) (f : A -> V) :
  (forall x, exists a, f (k a) ≈ f x) -> (forall x, in_univ n (f x)) -> in_univ n (sup f).
Proof.
  intros hk hf. exists (wsup c (fun a => code n (f (k a)))). split.
  - intros x. destruct (hk x) as [a e]. exists a.
    exact (eqv_trans _ _ _ (eqv_sym _ _ e) (eqv_sym _ _ (code_spec n _ (hf _)))).
  - intros a. exists (k a). exact (eqv_sym _ _ (code_spec n _ (hf _))).
Qed.

Lemma in_univ_sup_eq n (c : U n) {A : Type@{ZFTrees.i}} (e : El n c = A) (f : A -> V) :
  (forall x, in_univ n (f x)) -> in_univ n (sup f).
Proof.
  apply (in_univ_sup n c (fun a => cst e a)). intros x.
  exists (cst (eq_sym e) x). rewrite cst_cst'. apply eqv_refl.
Qed.

(** ** Raw operations in a universe *)

(** A comprehension over a coded index type. *)
Lemma in_univ_comp n (c : U n) (P : El n c -> Prop) (g : El n c -> V) :
  (forall a, in_univ n (g a)) -> in_univ n (sup (fun p : sigT (fun a : El n c => P a) => g (projT1 p))).
Proof.
  intros hg. apply (in_univ_sup n (c_sig (CL n) c (fun a => c_Prop (CL n) (P a)))
                      (fun p => existT P (projT1 (unsig n p)) (toP n (projT2 (unsig n p))))).
  - intros [a q]. exists (resig n (existT _ a (ofP n q))). rewrite unsig_resig. apply eqv_refl.
  - intros p; apply hg.
Qed.

Lemma in_univ_empty n : in_univ n empty_tree.
Proof. apply (in_univ_sup_eq n _ (El_Prop (CL n) False)). intros []. Qed.

Lemma in_univ_pair n s t : in_univ n s -> in_univ n t -> in_univ n (pair_tree s t).
Proof. intros hs ht. apply (in_univ_sup_eq n _ (El_bool (CL n))). intros [|]; assumption. Qed.

Lemma in_univ_omega n : in_univ n omega_tree.
Proof.
  apply (in_univ_sup_eq n _ (El_nat (CL n))). intros k; induction k as [|k IH].
  - apply in_univ_empty.
  - apply in_univ_pair; [| apply in_univ_pair]; exact IH.
Qed.

Lemma in_univ_pow n v : in_univ n v -> in_univ n (pow_tree v).
Proof.
  intros hv. apply (in_univ_eqv n _ _ (pow_tree_eqv _ _ (code_spec n v hv))).
  destruct (code n v) as [c f]; cbn.
  apply (in_univ_sup n (c_pi (CL n) c (fun _ => c_PropU (CL n))) (dec n)).
  - intros P. exists (enc n P). rewrite dec_enc. apply eqv_refl.
  - intros P. apply in_univ_comp. intros a; apply in_univ_embed.
Qed.

Lemma in_univ_comp_tree l v P : in_univ l v -> in_univ l (comp_tree v P).
Proof.
  intros hv. exact (in_univ_mem l _ _ (mem_sub (pow_tree v) (fun a => P (sub v a))) (in_univ_pow l v hv)).
Qed.

Lemma in_univ_union l v : in_univ l v -> in_univ l (union_tree v).
Proof.
  intros [t e]; change (v ≈ embed t) in e.
  apply (in_univ_eqv l _ _ (union_tree_eqv _ _ (eqv_sym _ _ e))).
  rewrite (embed_kids t).
  apply (in_univ_eqv l (sup (fun p : {a : El l (root t) & El l (root (kids t a))} =>
                               embed (kids (kids t (projT1 p)) (projT2 p))))).
  - apply eqv_ext; intros z hz.
    + destruct hz as [[a b] hz]. apply mem_union_tree. exists a. apply mem_embed. exists b; exact hz.
    + apply mem_union_tree in hz. destruct hz as [a hz]. apply mem_embed in hz.
      destruct hz as [b hz]. exists (existT _ a b). exact hz.
  - apply (in_univ_sup l (c_sig (CL l) (root t) (fun a => root (kids t a))) (unsig l)).
    + intros p. exists (resig l p). rewrite unsig_resig. apply eqv_refl.
    + intros p. apply in_univ_embed.
Qed.

Lemma in_univ_repl l v F : (forall y y', y ≈ y' -> F y ≈ F y') ->
  (forall y, in_univ l (F y)) -> in_univ l v -> in_univ l (repl_tree v F).
Proof.
  intros hF hFl [t e]; change (v ≈ embed t) in e.
  apply (in_univ_eqv l (repl_tree (embed t) F)).
  - apply eqv_ext; intros z hz; apply mem_repl_tree in hz as [a hz]; apply mem_repl_tree.
    + destruct (eqv_sub _ _ a (eqv_sym _ _ e)) as [b eb].
      exists b. exact (eqv_trans _ _ _ hz (hF _ _ eb)).
    + destruct (eqv_sub _ _ a e) as [b eb].
      exists b. exact (eqv_trans _ _ _ hz (hF _ _ eb)).
  - rewrite (embed_kids t). apply (in_univ_sup_eq l (root t) eq_refl). intros a; apply hFl.
Qed.
