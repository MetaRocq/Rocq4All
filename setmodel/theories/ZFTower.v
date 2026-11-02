(* Distributed under the terms of the MIT license. *)
From Stdlib.Logic Require Import PropExtensionality FunctionalExtensionality.
From MetaRocq.SetModel Require Import ZFTrees.

(** * A tower of small universes and coded trees

    Each level [l] (a number [n] or [ltop]) is a type of codes
    [U l : Type@{i}] with decoding [El l], closed under the type formers that
    the universe axioms of [IZFU] need.  [Vc l] are the trees whose index
    types are coded at level [l]; their embeddings into [V] form [𝕍 l]
    ([in_univ l]).

    Main results: [embed_univ_code] (a code of [𝕍 n] at any level above
    [n]); closure of [𝕍 l] under the raw set operations ([in_univ_*]), and
    under images and unions of functional families ([in_univ_img],
    [in_univ_img_union]), by collection ([coll]).

    Axioms: [tower], [propositional_extensionality],
    [functional_extensionality_dep].  Model in ZFC + inaccessibles
    [λ_0 < λ_1 < … < κ' < κ < κ_j], [κ'] the first above all [λ_n] (their
    supremum has cofinality ω), [Type@{i} := V_κ], [Type@{j} := V_{κ_j}]:
    [U n := V_{λ_n}], [U ltop := V_κ'], [El := id], codes are the sets they
    interpret.  ZF suffices, reading "inaccessible" as Grothendieck universe. *)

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
  to_top : forall n : nat, Below (level n) (level ltop) ;
  coll : forall (l : Lv) (c : Ucar (level l))
           (R : Uel (level l) c -> Wt (Ucar (level l)) (Uel (level l)) -> Prop),
      (forall x, exists t, R x t) ->
      exists (e : Ucar (level l)) (h : Uel (level l) e -> Wt (Ucar (level l)) (Uel (level l))),
        forall x, exists y, R x (h y) }.

(** [level n := V_{λ_n}], [level ltop := V_κ'], [El := id], closed under
    these formers ([Prop := 2], [c_Prop P] the truth value of [P]);
    [b_code := V_λ], [b_lift := id].  [coll] is collection at [λ]: every tree
    in [Wt (U l) (El l)] has rank < [λ] (induction on the tree, [λ] regular),
    though the type is not in [V_λ].  With choice, [e := c] and [h] chooses
    witnesses; without, [e] is the set of the minimal-rank witnesses, in
    [V_λ] as [V_λ] is a Grothendieck universe, and [h := id]. *)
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
    image of a coded type, up to bisimilarity of children.  [coll] collects
    codes of the children; the collected codes are filtered to those that
    code a child. *)
Lemma in_univ_sup n (c : U n) {A : Type@{ZFTrees.i}} (k : El n c -> A) (f : A -> V) :
  (forall x, exists a, f (k a) ≈ f x) -> (forall x, in_univ n (f x)) -> in_univ n (sup f).
Proof.
  intros hk hf.
  destruct (coll tower n c (fun a t => f (k a) ≈ embed t) (fun a => hf (k a))) as [e [h hh]].
  pose (d := fun y => c_Prop (CL n) (exists a, f (k a) ≈ embed (h y))).
  exists (wsup (c_sig (CL n) e d) (fun p => h (projT1 (unsig n p)))). split.
  - intros x. destruct (hk x) as [a ea]. destruct (hh a) as [y hy].
    exists (resig n (d := d) (existT _ y (ofP n (ex_intro _ a hy)))).
    rewrite unsig_resig. exact (eqv_trans _ _ _ (eqv_sym _ _ ea) hy).
  - intros p. destruct (toP n (projT2 (unsig n p))) as [a ha]. exists (k a). exact ha.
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
  intros [t e]; change (v ≈ embed t) in e.
  apply (in_univ_eqv n _ _ (pow_tree_eqv _ _ (eqv_sym _ _ e))).
  destruct t as [c f]; cbn.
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

(** ** Images and unions of functional families, by collection

    [S y] is a functional relation (up to [≈]) for the members [y] of [v];
    its values are in [𝕍 n].  Then the set of values, and their union, are
    in [𝕍 n]. *)

Lemma in_univ_img n v (S : V -> V -> Prop) X :
  in_univ n v ->
  (forall y y' s, y ≈ y' -> S y s -> S y' s) ->
  (forall y s s', mem y v -> S y s -> S y s' -> s ≈ s') ->
  (forall y s, mem y v -> S y s -> in_univ n s) ->
  (forall z, mem z X <-> exists y s, mem y v /\ S y s /\ z ≈ s) ->
  in_univ n X.
Proof.
  intros [t et] hS fS sS hX; change (v ≈ embed t) in et.
  assert (hm : forall x, mem (embed (kids t x)) v).
  { intros x. apply (mem_eqv_r _ _ _ (eqv_sym _ _ et)), mem_embed. exists x; apply eqv_refl. }
  pose (c := c_sig (CL n) (root t) (fun x => c_Prop (CL n) (exists s, S (embed (kids t x)) s))).
  destruct (coll tower n c (fun p u => exists s, S (embed (kids t (projT1 (unsig n p)))) s /\ s ≈ embed u))
    as [e [h hh]].
  { intros p. destruct (toP n (projT2 (unsig n p))) as [s hs].
    destruct (sS _ _ (hm _) hs) as [u eu]. exists u, s. split; [exact hs | exact eu]. }
  pose (d := fun j => c_Prop (CL n) (exists y s, mem y v /\ S y s /\ s ≈ embed (h j))).
  apply (in_univ_eqv n (embed (wsup (c_sig (CL n) e d) (fun q => h (projT1 (unsig n q))))));
    [| apply in_univ_embed].
  apply eqv_ext; intros z hz.
  - apply mem_embed in hz. destruct hz as [q hz]. cbn in hz.
    destruct (toP n (projT2 (unsig n q))) as [y [s [hy [hs es]]]].
    apply hX. exists y, s. split; [exact hy | split; [exact hs |]].
    exact (eqv_trans _ _ _ hz (eqv_sym _ _ es)).
  - apply hX in hz. destruct hz as [y [s [hy [hs hz]]]].
    apply (mem_eqv_r _ _ _ et), mem_embed in hy. destruct hy as [x ex].
    pose proof (hS _ _ _ ex hs) as hs'.
    destruct (hh (resig n (existT _ x (ofP n (ex_intro _ s hs'))))) as [j [s' [hs'' ej]]].
    rewrite unsig_resig in hs''. cbn in hs''.
    pose proof (fS _ _ _ (hm x) hs' hs'') as ess'.
    apply mem_embed.
    exists (resig n (d := d) (existT _ j (ofP n (ex_intro _ (embed (kids t x))
              (ex_intro _ s' (conj (hm x) (conj hs'' ej))))))).
    cbn. rewrite unsig_resig. exact (eqv_trans _ _ _ hz (eqv_trans _ _ _ ess' ej)).
Qed.

Lemma in_univ_img_union n v (S : V -> V -> Prop) X :
  in_univ n v ->
  (forall y y' s, y ≈ y' -> S y s -> S y' s) ->
  (forall y s s', mem y v -> S y s -> S y s' -> s ≈ s') ->
  (forall y s, mem y v -> S y s -> in_univ n s) ->
  (forall z, mem z X <-> exists y s, mem y v /\ S y s /\ mem z s) ->
  in_univ n X.
Proof.
  intros hv hS fS sS hX.
  pose (Y := sup (fun p : {b : idx v & {u : Vc n | exists s, S (sub v b) s /\ s ≈ embed u}} =>
                    embed (proj1_sig (projT2 p)))).
  assert (hY : in_univ n Y).
  { apply (in_univ_img n v (fun y s => exists s0, S y s0 /\ s0 ≈ s) Y hv).
    - intros y y' s e [s0 [h0 e0]]. exists s0. split; [exact (hS _ _ _ e h0) | exact e0].
    - intros y s s' hy [s0 [h0 e0]] [s1 [h1 e1]].
      exact (eqv_trans _ _ _ (eqv_sym _ _ e0) (eqv_trans _ _ _ (fS _ _ _ hy h0 h1) e1)).
    - intros y s hy [s0 [h0 e0]]. exact (in_univ_eqv n _ _ e0 (sS _ _ hy h0)).
    - intros z; split.
      + intros [[b [u [s [hs es]]]] hz]. cbn in hz. exists (sub v b), (embed u).
        split; [apply mem_sub | split; [exists s; split; [exact hs | exact es] | exact hz]].
      + intros [y [s [[b eb] [[s0 [h0 e0]] hz]]]].
        pose proof (hS _ _ _ eb h0) as h0'.
        destruct (sS _ _ (mem_sub v b) h0') as [u eu].
        exists (existT _ b (exist _ u (ex_intro _ s0 (conj h0' eu)))). cbn.
        exact (eqv_trans _ _ _ hz (eqv_trans _ _ _ (eqv_sym _ _ e0) eu)). }
  apply (in_univ_eqv n (union_tree Y)); [| exact (in_univ_union n Y hY)].
  apply eqv_ext; intros z hz.
  - apply mem_union_tree in hz. destruct hz as [[b [u [s [hs es]]]] hz]. cbn in hz.
    apply hX. exists (sub v b), s.
    split; [apply mem_sub | split; [exact hs | exact (mem_eqv_r _ _ _ (eqv_sym _ _ es) hz)]].
  - apply hX in hz. destruct hz as [y [s [[b eb] [hs hz]]]].
    pose proof (hS _ _ _ eb hs) as hs'.
    destruct (sS _ _ (mem_sub v b) hs') as [u eu].
    apply mem_union_tree. exists (existT _ b (exist _ u (ex_intro _ s (conj hs' eu)))). cbn.
    exact (mem_eqv_r _ _ _ eu hz).
Qed.
