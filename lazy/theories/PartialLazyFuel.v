(* Distributed under the terms of the MIT license. *)
(** * PartialLazyFuel.v — the fuel interpretation of [lorec] bodies and the transfer (WP-U7a, [LAZY_URP_NOFUEL.md] §1.3)

    The fuelled engines ([ILLazyMachine], [VG*]/[Value*], [ValueDriverBlock])
    stay the specification; they are recovered as the fuel interpretation
    of the fuel-free bodies, by per-engine literal-equality lemmas
    (U7b–U7d).  This file is generic in the body [f] and the fuel-0 table
    [bot].

    ** Definitions
    - [interp top r t]: the tree [t] run with [r] for its [o_rec] calls and
      its [LDepth] deferred calls, [top] for its [LTop] deferred calls; a
      deferred call becomes [Thunk.delay (fun _ => r x)] (resp. [top x]).
    - [f_depth top n x]: depth fuel [n]; [0] is [bot x]; [S n] interprets
      [f x] with [r := f_depth top n] (every nested call peels one unit; a
      deferred [LDepth] call captures the depth of its creation, as
      [ILLazyMachine.mkthunk]).
    - [f_top L N]: the interpretation of [LTop] calls: [f_depth _ N] (the
      program/load fuel, as [tlink]'s slots and [VGInstance.vsusp0] capture
      [vp_fuel]); [L] counts the nesting of [LTop] calls inside [LTop]
      calls ([0]: [bot]).  A definition [LTop x ↦ f_fuel N N x] (the plan's
      wording) is not structurally recursive; [f_top] is its
      approximation by nesting depth, and agrees with it for every engine
      whose [LTop] calls do not themselves make [LTop] calls (the
      evaluator never links), i.e. at every [L >= 1].
    - [f_fuel N n := f_depth (f_top N N) n] (nesting bound = load fuel).
    - [ok]: the run at [(N, n)] reaches fuel [0] in no call, deferred
      calls included (same recursion as [f_fuel]).
    - [tree_le]: the order on trees induced by [leA] on calls and [leB] on
      results; [o_ret c] is below a non-[o_ret] tree iff [c] is least.

    ** Theorems
    - (T2) [graph_fuel_exact]: [graph f x v -> exists N0, forall N n,
      N0 <= N -> N0 <= n -> f_fuel N n x = v].  EXACT (no order): at
      sufficient fuel the fuel run makes exactly the calls of the (finite)
      graph derivation, deferred ones included (the domain is strong), and
      [Thunk.delay (fun _ => r y)] is [Thunk.pure v] once [r y = v]
      (rewriting a closed subterm under [fun _ =>], no extensionality).
    - (T3) [pfix_fuel_exact], [pfix_fuel]: the same from
      [computational_pfix f x ↦ v]; [pfix_bind_fuel] for a two-stage run.
    - (D1) [ok_graph]: [ok N n x -> graph f x (f_fuel N n x)];
      [ok_domain], [ok_pfix].  (D2) [domain_ok]: [domain f x -> exists N0,
      forall N n, N0 <= N -> N0 <= n -> ok N n x].
    - (M) [f_fuel_mono] and (T1) [f_fuel_below_graph], from tree
      monotonicity of [f] ([tree_mono]) and [bot] least ([bot_least]).

    **Deviation from the plan (§1.3).**  (T2)/(T3) hold with equality and
    need NO order: the transfer of a verdict (U7e) needs only the
    per-engine literal equalities, not tree monotonicity.  (M)/(T1) are
    provided for the sanity corollaries (U7b's [eval_mono]) and for
    consumers that compare runs at different inputs.

    Conventions for the bodies (U7b–U7d):
    - an [o_rec] call or an [LDepth] deferred call in the body of [x] at
      depth [S n] runs at depth [n]: [mkthunk (S n) G p e =
      Tthunk (None,p,e) (Thunk.delay (fun _ => force_val (eval n G p e nil)))]
      is the tree [o_lazy LDepth (Ceval G p e nil) (fun th => o_ret (Tthunk
      (None,p,e) (Thunk.delay (fun _ => force_val (Thunk.force th)))))]
      (the post-map is convertible: [Thunk.force (Thunk.delay g) = g tt]);
    - an [LTop] deferred call runs at depth [N]: [tlink]'s slot
      [Thunk.delay (fun _ => whnf N G c nil)] is [o_lazy LTop (Ceval G c nil nil)]
      post-mapped by [force_val];
    - [bot x] is the fuel-[0] clause of the fuelled function of [x]. *)
From Stdlib Require Import Utf8 Arith Lia.
From Partial Require Import Util Partial.
From IL2 Require Import Thunk.
From MetaRocq.Lazy Require Import PartialLazy.

Set Default Goal Selector "!".

(** [p_bind] inversion (Partial has the introduction rule [hasdef_bind] only). *)
Lemma hasdef_bind_inv {X Y} (a : partial X) (k : X → partial Y) v :
  p_bind a k ↦ v → ∃ w, a ↦ w ∧ k w ↦ v.
Proof.
  destruct a as [da va].
  intros [[p q] e].
  exists (va p). split.
  - split; [exact p|]. intros p'. cbn. f_equal. apply isprop.
  - split; [exact q|]. intros q'.
    rewrite <- (e (ex_intro _ p q)). cbn. apply unique_value.
Qed.

Section Fuel.

  Context {A : Type} {B : A → Type} (f : ∀ x : A, lorec A B (B x)) (bot : ∀ x : A, B x).

  (** The interpretation of a deferred call by its mode. *)
  Definition lsel (m : lmode) (top r : ∀ x, B x) : ∀ x, B x :=
    match m with LDepth => r | LTop => top end.

  Fixpoint interp {C} (top r : ∀ x, B x) (t : lorec A B C) : C :=
    match t with
    | o_ret v => v
    | o_rec x k => interp top r (k (r x))
    | o_lazy m x k => interp top r (k (Thunk.delay (λ _, lsel m top r x)))
    | o_tail x e => tcast e (r x)
    end.

  Fixpoint f_depth (top : ∀ x, B x) (n : nat) (x : A) {struct n} : B x :=
    match n with
    | 0 => bot x
    | S n => interp top (f_depth top n) (f x)
    end.

  Fixpoint f_top (L N : nat) {struct L} : ∀ x, B x :=
    match L with
    | 0 => bot
    | S L => f_depth (f_top L N) N
    end.

  Definition f_fuel (N n : nat) (x : A) : B x := f_depth (f_top N N) n x.

  (** Unfolding equations (definitional). *)
  Lemma f_depth_S top n x : f_depth top (S n) x = interp top (f_depth top n) (f x).
  Proof. reflexivity. Qed.

  Lemma f_fuel_S N n x : f_fuel N (S n) x = interp (f_top N N) (f_fuel N n) (f x).
  Proof. reflexivity. Qed.

  Lemma f_fuel_0 N x : f_fuel N 0 x = bot x.
  Proof. reflexivity. Qed.

  (** ** [ok]: no call of the run reaches fuel [0] *)

  Definition lsel_ok (m : lmode) (topok rok : A → Prop) : A → Prop :=
    match m with LDepth => rok | LTop => topok end.

  Fixpoint ok_tree {C} (topok rok : A → Prop) (top r : ∀ x, B x) (t : lorec A B C) : Prop :=
    match t with
    | o_ret _ => True
    | o_rec x k => rok x ∧ ok_tree topok rok top r (k (r x))
    | o_lazy m x k => lsel_ok m topok rok x ∧
        ok_tree topok rok top r (k (Thunk.delay (λ _, lsel m top r x)))
    | o_tail x _ => rok x ∧ True
    end.

  Fixpoint ok_depth (topok : A → Prop) (top : ∀ x, B x) (n : nat) (x : A) {struct n} : Prop :=
    match n with
    | 0 => False
    | S n => ok_tree topok (ok_depth topok top n) top (f_depth top n) (f x)
    end.

  Fixpoint ok_top (L N : nat) {struct L} : A → Prop :=
    match L with
    | 0 => λ _, False
    | S L => ok_depth (ok_top L N) (f_top L N) N
    end.

  Definition ok (N n : nat) (x : A) : Prop := ok_depth (ok_top N N) (f_top N N) n x.

  (** ** (D1): an [ok] run is the graph's value *)

  Lemma ok_tree_graph {a} topok rok top r (t : lorec A B (B a)) :
    (∀ y, topok y → graph f y (top y)) →
    (∀ y, rok y → graph f y (r y)) →
    ok_tree topok rok top r t → orec_graph f t (interp top r t).
  Proof.
    intros htop hr.
    induction t as [v | x k ih | m x k ih | x e]; cbn.
    - intros _. constructor.
    - intros [hx hk]. econstructor.
      + exact (hr x hx).
      + exact (ih _ hk).
    - intros [hx hk]. eapply lazy_graph with (v := lsel m top r x).
      + destruct m; cbn in *; [exact (hr x hx)|exact (htop x hx)].
      + exact (ih _ hk).
    - intros [hx _]. eapply tail_graph; [exact (hr x hx)|constructor].
  Qed.

  Lemma ok_depth_graph topok top :
    (∀ y, topok y → graph f y (top y)) →
    ∀ n x, ok_depth topok top n x → graph f x (f_depth top n x).
  Proof.
    intros htop n. induction n as [|n ih]; cbn; intros x h.
    - destruct h.
    - exact (ok_tree_graph _ _ _ _ _ htop ih h).
  Qed.

  Lemma ok_top_graph L N : ∀ y, ok_top L N y → graph f y (f_top L N y).
  Proof.
    induction L as [|L ih]; cbn; intros y h.
    - destruct h.
    - exact (ok_depth_graph _ _ ih N y h).
  Qed.

  Theorem ok_graph N n x : ok N n x → graph f x (f_fuel N n x).
  Proof. apply ok_depth_graph, ok_top_graph. Qed.

  Corollary ok_domain N n x : ok N n x → domain f x.
  Proof. intro h. exists (f_fuel N n x). exact (ok_graph N n x h). Qed.

  Corollary ok_pfix N n x : ok N n x → computational_pfix f x ↦ f_fuel N n x.
  Proof. intro h. apply computational_pfix_graph_iff, ok_graph, h. Qed.

  (** ** (T2)/(D2): at sufficient fuel the run is the graph, exactly *)

  (** For a derivation of [orec_graph t w]: from some bound on, the run of
      [t] at any [(L, N, m)] is [ok] and returns [w]. *)
  Definition fuel_good {C} (t : lorec A B C) (w : C) : Prop :=
    ∃ K, ∀ L N m, K <= L → K <= N → K <= m →
      ok_tree (ok_top L N) (ok_depth (ok_top L N) (f_top L N) m) (f_top L N) (f_depth (f_top L N) m) t
      ∧ interp (f_top L N) (f_depth (f_top L N) m) t = w.

  Lemma graph_fuel_good {a} (t : lorec A B (B a)) w :
    orec_graph f t w → fuel_good t w.
  Proof.
    induction 1 as [a v | a x k v w hx [K1 IH1] hk [K2 IH2]
                   | a m x k v w hx [K1 IH1] hk [K2 IH2] | a x e v w hx [K1 IH1] hk [K2 IH2]].
    - exists 0. intros. cbn. split; [exact I|reflexivity].
    - exists (max (S K1) K2). intros L N n hL hN hn.
      destruct n as [|n]; [lia|].
      destruct (IH1 L N n ltac:(lia) ltac:(lia) ltac:(lia)) as [hok heq].
      destruct (IH2 L N (S n) ltac:(lia) ltac:(lia) ltac:(lia)) as [hok2 heq2].
      cbn [ok_tree interp]. cbn [f_depth ok_depth]. rewrite heq.
      split; [split|]; assumption.
    - exists (max (S K1) K2). intros L N n hL hN hn.
      destruct (IH2 L N n ltac:(lia) ltac:(lia) ltac:(lia)) as [hok2 heq2].
      destruct m; cbn [ok_tree interp lsel lsel_ok].
      + destruct n as [|n]; [lia|].
        destruct (IH1 L N n ltac:(lia) ltac:(lia) ltac:(lia)) as [hok heq].
        cbn [f_depth ok_depth]. rewrite heq.
        split; [split|]; assumption.
      + destruct L as [|L]; [lia|]. destruct N as [|N]; [lia|].
        destruct (IH1 L (S N) N ltac:(lia) ltac:(lia) ltac:(lia)) as [hok heq].
        cbn [f_top ok_top f_depth ok_depth]. rewrite heq.
        split; [split|]; assumption.
    - exists (max (S K1) K2). intros L N n hL hN hn.
      destruct n as [|n]; [lia|].
      destruct (IH1 L N n ltac:(lia) ltac:(lia) ltac:(lia)) as [hok heq].
      destruct (IH2 L N (S n) ltac:(lia) ltac:(lia) ltac:(lia)) as [hok2 heq2].
      cbn [ok_tree interp] in *. cbn [f_depth ok_depth]. rewrite heq.
      split; [split; [assumption|exact I]|exact heq2].
  Qed.

  Lemma graph_fuel_good_call x v :
    graph f x v → ∃ K, ∀ N n, K <= N → K <= n → ok N n x ∧ f_fuel N n x = v.
  Proof.
    intro h. destruct (graph_fuel_good (f x) v h) as [K hK].
    exists (S K). intros N n hN hn.
    destruct n as [|n]; [lia|].
    exact (hK N N n ltac:(lia) ltac:(lia) ltac:(lia)).
  Qed.

  (** (T2), exact. *)
  Theorem graph_fuel_exact x v :
    graph f x v → ∃ N0, ∀ N n, N0 <= N → N0 <= n → f_fuel N n x = v.
  Proof.
    intro h. destruct (graph_fuel_good_call x v h) as [K hK].
    exists K. intros N n hN hn. exact (proj2 (hK N n hN hn)).
  Qed.

  (** (D2). *)
  Theorem domain_ok x :
    domain f x → ∃ N0, ∀ N n, N0 <= N → N0 <= n → ok N n x.
  Proof.
    intros [v h]. destruct (graph_fuel_good_call x v h) as [K hK].
    exists K. intros N n hN hn. exact (proj1 (hK N n hN hn)).
  Qed.

  Corollary domain_ok_iff x : domain f x ↔ ∃ N n, ok N n x.
  Proof.
    split.
    - intro h. destruct (domain_ok x h) as [K hK]. exists K, K. apply hK; lia.
    - intros (N & n & h). exact (ok_domain N n x h).
  Qed.

  (** (T3): the executable fixed point's value is the fuel run's, at
      every sufficiently large fuel. *)
  Theorem pfix_fuel_exact x v :
    computational_pfix f x ↦ v → ∃ N0, ∀ N n, N0 <= N → N0 <= n → f_fuel N n x = v.
  Proof. intro h. apply graph_fuel_exact, computational_pfix_graph_iff, h. Qed.

  Corollary pfix_fuel x v :
    computational_pfix f x ↦ v → ∃ N, f_fuel N N x = v.
  Proof.
    intro h. destruct (pfix_fuel_exact x v h) as [N0 hN0].
    exists N0. apply hN0; lia.
  Qed.

  (** Two stages (U7e's [value_compare_p]: the load run, then the compare
      run on its result): one common fuel. *)
  Corollary pfix_bind_fuel {Y} x (k : B x → partial Y) (g : ∀ N : nat, B x → Y) w :
    p_bind (computational_pfix f x) k ↦ w →
    (∀ v, k v ↦ w → ∃ N0, ∀ N, N0 <= N → g N v = w) →
    ∃ N0, ∀ N, N0 <= N → g N (f_fuel N N x) = w.
  Proof.
    intros h hk.
    destruct (hasdef_bind_inv _ _ _ h) as (v & hv & hkv).
    destruct (pfix_fuel_exact x v hv) as [N1 hN1].
    destruct (hk v hkv) as [N2 hN2].
    exists (max N1 N2). intros N hN.
    rewrite (hN1 N N ltac:(lia) ltac:(lia)). apply hN2. lia.
  Qed.

  (** The same for the direct-style accelerated fixed point (WP-U8perf). *)
  Theorem pfix_fast_fuel_exact sel fast x v :
    computational_pfix_fast f sel fast x ↦ v → ∃ N0, ∀ N n, N0 <= N → N0 <= n → f_fuel N n x = v.
  Proof. intro h. apply graph_fuel_exact, (computational_pfix_fast_graph_iff f sel fast), h. Qed.

  Corollary pfix_fast_bind_fuel sel fast {Y} x (k : B x → partial Y) (g : ∀ N : nat, B x → Y) w :
    p_bind (computational_pfix_fast f sel fast x) k ↦ w →
    (∀ v, k v ↦ w → ∃ N0, ∀ N, N0 <= N → g N v = w) →
    ∃ N0, ∀ N, N0 <= N → g N (f_fuel N N x) = w.
  Proof.
    intros h hk.
    destruct (hasdef_bind_inv _ _ _ h) as (v & hv & hkv).
    destruct (pfix_fast_fuel_exact sel fast x v hv) as [N1 hN1].
    destruct (hk v hkv) as [N2 hN2].
    exists (max N1 N2). intros N hN.
    rewrite (hN1 N N ltac:(lia) ltac:(lia)). apply hN2. lia.
  Qed.

  (** ** Order: (M) and (T1) *)

  Section Order.
    Context (leA : A → A → Prop) (leB : ∀ x y, B x → B y → Prop).

    (** [o_ret c] below a calling tree only if [c] is least. *)
    Fixpoint tree_le {C C'} (R : C → C' → Prop) (t : lorec A B C) (t' : lorec A B C') : Prop :=
      match t with
      | o_ret c => match t' with o_ret c' => R c c' | _ => ∀ c', R c c' end
      | o_rec x k => match t' with
          | o_rec x' k' => leA x x' ∧ ∀ v v', leB x x' v v' → tree_le R (k v) (k' v')
          | _ => False end
      | o_lazy m x k => match t' with
          | o_lazy m' x' k' => m = m' ∧ leA x x' ∧
              ∀ th th', leB x x' (Thunk.force th) (Thunk.force th') → tree_le R (k th) (k' th')
          | _ => False end
      | o_tail x e => match t' with
          | o_tail x' e' => leA x x' ∧ ∀ v v', leB x x' v v' → R (tcast e v) (tcast e' v')
          | _ => False end
      end.

    Definition tree_mono := ∀ x y, leA x y → tree_le (leB x y) (f x) (f y).
    Definition bot_least := ∀ x y v, leA x y → leB x y (bot x) v.

    (** Pointwise order of approximations. *)
    Definition fun_le (r r' : ∀ x, B x) := ∀ y y', leA y y' → leB y y' (r y) (r' y').

    Context (hmono : tree_mono) (hbot : bot_least).

    Lemma interp_mono {C C'} (R : C → C' → Prop) top top' r r' t t' :
      fun_le top top' → fun_le r r' → tree_le R t t' → R (interp top r t) (interp top' r' t').
    Proof.
      intros htop hr. induction t as [c | x k ih | m x k ih | x e] in t' |- *;
        destruct t' as [c' | x' k' | m' x' k' | x' e']; cbn;
        try (intros []; fail); try (intros h; apply h).
      - intros [hx hk]. apply ih, hk, hr, hx.
      - intros (<- & hx & hk). apply ih, hk.
        destruct m; cbn; [apply hr|apply htop]; exact hx.
      - first [ intros [hx hk]; apply hk, hr, hx
              | match goal with h : _ ∧ _ |- _ => apply hr, (proj1 h) end ].
    Qed.

    Lemma f_depth_mono top top' n n' :
      fun_le top top' → n <= n' → fun_le (f_depth top n) (f_depth top' n').
    Proof.
      intros htop. induction n as [|n ih] in n' |- *; intros hn y y' hy; cbn.
      - apply hbot, hy.
      - destruct n' as [|n']; [lia|]. cbn.
        apply (interp_mono _ _ _ _ _ _ _ htop (ih n' ltac:(lia))), hmono, hy.
    Qed.

    Lemma f_top_mono L L' N N' : L <= L' → N <= N' → fun_le (f_top L N) (f_top L' N').
    Proof.
      induction L as [|L ih] in L' |- *; intros hL hN y y' hy; cbn.
      - apply hbot, hy.
      - destruct L' as [|L']; [lia|]. cbn.
        apply (f_depth_mono _ _ _ _ (ih L' ltac:(lia) hN) hN), hy.
    Qed.

    (** (M) *)
    Theorem f_fuel_mono N N' n n' : N <= N' → n <= n' → fun_le (f_fuel N n) (f_fuel N' n').
    Proof. intros hN hn. apply f_depth_mono; [apply f_top_mono|]; assumption. Qed.

    (** (T1): every fuel run is below the graph's value. *)
    Definition below_graph (r : ∀ x, B x) := ∀ y y' u, leA y y' → graph f y' u → leB y y' (r y) u.

    Lemma interp_below {C C'} (R : C → C' → Prop) top r t (t' : lorec A B C') w :
      below_graph top → below_graph r → tree_le R t t' → orec_returns f t' w → R (interp top r t) w.
    Proof.
      intros htop hr hle hret.
      induction hret as [w | x' k' v w hx hk ih | m' x' k' v w hx hk ih | x' e' v w hx hk] in t, hle |- *;
        destruct t as [c | x k | m x k | x e]; cbn in hle |- *.
      - exact hle.
      - destruct hle.
      - destruct hle.
      - destruct hle.
      - apply hle.
      - destruct hle as [hx0 hk0]. apply ih, hk0. apply hr; assumption.
      - destruct hle.
      - destruct hle.
      - apply hle.
      - destruct hle.
      - destruct hle as (<- & hx0 & hk0). apply ih, hk0.
        destruct m; cbn; [apply hr|apply htop]; assumption.
      - destruct hle.
      - apply hle.
      - destruct hle.
      - destruct hle.
      - destruct hle as [hx0 hk0].
        pose proof (orec_returns_ret_inv f _ _ hk) as <-.
        apply hk0. apply hr; assumption.
    Qed.

    Lemma f_depth_below top n : below_graph top → below_graph (f_depth top n).
    Proof.
      intros htop. induction n as [|n ih]; intros y y' u hy hg; cbn.
      - apply hbot, hy.
      - eapply interp_below; [exact htop|exact ih|apply hmono, hy|].
        apply orec_graph_returns, hg.
    Qed.

    Lemma f_top_below L N : below_graph (f_top L N).
    Proof.
      induction L as [|L ih]; intros y y' u hy hg; cbn.
      - apply hbot, hy.
      - apply (f_depth_below _ _ ih); assumption.
    Qed.

    Theorem f_fuel_below_graph N n x x' v :
      leA x x' → graph f x' v → leB x x' (f_fuel N n x) v.
    Proof. apply f_depth_below, f_top_below. Qed.

  End Order.

End Fuel.

(** ** F0 (F-PLAN §1.1): the fuel interpretation with foreign calls

    [f_depth_ext top n x]: as [f_depth], but only the calls [own] says are
    the body's own recurse at depth [n]; the others are answered by the
    table [ext n] (the hooks of the machine, the ops and the guard of the
    driver block).  [f_depth] is the case [own := fun _ => true]
    ([f_depth_ext_true]).  [interp_ext]: two tables agreeing on the calls
    a tree makes ([calls_in]) interpret it alike.  [lmap]/[interp_lmap]:
    a tree over a smaller call universe, embedded by [inj]. *)

Lemma interp_bind {A : Type} {B : A → Type} {C D} (top r : ∀ x, B x)
    (t : lorec A B C) (k : C → lorec A B D) :
  interp top r (orec_bind t k) = interp top r (k (interp top r t)).
Proof. induction t as [x|x k' IH|m x k' IH|x e]; cbn; [reflexivity|apply IH|apply IH|reflexivity]. Qed.

Section Calls.
  Context {A : Type} {B : A → Type}.

  (** Every call of [t] (direct, deferred, tail) satisfies [P]. *)
  Fixpoint calls_in {C} (P : A → Prop) (t : lorec A B C) : Prop :=
    match t with
    | o_ret _ => True
    | o_rec x k => P x ∧ ∀ v, calls_in P (k v)
    | o_lazy _ x k => P x ∧ ∀ th, calls_in P (k th)
    | o_tail x _ => P x
    end.

  Lemma interp_ext {C} (P : A → Prop) (top r top' r' : ∀ x, B x) (t : lorec A B C) :
    (∀ x, P x → top x = top' x) → (∀ x, P x → r x = r' x) →
    calls_in P t → interp top r t = interp top' r' t.
  Proof.
    intros Ht Hr. induction t as [v|x k IH|m x k IH|x e]; cbn.
    - reflexivity.
    - intros [Hx Hk]. rewrite (Hr x Hx). apply IH, Hk.
    - intros [Hx Hk]. replace (lsel m top r x) with (lsel m top' r' x).
      + apply IH, Hk.
      + destruct m; cbn; symmetry; auto.
    - intros Hx. rewrite (Hr x Hx). reflexivity.
  Qed.

  Lemma calls_in_impl {C} (P Q : A → Prop) (t : lorec A B C) :
    (∀ x, P x → Q x) → calls_in P t → calls_in Q t.
  Proof.
    intros H. induction t as [v|x k IH|m x k IH|x e]; cbn; [tauto| | |auto].
    - intros [Hx Hk]. split; auto.
    - intros [Hx Hk]. split; auto.
  Qed.

  Lemma calls_in_bind {C D} (P : A → Prop) (t : lorec A B C) (k : C → lorec A B D) :
    calls_in P t → (∀ v, calls_in P (k v)) → calls_in P (orec_bind t k).
  Proof.
    intros Ht Hk. induction t as [v|x k' IH|m x k' IH|x e]; cbn in *; [auto| | |].
    - destruct Ht as [Hx Hk']. split; auto.
    - destruct Ht as [Hx Hk']. split; auto.
    - split; [exact Ht|]. intros v. apply Hk.
  Qed.
End Calls.

Section FuelExt.
  Context {A : Type} {B : A → Type}
    (f : ∀ x : A, lorec A B (B x))   (* the body *)
    (bot : ∀ x : A, B x)             (* the fuel-0 table *)
    (own : A → bool)                 (* own call: recurse at depth [n] *)
    (ext : nat → ∀ x : A, B x).      (* foreign calls, answered at depth [n] *)

  Definition rtab (r : ∀ x, B x) (n : nat) (x : A) : B x := if own x then r x else ext n x.

  Fixpoint f_depth_ext (top : ∀ x, B x) (n : nat) (x : A) {struct n} : B x :=
    match n with
    | 0 => bot x
    | S n => interp top (rtab (f_depth_ext top n) n) (f x)
    end.

  Lemma f_depth_ext_0 top x : f_depth_ext top 0 x = bot x.
  Proof. reflexivity. Qed.

  Lemma f_depth_ext_S top n x :
    f_depth_ext top (S n) x = interp top (rtab (f_depth_ext top n) n) (f x).
  Proof. reflexivity. Qed.
End FuelExt.

Lemma f_depth_ext_true {A : Type} {B : A → Type} (f : ∀ x : A, lorec A B (B x)) (bot : ∀ x, B x)
    (ext : nat → ∀ x, B x) top n x :
  f_depth_ext f bot (λ _, true) ext top n x = f_depth f bot top n x.
Proof.
  revert x. induction n as [|n IH]; intros x; [reflexivity|].
  cbn [f_depth_ext f_depth]. apply interp_ext with (P := λ _, True); [auto|intros y _; apply IH|].
  clear. generalize (f x). induction l as [v|y k IHk|m y k IHk|y e]; cbn; auto.
Qed.

(** [calls_in] of the always-true predicate. *)
Lemma calls_in_True {A : Type} {B : A → Type} {C} (t : lorec A B C) : calls_in (λ _, True) t.
Proof. induction t; cbn; auto. Qed.

Section Lmap.
  Context {A A' : Type} {B : A → Type} {B' : A' → Type}
    (inj : A → A') (H : ∀ x, B' (inj x) = B x).

  Definition rcast {x : A} (v : B' (inj x)) : B x := tcast (H x) v.
  Definition thcast {x : A} (th : Thunk.thunk (B' (inj x))) : Thunk.thunk (B x) :=
    tcast (f_equal Thunk.thunk (H x)) th.

  (** The tree [t] over the calls [A], its calls embedded by [inj]. *)
  Fixpoint lmap {C} (t : lorec A B C) : lorec A' B' C :=
    match t with
    | o_ret v => o_ret v
    | o_rec x k => o_rec (inj x) (λ v, lmap (k (rcast v)))
    | o_lazy m x k => o_lazy m (inj x) (λ th, lmap (k (thcast th)))
    | o_tail x e => o_tail (inj x) (eq_trans (H x) e)
    end.

  Lemma thcast_delay_gen (T U : Type) (e : T = U) (g : unit → T) :
    tcast (f_equal Thunk.thunk e) (Thunk.delay g) = Thunk.delay (λ u, tcast e (g u)).
  Proof. destruct e. reflexivity. Qed.

  Lemma interp_lmap {C} (top' r' : ∀ x, B' x) (t : lorec A B C) :
    interp top' r' (lmap t) = interp (λ x, rcast (top' (inj x))) (λ x, rcast (r' (inj x))) t.
  Proof.
    induction t as [v|x k IH|m x k IH|x e]; cbn.
    - reflexivity.
    - apply IH.
    - rewrite IH. f_equal. f_equal. unfold thcast.
      rewrite thcast_delay_gen. f_equal. destruct m; reflexivity.
    - unfold rcast. destruct e. generalize (r' (inj x)). destruct (H x). reflexivity.
  Qed.
End Lmap.
