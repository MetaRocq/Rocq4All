# R331 — is `ZFuniv_W` derivable from the rest of `IZFU`?

Status: T1–T3 done.  Verdict: **GO**, and proved: `UnivW.univ_W` in `theories/Core/UnivW.v`.

## The signature (verbatim from `theories/Core/SetTheory.v`, module type `IZFU`)

    Parameter ZFSet : Set.
    Parameter ZFin : ZFSet -> ZFSet -> SProp.
    Definition ZFsub A B := forall a, a ∈ A -> a ∈ B.
    Axiom ZFext : forall (A B : ZFSet), A ⊂ B -> B ⊂ A -> A ≡ B.
    Parameter ZFempty : ZFSet.
    Axiom ZFinempty : ∀ a ∈ ∅, FalseS.
    Parameter ZFcomp : ZFSet -> (ZFSet -> SProp) -> ZFSet.
    Axiom ZFincomp : forall (A : ZFSet) (φ : ZFSet -> SProp) (a : ZFSet),
      a ∈ { x ϵ A ∣ φ x } ↔ (a ∈ A) ∧ φ a.
    Parameter ZFpairing : ZFSet -> ZFSet -> ZFSet.
    Axiom ZFinpairing : forall (a b x : ZFSet), x ∈ { a ; b } ↔ x ≡ a ∨ x ≡ b.
    Definition setSingl a := { a ; a }.
    Parameter ZFunion : ZFSet -> ZFSet.
    Axiom ZFinunion : forall (A a : ZFSet), a ∈ ⋃ A ↔ (∃ x ∈ A, a ∈ x).
    Parameter ZFreplacement : ZFSet -> (ZFSet -> ZFSet -> SProp) -> ZFSet.
    Axiom ZFinreplacement : forall (A : ZFSet) (φ : ZFSet -> ZFSet -> SProp) (b : ZFSet),
      (∀ x ∈ A, exU ZFSet (φ x)) -> (b ∈ { y ∥ φ x y ∥ x ϵ A } ↔ (∃ x ∈ A, φ x b)).
    Parameter ZFinfinity : ZFSet.   Definition ω := ZFinfinity.
    Definition ZFsuc x := { x ; setSingl x }.
    Axiom ZFininfinity : forall (x : ZFSet), x ∈ ω ↔
      forall (P : ZFSet -> SProp), P ∅ -> (forall x, P x -> P (ZFsuc x)) -> P x.
    Parameter ZFpower : ZFSet -> ZFSet.   Definition 𝒫 := ZFpower.
    Axiom ZFinpower : forall (A x : ZFSet), x ∈ 𝒫 A ↔ x ⊂ A.
    Parameter ZFdescr : ZFSet -> ZFSet.   Definition ι := ZFdescr.
    Axiom ZFindescr : forall (A : ZFSet), (exU ZFSet (fun a => a ∈ A)) -> ι A ∈ A.
    Parameter ZFuniv : nat -> ZFSet.      Definition 𝕍 := ZFuniv.
    Axiom ZFuniv_uncountable : forall n, ω ∈ 𝕍 n.
    Axiom ZFuniv_hierarchy : forall n, 𝕍 n ∈ 𝕍 (S n).
    Axiom ZFuniv_trans : forall n x y, x ∈ y -> y ∈ 𝕍 n -> x ∈ 𝕍 n.
    Axiom ZFuniv_pair : forall n x y, x ∈ 𝕍 n -> y ∈ 𝕍 n -> { x ; y } ∈ 𝕍 n.
    Axiom ZFuniv_power : forall n x, x ∈ 𝕍 n -> 𝒫 x ∈ 𝕍 n.
    Axiom ZFuniv_union : forall n I (φ : ZFSet -> ZFSet -> SProp), I ∈ 𝕍 n ->
      (∀ i ∈ I, (∃! x ∈ 𝕍 n, φ i x)) -> ⋃ { x ϵ 𝕍 n ∣ ∃ i ∈ I, φ i x } ∈ 𝕍 n.
    Axiom ZFuniv_descr : forall n x, x ⊂ 𝕍 n -> ι x ∈ 𝕍 n.
    Definition ZFpair (a b : ZFSet) : ZFSet := { setSingl a ; { a ; b } }.
    Definition ZFgraph (f X Y : ZFSet) : SProp :=
      (∀ p ∈ f, (∃ x ∈ X, (∃ y ∈ Y, p ≡ ZFpair x y))) ∧
      (∀ x ∈ X, (∃! y ∈ Y, ZFpair x y ∈ f)).
    Axiom ZFuniv_W : forall n (A : ZFSet) (B : ZFSet -> ZFSet),
      A ∈ 𝕍 n -> (∀ a ∈ A, B a ∈ 𝕍 n) ->
      exS ZFSet (fun W =>
        W ∈ 𝕍 n ∧
        (forall w, w ∈ W ↔ (∃ a ∈ A, exS ZFSet (fun f => ZFgraph f (B a) W ∧ w ≡ ZFpair a f))) ∧
        (forall P : ZFSet -> SProp,
           (forall a f, a ∈ A -> ZFgraph f (B a) W ->
              (forall b w, ZFpair b w ∈ f -> P w) -> P (ZFpair a f)) ->
           ∀ w ∈ W, P w)).

Logic: `SProp` with `∧ ∨ ∃ ≡` as inductives, no excluded middle, no choice; quantification over
predicates (`P : ZFSet -> SProp`, `Q : ZFSet -> ZFSet -> SProp`) is allowed (HOL embedding; already
used by `ZFcomp`, `ZFininfinity`).  There is NO ∈-induction / foundation axiom, and `ZFsuc` is the
Zermelo-style `{x ; {x}}`, not von Neumann `x ∪ {x}`.

## Derived closure facts used (all from the non-W axioms)

* subset of a small set is small: `X ⊂ Y`, `Y ∈ 𝕍 n` ⇒ `X ∈ 𝒫 Y ∈ 𝕍 n` ⇒ `X ∈ 𝕍 n`
  (`ZFinpower`, `ZFuniv_power`, `ZFuniv_trans`).
* replacement inside the universe = `ZFuniv_union` itself (it already is "union of a small family
  given by a functional relation"); with `φ i x := x ≡ F i` it gives `⋃ {F i | i ∈ I}` small, with
  `φ i x := x ≡ {F i}` it gives the image.
* `C := ⋃ {B a | a ∈ A}` small (`ZFuniv_union`, φ a x := x ≡ B a; unique trivially).
* binary union `X ∪ Y := ⋃ {X ; Y}` and product `X × Y := {p ∈ 𝒫𝒫(X ∪ Y) | ∃x∈X,∃y∈Y, p ≡ ZFpair x y}`
  small (`ZFuniv_pair`, `ZFuniv_union`, `ZFuniv_power`, comprehension + subset closure).
* `ZFpair` injective (Kuratowski; intuitionistic case analysis on `ZFinpairing` only).
* `∅ ≢ ZFsuc x` and `ZFsuc` injective on ω (as in `ZFNat.suc_inj`, which uses only `ZFininfinity`
  and pairing; ZFNat is a functor over `IZFU`, so the ~40 lines are re-proved over the reduced
  signature, no W used).

## Plan versus the coordinator's sketch (changes marked)

1. **Paths, changed shape.**  Instead of finite sequences (would need `<` on the Zermelo naturals and a
   recursion on ω) a "path" is ANY relation `s ⊂ ω × C`: `N := 𝒫(ω × C)`, `nil := ∅`,
   `cons b s := {(0,b)} ∪ {(suc i, x) | (i,x) ∈ s}` (comprehension on `ω × C`).  Only needed:
   `cons` maps `C × N → N`, is injective, and `nil ∉ im cons`.  Proof: zero ≢ suc, suc injective on ω,
   `ZFpair` injective.  Nodes `Nd := A × N`; a tree code is `t ⊂ Nd`, i.e. `t ∈ 𝒫 Nd`, which is small.
   Axioms: ω ∈ 𝕍 n, union, pair, power, trans, comprehension.
2. **Code constructor.**  For `a ∈ A`, meta function `c : ZFSet -> ZFSet` (children),
   `mk a c := {x ∈ Nd | x ≡ (a,nil) ∨ ∃ b ∈ B a, ∃ a' s, (a',s) ∈ c b ∧ x ≡ (a', cons b s)}`.
   Lemma: if `c b ⊂ Nd`, `c' b ⊂ Nd` then `mk a c ≡ mk a' c'` ⇒ `a ≡ a'` and `∀ b ∈ B a, c b ≡ c' b`.
3. **Decode = one impredicative relation** (replaces separate Wc lfp + ModelWfRec):
   `R t w := ∀ Q, closed Q -> Q t w`, rule
   `a ∈ A -> (∀ b ∈ B a, c b ⊂ Nd) -> (∀ p ∈ f, ∃ b ∈ B a, ∃ y, p ≡ ZFpair b y ∧ Q (c b) y)
    -> (∀ b ∈ B a, ∃ y, ZFpair b y ∈ f) -> Q (mk a c) (ZFpair a f)`.
   Strictly positive; induction is the definition, inversion by the usual `R ∧ …` trick.
   By induction on `R`: `t ∈ 𝒫 Nd`; functional (`R t w -> R t w' -> w ≡ w'`); injective
   (`R t w -> R t' w -> t ≡ t'`, uses step 2 and pair injectivity); `w ∈ 𝕍 n` (f ⊂ ⋃ of small
   singletons via `ZFuniv_union`, needs functionality for uniqueness).  No universe axiom other
   than those of step 1 and `ZFuniv_union`.  (First-order remark: `R` could equally be cut out of
   `𝒫(𝒫 Nd × 𝕍 n)` as a least fixed point, so nothing beyond IZF's impredicative separation is used.)
4. **W** `:= ⋃ {x ∈ 𝕍 n | ∃ t ∈ Wc, ∃ w, R t w ∧ x ≡ {w}}`, `Wc := {t ∈ 𝒫 Nd | ∃ w, R t w}`.
   `W ∈ 𝕍 n` by `ZFuniv_union` (uniqueness = functionality, smallness = step 3).
   `w ∈ W ↔ ∃ t, R t w`.
   Spec →: inversion of `R`, graph uniqueness from functionality.
   Spec ←: for `b ∈ B a` the code of the unique `y_b` is unique by injectivity, so
   `c b := ι {t ∈ 𝒫 Nd | ∃ y, ZFpair b y ∈ f ∧ R t y}` (description `ZFindescr`, needs exU — NOT
   choice); then `R (mk a c) (ZFpair a f)`.
   Induction: induction on `R` with `Q t w := R t w ∧ P w`.

Axioms needed overall: ZFext, ZFinempty, ZFincomp, ZFinpairing, ZFinunion, ZFininfinity,
ZFinpower, ZFindescr, ZFuniv_uncountable, ZFuniv_trans, ZFuniv_pair, ZFuniv_power,
ZFuniv_union.  Not needed: ZFreplacement (universe replacement suffices), ZFuniv_hierarchy,
ZFuniv_descr.

## Verdict

GO.  No missing closure property: `ZFuniv_union` (small-indexed unions of functionally-specified
small sets) + power + ω ∈ 𝕍 n give a small set of codes, and the impredicative relation `R`
decodes them.  Proceeding with T2 in `theories/Core/UnivW.v`.

## Outcome (T2, T3)

`theories/Core/UnivW.v` (724 lines, registered in `_RocqProject.in` after `SetTheory.v`):
`Module Type IZFU0` = the body of `IZFU` copied verbatim minus `ZFuniv_W` (and minus its doc
comment; `ZFpair`, `ZFgraph` kept), and `Module UnivW (Import Z : IZFU0)` ending with

    Theorem univ_W : forall n (A : ZFSet) (B : ZFSet -> ZFSet),
        A ∈ 𝕍 n -> (∀ a ∈ A, B a ∈ 𝕍 n) ->
        exS ZFSet (fun W =>
          W ∈ 𝕍 n ∧
          (forall w, w ∈ W ↔ (∃ a ∈ A, exS ZFSet (fun f => ZFgraph f (B a) W ∧ w ≡ ZFpair a f))) ∧
          (forall P : ZFSet -> SProp,
             (forall a f, a ∈ A -> ZFgraph f (B a) W ->
                (forall b w, ZFpair b w ∈ f -> P w) -> P (ZFpair a f)) ->
             ∀ w ∈ W, P w)).

i.e. the statement of `ZFuniv_W` character for character.  The construction is the one of the plan
above with no deviation (`node`/`Rclosed`/`R`, `mk_inj`, `R_fun`, `R_inj`, `R_small`, `W_small`,
`W_out`, `W_in` via `child_code := ι …`, `W_ind`).  Re-proved over `IZFU0` (cannot reuse the
`IZFU` functors `ZFLibrary`/`ZFNat`): singleton membership, Kuratowski pair injectivity,
`zero_ne_suc`, `suc_inj` (copied from `ZFNat.suc_inj`), binary union, product.

* Print Assumptions (`design/r331/PA.out.txt`, via `Declare Module Z : IZFU0. Module M := UnivW Z.`):
  only `Z.*` parameters, exactly ZFSet ZFin ZFext ZFempty ZFinempty ZFcomp ZFincomp ZFpairing
  ZFinpairing ZFunion ZFinunion ZFinfinity ZFininfinity ZFpower ZFinpower ZFdescr ZFindescr
  ZFuniv ZFuniv_uncountable ZFuniv_trans ZFuniv_pair ZFuniv_power ZFuniv_union.  Unused:
  ZFreplacement/ZFinreplacement, ZFuniv_hierarchy, ZFuniv_descr.
* `make -j8` rc 0; `make -f Makefile.rocq -q real-all` rc 0.  Compile time of `UnivW.v`:
  0.49 / 0.48 / 0.49 s.  No existing file other than `_RocqProject.in` touched, so compile and
  gate-eval times of the rest are unchanged by construction (not re-measured).

## What removing the axiom from `IZFU` would take (NOT done — trusted signature, user decides)

`UnivW.v` is independent of `SetTheory.v`, so nothing links the two yet.  To drop `ZFuniv_W`:
(1) delete it from `IZFU` (keep `ZFpair`/`ZFgraph`); (2) make the consumers of `ZFuniv_W` get
it as a lemma, e.g. `UnivW` taking `Z : IZFU` (now structurally ⊆ `IZFU0`, so `IZFU0` could be
replaced by `IZFU` itself and the copy deleted) and every use `ZFuniv_W` → `univ_W` from an
instance `Module UW := UnivW Z` (grep the users first: they are functors over `IZFU`); (3) update
the REVIEW SURFACE comment of `SetTheory.v` (no longer "plus one closure property").  Order of
files: `UnivW.v` must then come after `SetTheory.v` and before any user of the W axiom.
