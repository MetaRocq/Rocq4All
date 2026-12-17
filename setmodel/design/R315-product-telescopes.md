# R315 — container fields under a telescope of products

Base `de3b76e89`.  Goal: the direct route registers containers whose field
puts the parameter under `n >= 1` products (witness `pp2tree_Σ`, run 314).

## T1. Which shapes under n >= 2 products does the old gate accept?

Read from the definitions (`mvp_nested_okb` → `mvp_copy_okb` →
`mvp_container_okb` → `mvp_rec_fields_okb` → `mvp_classify`, in
`NestedMvpTarget.v` / `NestedMvpCompile.v`):

* `mvp_rec_fields_okb` puts **no shape restriction** on a container field
  that does not mention the container itself (`no_ind_occ`): the field is
  copied verbatim with the parameter instantiated, and the remaining checks
  (positivity of the compiled target, `rec_args_ok`, `mvp_args_okb`,
  `mvp_beta_key_okb`, sorts) decide.
* A field that mentions the container itself must classify as `mk_rec`
  (uniform recursive occurrence) or `mk_pi` (exactly ONE non-propositional
  product over a uniform recursive occurrence); anything else is
  `mk_fixed` and is refused.

Confirmed with `vm_compute` probes (old gate = `mvp_env_okb` of the whole
environment; direct = `direct_okb`):

| shape | example field | old gate | direct (base) |
|---|---|---|---|
| (i) parameter under n closed products | `nat -> nat -> A`, `nat -> nat -> nat -> A` | true | false |
| (ii) applied HO parameter under n closed products | `P : nat -> Type0`, `forall n m, P m` / `P n` | true | false |
| (ii') same, `P : nat -> nat -> Type0`, `forall n m, P n m` | `pf2box`, `pf2fbox` (existing tests) | false (refused by `tau_nopib` / copy) | false |
| (iii) later domain depends on an earlier bound variable | `forall (n:nat) (v : vec nat n), A` | true | false |
| (iv) recursive container occurrence under n >= 2 products | `w2n (f : nat -> nat -> w2 A)` | false (`mk_fixed`) | false |
| (v) domain mentions another parameter (also n = 1) | `pb (B A : Type0) := mk (f : B -> nat -> A)` | true | false |

So the old gate accepts (i), (ii) (the once-applied form), (iii) and (v).

## Supported class (this run)

A container field of the form

    forall (x1 : A1) ... (xn : An), C        (n >= 1)

where every domain `Ai` is **closed** (`wfm _ 0 Ai`) and free of the family
(`ft`), every product sort is non-propositional and fixed by the abstract
instance, and the codomain `C` is a field view `fview`: the parameter
itself or the family parameter applied to free terms (full application,
`#|l| = m`), possibly mentioning the bound `x1..xn`.

This covers (i) and (ii) for every n.  (iii) and (v) need domains that
depend on the valuation (`FAF` / the access bound of `AC.acc_pi` must be
independent of `γ`), which the existing one-layer view does not support
either (the n = 1 case of (v) is already a gap); they are NOT supported and
get witnesses in `tests/Nested/GateGapWitnesses.v`.  (iv) is refused by the
old gate, nothing to do.

## Design

Make the one-layer view `qviewF` recursive in its codomain: `qviewF k t`
returns `Some (Ds, l)` with `Ds` the list of (domain, product sort) layers
(non-empty) and `l` the `fview` of the codomain.  The field interpretation,
access data and bound are folds over `Ds` (`QTF`, `QBF`, `QAF`, `QgF`); for
one layer they are definitionally the run-312 ones.  Lemmas that change, by
induction on `Ds` from the old one-layer proof: `qviewF_inv`, `FTF_acc`,
`FTF_in`, `FTF_out`, `FTF_IR`, `TSF_small`, `FAF_small` and the uses of
`pdomF`, which becomes the list of all domains (hypothesis `hPs` and the
check `pdomsb` quantify over its members).  Public statements are unchanged.
