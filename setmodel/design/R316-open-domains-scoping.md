# Run 316: open product domains in the direct nested route (scoping)

Base `3eac1b1ae`, branch `setmodel-m6`. This is a scoping run, so no theory file changed.
Witnesses: `tests/Nested/GateGapWitnesses.v` (commit `5219a89fb`).
Probes: `$SCRATCH/r316/Probe316.v`.

Legend:
- **[C]**: verified by computation (`vm_compute`, or kernel acceptance in `Module Native`).
- **[D]**: read from definitions or proofs.
- **[?]**: not decided.

## Q1. Why `GenF` needs closed, family-free product domains

### The chain of dependencies [D]

1. **Access bound.** The small-set argument for the block's least fixed point is `fib_lfp_famF`
   (`theories/Mutual/ModelContainerFam.v:1585`). It calls `fib_lfp_NestF` (`:325`) with one
   access bound `AUD w := AbigA (AU w) (Dm mdecl)`, and it needs `AUD_small : AUD w ∈ 𝕍 (nw w)`.
2. **AccC is uniform.** The access property is `jΘ_acc … (ΦF_acc …)`. It is an
   `AC.AccC Φ A B g` (`theories/Core/ModelAccess.v:157`), that is `forall j, AccR (Φ · j) A (B j) (g j)`.
   There is **one** bound `A` for every index code `j`, and a code `j = fcode j idx` carries all
   parameters (q1, q2) and indices. `mu_small_C` (`ModelAccess.v:526`) consumes exactly this
   uniform bound.
3. **FAF has no valuation argument.** `AU w` is the union over all blocks, constructors and
   fields of `FAF w k t` (`:612`). `FAF` takes no valuation γ. For a product field it is
   `interp(∅) A ⨯ …` (pviewF) or `QAF w Ds` (`:564`, a product of `interp(∅) D_i`).
   `FAF_small` (`:1557`) proves it small from the hypothesis `hPs`. `hPs` is discharged by
   `famc_hPs` (`ModelContAuto.v:475`) from `pdomsb` (`:348`) and `hfs0` at the empty valuation.
4. **Domains are read in the empty environment.** `QTF` (`:558`) and `FTF` (`:581`) build the
   product as `setPi (interp gb w (fun _ => ∅) A) …`. So the domain is interpreted at the empty
   environment, not at γ. The lemmas that reconcile this with the real interpretation at γ all use
   `interp_closed … hcl`, where `hcl` is the `wfm (fun _ => true) 0 A` conjunct exposed by
   `pviewF_inv` (`:817`) and `qviewF_inv` (`:831`):
   - `QTF_eq` (`:1032`);
   - `FTF_in` / `FTF_out` (`:1046`, `:1100`);
   - `QTF_IR` / `FTF_IR` (`:1350`, `:1360`);
   - `QTF_small` (`:1476`) and `TSF_small` (`:1488`).
5. **Family-freeness.** The `ft` conjunct comes from `γF` (`:545`), which interprets the family
   slot `p1` as `∅`. It is needed for `IR_gV` in the domain branch of `QTF_eq`.

### What is essential and what is convenience

**Essential: γ-independence of the access bound** (points 1-3). Any domain whose value depends
on γ (a parameter, or an earlier field, which is a component of x and not of a fixed set) makes
`FAF` depend on γ. The only uniform bound would then be the union over all small γ, which is
`𝕍(nw)` itself, and `𝕍(nw) ∉ 𝕍(nw)`. This holds as long as `AccC` stays uniform in `j`.

**Essential: family-freeness of the domain** (point 5). A domain that mentions the family
parameter is a negative occurrence, and positivity refuses it anyway.

**Convenience: closedness with `wfm 0`** (point 4), as opposed to mere γ-independence:
- A domain that depends only on **earlier binders of the same product telescope** (case (a)) is
  γ-independent once it is interpreted in the local binder environment ρ instead of `∅`. Its
  bound becomes a dependent pair `AC.dpairs D (fun d => QAF_rest (scons d ρ))`, which is small by
  `dpairs_in_univ` (`ModelContainerGen.v:68`).
- `hfs0` already holds for any valuation with small values, so `hPs` generalises for free.

## Q2. What the old gate does on open domains

| shape | witness | old gate | direct gate |
|---|---|---|---|
| (a) domain depends on an earlier binder: `dp (f : forall n (v : vec nat n), A)` | `dptree_Σ` (r315) | true | false |
| (b) domain is a parameter: `pb1 (B A) := mk (f : B -> A)`, `pb2 … (B -> nat -> A)` | `pb1tree_Σ`, `pb2tree_Σ` (r315) | true | false |
| (c) domain mentions an earlier field: `pc (A) := mk (n : nat) (f : vec nat n -> A)` | `pctree_Σ` (**new**) | true | false |
| (d) domain mentions an index: `pd (A) : nat -> Type0 := mk (n : nat) (f : vec nat n -> A) : pd A n`, used at `pd Tree 0` | `pdtree_Σ` (**new**) | true | false |

- **Rows (a)-(d).** All [C] (`vm_compute`), with kernel declarations in `Native`.
- **Closed mode.** `mvp_nested_okb` alone is true for (c), (d) and the W-style row (viii) below [C].
- **Note on (d).** A constructor can only mention an index through a field that the result type
  fixes. So (d) is (c) plus an index equation, and the index argument itself (`n`) is checked by
  `ft` as usual [D].

**How the old gate justifies these** (classifier part [D]; the claim about the plain model is my inference, not re-read in this run). The classifier does not inspect such a field:
`mvp_rec_fields_okb` (`NestedMvpTarget.v:6360`) accepts every field with `no_ind_occ C ty`. The
field is copied into the compiled target with the parameter instantiated. The target is then
checked as an ordinary mutual block:
- **positivity:** `nested`/strict positivity of the copy;
- **`mvp_rec_sorts_okb` and the sort checks:** the domain sorts must fit the target's universe;
- **the plain mutual model:** it handles arbitrary small domains, because each constructor's
  field telescope is interpreted with `scons` of the actual earlier values, and the plain route's
  smallness goes through its own per-constructor dependent sums.

So the old gate never needs a γ-independent bound; it pays for that with the compile-and-transfer
detour (`mvp_nested_transfer_okb`).

## Q3. Design for the direct route

There are three independent extensions, ordered by cost.

### D1. Binder-dependent domains (case (a)): feasible, about 250 to 300 lines

**Views and checks:**
- `pviewF` / `qviewF`: replace `wfm (fun _ => true) 0 A` by
  `wfm (fun i => i <? depth) 0 A`. This lets the domain mention only the telescope's own earlier
  binders; it must still be `ft`.
- `pdomF` returns the domains with their depth.
- `hPs` becomes "for every ρ with values in `𝕍 nw`, `interp ρ A ∈ 𝕍 nw`".
  `famc_hPs` is discharged with `hfs0 w ρ` instead of `hfs0 w ∅`.
- `pdomsb` is unchanged; `fs` on open terms is already valuation-generic.

**Interpretation:**
- `QTF`, `QAF`, `QBF` and `QgF` take a local environment ρ and interpret `D_i` at ρ.
- `QAF` becomes `AC.dpairs (interp ρ D) (fun d => QAF (scons d ρ) Ds)`.

**Access lemma.** `QTF_acc` needs a dependent variant of `AC.acc_pi` (`ModelAccess.v:987`) with
bound `dpairs D A'` instead of `D ⨯ A`. Its body already uses `dpairs D` for the access sets
(`:991`), so this is about 30 lines.

**Lemmas to change:**
- the access and smallness chain: `QTF_acc`, `FAF_small`, `QTF_small`, `TSF_small`;
- equality and instance invariance: `QTF_eq`, `QTF_IR`, `FTF_IR`;
- membership: `FTF_in`, `FTF_out`;
- the inversion lemmas `pviewF_inv` / `qviewF_inv`.

Two replacements in those proofs: `interp_closed` becomes an extensionality lemma for `interp`
on ρ, and `IR_gV` must be stated under `scons` on ρ.

**Other points:**
- No new check at `nested_okcb`.
- Main risk: perf of `ModelContainerFam.v`, which is about 8 s today. Keep `QAF` shallow.

### D2. Earlier-field domains (cases (c), (d)): feasible under a restriction, about 300 to 400 lines on top of D1

**The idea.** The bound of field i may depend on the values of earlier fields, provided those
fields have γ-independent types (closed, parameter-free, for example `n : nat`). Then the
constructor bound becomes a dependent pair over the closed prefix types, followed by the field
bound at `scons` of the prefix.

**Changes:**
- `FAF` gains a prefix environment ρ.
- `AU` unions over constructors of `dpairs` over the closed prefix types. This changes the
  `TSF`/`TBF`/`TgF` access proof (`ΦF_acc`) and `AU_small`.
- New check inside `famc_okgb` (not at `nested_okcb`): every earlier field that a product domain
  mentions has a closed type checked small by `fs`.
- (d) needs nothing more: index arguments of the use site are already `ft`-checked.

**Main risk.** `ΦF_acc` is the most entangled proof in the file, and the restriction to closed
prefixes is ad hoc.

### D3. Parameter domains (case (b), and the W-style row (viii)): feasible in principle, about 500 to 800 lines, high risk

**Why D1/D2 do not cover it.** The domain value depends on q1 (or q2), and `AccC` is uniform
over all codes. Every parameter of `pb1`, `pb2` and `wb` that is used as a domain precedes the
family slot, so it lies in q1.

**The fix.** Relativise the access bound to the fiber. `fib_lfp_NestF` and `Nest_sub_lfpF`
(`:289`) already fix `firstn p1 idx ≡ q`. Replace `AccC Φ A` by a fiber-indexed
`forall j, firstn p1 (idx j) ≡ q -> AccR … (A q) …`, and prove a fibered `mu_small_C`.

**Changes:**
- `FAF`, `AU` and `AUD` take q1; `hPs` quantifies over q1 that satisfy `tsat famQ1`.
- This touches `ModelAccess.v` (a new `AccC`/`mu_small_C` variant), `fib_lfp_NestF`,
  `fib_lfp_famF`, `ΦF_acc` and `AU_small`.
- Parameters after p1 (q2): the same works only if the nest keeps them uniform [?].

**Main risk.** The fibered least fixed point argument must be re-proved, not just re-plumbed. It
also affects the perf of `ModelAccess.v` and every client of `mu_small_C`.

**Use site.** No new check at `nested_okcb` beyond the view.

## Q4. Field shapes of the old classifier

Both modes share `mvp_classify` (`NestedMvpCompile.v:944`) and `mvp_rec_fields_okb` [D]. Capture
mode differs only in how the key arguments and copies are checked, not in field shapes.

### Fields that contain the container itself

| shape | old | direct | status |
|---|---|---|---|
| R1 `mk_rec`: uniform `C params idx` | true | `rviewF` | covered (vec, vlist) |
| R1' `mk_rec` with an index argument mentioning the family | [?] | refused (`ft`) | not probed; needs an index type over A |
| R2 `mk_pi`, closed domain: `wn (f : nat -> wn A)`, `vec nat 0 -> …` | true [C] | true [C] | covered (`pviewF`) |
| R3 `mk_pi`, domain = earlier field: `won (n) (f : vec nat n -> wo A)` | **false** [C] | false | not a gap (fails `mvp_nested_block_checksb`; conjunct [?]) |
| R4 `mk_pi`, domain = parameter: `wb (B A) := wbl A \| wbn (B -> wb B A)` | true [C] | false [C] | **gap**, witness `wbtree_Σ` (new), D3 |
| R5 `mk_fixed`: two or more products, or a non-uniform occurrence | false | n/a | not a gap (r315 (iv)) |

### Fields without the container: no classifier restriction

| shape | old | direct | status |
|---|---|---|---|
| F1 closed, no parameter | true | `ft` | covered |
| F2 parameter, or parameter applied (also to an earlier field: `pe (P) := mk (n) (x : P n)`) | true | true [C] | covered (`fview`) |
| F3 products with closed domains over F2 | true | true | covered (`qviewF`, r315) |
| F4 domain dependent on an earlier binder | true | false | gap, `dptree_Σ`, D1 |
| F5 domain = parameter, 1 or 2 layers | true | false | gap, `pb1tree_Σ` / `pb2tree_Σ`, D3 |
| F6 domain = earlier field | true [C] | false [C] | **gap**, `pctree_Σ` (new), D2 |
| F7 domain = index, through a field | true [C] | false [C] | **gap**, `pdtree_Σ` (new), D2 |
| F8 parameter under another container | true | `cfb` when that container is registered | covered (`pair`, `nbox`, mutual) |
| F9 β-redex field | true | `βb` | covered (mrbox) |
| F10 let-in | false | n/a | not a gap |
| F11 parameter in a domain (negative) | false (positivity) | n/a | not a gap |
| F12 parameter under another head (`tConst`, `tCase`, `tFix`, a projection) | [?] | refused (no view) | not probed; depends on the target positivity checker unfolding constants |

### Exhaustiveness

- **Self-occurrence fields: exhaustive.** The classifier has three constructors; `mk_fixed` is
  refused. `mk_rec` and `mk_pi` split only on the shape of the index arguments and the domain,
  which R1-R4 cover, with R1' undecided.
- **Fields without a self-occurrence: not exhaustive by construction.** The classifier imposes
  nothing on them. The enumeration above follows the term head of the field and the shape of its
  product domains. Two classes are left open: R1' and F12. Combinations (for example (a)+(b)
  domains in one telescope) fall under the union of D1-D3.
